import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Reconstruction along a sequence of exchanges

Bit names are natural numbers in their initial order. All means are evaluated
at a fixed sample point, so they can be treated as a function on finite sets.
-/

noncomputable section
namespace Soria.Sweep

abbrev Mean := Finset ℕ → ℝ
abbrev Pay := Finset ℕ → ℕ → ℝ

structure Event where
  s : Finset ℕ
  a : ℕ
  b : ℕ

/-- A history is stored most recent event first. -/
inductive Path (start : List ℕ) : List ℕ → List Event → Prop
  | nil : Path start start []
  | swap {l r : List ℕ} {a b : ℕ} {h : List Event} (lt : a < b)
      (prev : Path start (l ++ a :: b :: r) h) :
      Path start (l ++ b :: a :: r) (⟨l.toFinset, a, b⟩ :: h)

def inc (F : Mean) (s : Finset ℕ) (a : ℕ) : ℝ := F (insert a s) - F s
def cut (F : Mean) (s : Finset ℕ) (a : ℕ) : ℝ := if F s ≤ 1 then inc F s a else 0

def mixed (F : Mean) (e : Event) : ℝ :=
  F (insert e.b (insert e.a e.s)) - F (insert e.a e.s) - F (insert e.b e.s) + F e.s

def stopped (F : Mean) (e : Event) : ℝ := if F e.s ≤ 1 then mixed F e else 0

def charge (t : Finset ℕ) (u : Pay) (s : Finset ℕ) : List ℕ → ℝ
  | [] => 0
  | a :: w => (if a ∈ t then u s a else 0) + charge t u (insert a s) w

def ready (F : Mean) (t s : Finset ℕ) : List ℕ → Prop
  | [] => True
  | a :: w => (a ∈ t → F s ≤ 1) ∧ ready F t (insert a s) w

variable {F : Mean} {t s : Finset ℕ} {u : Pay}
variable {start w l r : List ℕ} {h : List Event} {a b : ℕ}

theorem charge_append (t : Finset ℕ) (u : Pay) (s : Finset ℕ) (l r : List ℕ) :
    charge t u s (l ++ r) = charge t u s l + charge t u (s ∪ l.toFinset) r := by
  induction l generalizing s with
  | nil => simp [charge]
  | cons a l ih => simp [charge, ih, add_assoc, Finset.insert_union, Finset.union_insert]

theorem charge_cut (hs : ready F t s w) :
    charge t (cut F) s w = charge t (inc F) s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    rw [ready] at hs
    by_cases ht : a ∈ t
    · simp only [charge, ite_eq_left ht, ih hs.2, cut, ite_eq_left (hs.1 ht)]
    · simp only [charge, ite_eq_right ht, ih hs.2]

theorem charge_all (ht : ∀ a ∈ w, a ∈ t) :
    charge t (inc F) s w = F (s ∪ w.toFinset) - F s := by
  induction w generalizing s with
  | nil => simp [charge]
  | cons a w ih =>
    have ha := ht a (by simp)
    have hw : ∀ b ∈ w, b ∈ t := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    simp [charge, ha, ih hw, inc, Finset.insert_union, Finset.union_insert]

theorem charge_none (ht : ∀ a ∈ w, a ∉ t) : charge t u s w = 0 := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have ha := ht a (by simp)
    have hw : ∀ b ∈ w, b ∉ t := fun b hb => ht b (List.mem_cons_of_mem _ hb)
    simp [charge, ha, ih hw]

def correction (F : Mean) (t : Finset ℕ) (e : Event) : ℝ :=
  (if e.a ∈ t then mixed F e else 0) - (if e.b ∈ t then mixed F e else 0)

theorem swap_charge (t : Finset ℕ) (F : Mean) (l r : List ℕ) (a b : ℕ) :
    charge t (inc F) ∅ (l ++ b :: a :: r) =
      charge t (inc F) ∅ (l ++ a :: b :: r) + correction F t ⟨l.toFinset, a, b⟩ := by
  rw [charge_append, charge_append]
  by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;>
    simp [charge, inc, correction, mixed, ha, hb, Finset.insert_comm a b] <;> ring

theorem changes (p : Path start w h) (F : Mean) (t : Finset ℕ) :
    charge t (inc F) ∅ w =
      charge t (inc F) ∅ start + (h.map (correction F t)).sum := by
  induction p with
  | nil => simp
  | swap lt prev ih =>
    rw [swap_charge, ih, List.map_cons, List.sum_cons]
    ring

/-- Once b has moved before a, no later allowed move can undo the exchange. -/
def before (a b : ℕ) (w : List ℕ) := w.Pairwise (fun x y => x = a → y ≠ b)

lemma before_missing (hmiss : a ∉ w ∨ b ∉ w) : before a b w := by
  unfold before
  induction w with
  | nil => exact List.Pairwise.nil
  | cons x w ih =>
    simp only [List.mem_cons] at hmiss
    rw [List.pairwise_cons]
    exact ⟨by grind, ih (by grind)⟩

theorem now_before (hab : a < b) (hn : (l ++ a :: b :: r).Nodup) :
    before a b (l ++ b :: a :: r) := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hn
  simp only [before, List.pairwise_append, List.pairwise_cons, List.mem_cons]
  refine ⟨?_, ?_, ?_⟩
  · apply before_missing
    grind
  · refine ⟨?_, ?_, ?_⟩
    · grind
    · grind
    · apply before_missing
      grind
  · grind

theorem still_before {x y : ℕ} (hab : a < b) (hxy : x < y)
    (hp : before a b (l ++ x :: y :: r)) : before a b (l ++ y :: x :: r) := by
  simp only [before, List.pairwise_append, List.pairwise_cons, List.mem_cons] at hp ⊢
  grind

theorem nodup (p : Path start w h) (hn : start.Nodup) : w.Nodup := by
  induction p with
  | nil => exact hn
  | @swap l r a b h lt prev ih =>
    exact ((List.Perm.swap b a r).append_left l).nodup_iff.mp ih

theorem reversed (p : Path start w h) (hn : start.Nodup) {e : Event} (he : e ∈ h) :
    e.a < e.b ∧ before e.a e.b w := by
  induction p with
  | nil => simp at he
  | @swap l r a b h lt prev ih =>
    rcases List.mem_cons.mp he with rfl | hold
    · exact ⟨lt, now_before lt (nodup prev hn)⟩
    · exact ⟨(ih hold).1, still_before (ih hold).1 lt (ih hold).2⟩

theorem mem_right (p : Path start w h) {e : Event} (he : e ∈ h) : e.b ∈ w := by
  induction p with
  | nil => simp at he
  | @swap l r a b h lt prev ih =>
    rcases List.mem_cons.mp he with rfl | hold
    · simp
    · exact ((List.Perm.swap b a r).append_left l).mem_iff.mp (ih hold)

theorem crosses (p : Path start (l ++ r) h) (hn : start.Nodup)
    {e : Event} (he : e ∈ h) (ha : e.a ∈ l) : e.b ∈ l := by
  rcases List.mem_append.mp (mem_right p he) with hl | hr
  · exact hl
  · have hb := (reversed p hn he).2
    exact False.elim ((List.pairwise_append.mp hb).2.2 _ ha _ hr rfl rfl)

def debit (z : Event → ℝ) (t : Finset ℕ) (e : Event) : ℝ :=
  if e.a ∉ t ∧ e.b ∈ t then z e else 0

theorem signed_sum (F : Mean) (h : List Event) (t : Finset ℕ)
    (hdir : ∀ e ∈ h, e.a ∈ t → e.b ∈ t) :
    (h.map (correction F t)).sum = -(h.map (debit (mixed F) t)).sum := by
  induction h with
  | nil => simp
  | cons e h ih =>
    have hd := hdir e (by simp)
    have ht := ih (fun e he => hdir e (List.mem_cons_of_mem _ he))
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ht]
    by_cases ha : e.a ∈ t
    · simp [correction, debit, ha, hd ha]
    · by_cases hb : e.b ∈ t <;> simp [correction, debit, ha, hb]
      ring

/-- Formula (8), summing the exchanged pairs which cross the final prefix. -/
theorem reconstruct (p : Path start (l ++ r) h) (hn : start.Nodup) (F : Mean) :
    F l.toFinset = F ∅ + charge l.toFinset (inc F) ∅ start -
      (h.map (debit (mixed F) l.toFinset)).sum := by
  have dis := (List.nodup_append.mp (nodup p hn)).2.2
  have hl : ∀ a ∈ l, a ∈ l.toFinset := by simp
  have hr : ∀ a ∈ r, a ∉ l.toFinset := by
    intro a ha
    exact fun hm => dis a (List.mem_toFinset.mp hm) a ha rfl
  have hd : ∀ e ∈ h, e.a ∈ l.toFinset → e.b ∈ l.toFinset := by
    intro e he ha
    exact List.mem_toFinset.mpr (crosses p hn he (List.mem_toFinset.mp ha))
  have eq := changes p F l.toFinset
  rw [charge_append, charge_all hl, charge_none hr, Finset.empty_union, add_zero,
    signed_sum F h _ hd] at eq
  rw [← sub_add_cancel (F l.toFinset) (F ∅), eq]
  ring

/-- Formula (9). At the first crossing each relevant initial parent and
every exchange parent has already been tested. Only those bounds are needed. -/
theorem reconstruct_stopped (p : Path start (l ++ r) h) (hn : start.Nodup)
    (initial : ready F l.toFinset ∅ start) (parents : ∀ e ∈ h, F e.s ≤ 1) :
    F l.toFinset = F ∅ + charge l.toFinset (cut F) ∅ start -
      (h.map (debit (stopped F) l.toFinset)).sum := by
  have eq : h.map (debit (stopped F) l.toFinset) =
      h.map (debit (mixed F) l.toFinset) := by
    apply List.map_congr_left
    intro e he
    simp [debit, stopped, parents e he]
  rw [charge_cut initial, eq]
  exact reconstruct p hn F

/-- Exactly the tests already performed before the next exchange. -/
def seen (start : List ℕ) (h : List Event) (s : Finset ℕ) : Prop :=
  (∃ k : ℕ, (start.take k).toFinset = s) ∨ ∃ e ∈ h, insert e.b e.s = s

theorem take_swap (l r : List ℕ) (a b k : ℕ) :
    ((l ++ b :: a :: r).take k).toFinset = ((l ++ a :: b :: r).take k).toFinset ∨
    ((l ++ b :: a :: r).take k).toFinset = insert b l.toFinset := by
  induction l generalizing k with
  | nil =>
    match k with
    | 0 => exact Or.inl rfl
    | 1 => simp
    | k + 2 => simp [Finset.insert_comm a b]
  | cons x l ih =>
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.toFinset_cons]
      rcases ih k with h | h
      · exact Or.inl (congrArg (insert x) h)
      · exact Or.inr (by rw [h, Finset.insert_comm x b])

theorem seen_more {e : Event} (hs : seen start h s) : seen start (e :: h) s := by
  rcases hs with hold | ⟨u, hu, eq⟩
  · exact Or.inl hold
  · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, eq⟩

theorem prefix_seen (p : Path start w h) (k : ℕ) : seen start h (w.take k).toFinset := by
  induction p with
  | nil => exact Or.inl ⟨k, rfl⟩
  | @swap l r a b h lt prev ih =>
    rcases take_swap l r a b k with eq | eq
    · rw [eq]
      exact seen_more ih
    · exact Or.inr ⟨_, List.mem_cons_self, eq.symm⟩

theorem left_seen (p : Path start (l ++ r) h) : seen start h l.toFinset := by
  simpa using prefix_seen p l.length

theorem parents_seen (p : Path start w h) {e : Event} (he : e ∈ h) : seen start h e.s := by
  induction p with
  | nil => simp at he
  | swap lt prev ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact seen_more (left_seen prev)
    · exact seen_more (ih he)

theorem ready_of_bounded
    (hb : ∀ k : ℕ, k < w.length → F (s ∪ (w.take k).toFinset) ≤ 1) :
    ready F t s w := by
  induction w generalizing s with
  | nil => trivial
  | cons a w ih =>
    rw [ready]
    refine ⟨fun _ => ?_, ih ?_⟩
    · simpa using hb 0 (by simp)
    · intro k hk
      simpa [Finset.insert_union, Finset.union_insert] using hb (k+1) (by simpa using hk)

/-- A later first crossing. All earlier tests are bounded, including the
initial word. No assumption is made on the new value or on future tests. -/
theorem next_prefix (p : Path start (l ++ a :: b :: r) h) (hn : start.Nodup)
    (lt : a < b) (old : ∀ s, seen start h s → F s ≤ 1) :
    let t := insert b l.toFinset
    let events := (⟨l.toFinset, a, b⟩ : Event) :: h
    F t = F ∅ + charge t (cut F) ∅ start - (events.map (debit (stopped F) t)).sum := by
  have ext : Path start ((l ++ [b]) ++ a :: r) (⟨l.toFinset, a, b⟩ :: h) := by
    simpa using Path.swap lt p
  have init : ready F (l ++ [b]).toFinset ∅ start := by
    apply ready_of_bounded
    intro k _
    rw [Finset.empty_union]
    exact old _ (Or.inl ⟨k, rfl⟩)
  have par : ∀ e ∈ (⟨l.toFinset, a, b⟩ : Event) :: h, F e.s ≤ 1 := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact old _ (left_seen p)
    · exact old _ (parents_seen p he)
  simpa [Finset.union_insert] using reconstruct_stopped ext hn init par

/-- In the initial word only shorter prefixes have been tested. -/
theorem initial_prefix (hn : (l ++ r).Nodup)
    (old : ∀ k : ℕ, k < l.length → F (l.take k).toFinset ≤ 1) :
    F l.toFinset = F ∅ + charge l.toFinset (cut F) ∅ (l ++ r) := by
  have hl : ∀ a ∈ l, a ∈ l.toFinset := by simp
  have hr : ∀ a ∈ r, a ∉ l.toFinset := by
    intro a ha hm
    exact (List.nodup_append.mp hn).2.2 a (List.mem_toFinset.mp hm) a ha rfl
  have hi : ready F l.toFinset ∅ l := by
    apply ready_of_bounded
    simpa using old
  rw [charge_append, charge_none hr, add_zero, charge_cut hi, charge_all hl, Finset.empty_union]
  ring

#print axioms reconstruct
#print axioms reconstruct_stopped
#print axioms next_prefix
#print axioms initial_prefix

end Soria.Sweep
