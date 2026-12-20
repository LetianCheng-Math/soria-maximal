import SoriaSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The path estimates in Sections 4–5

The hypotheses are local inequalities at a single parent. The results are
deterministic, so the costs may already be averaged over the sample space.
-/

noncomputable section
namespace Soria.Sweep

variable {H : Mean} {start w l r : List ℕ} {h : List Event} {s : Finset ℕ}
  {a b : ℕ} {W : ℕ → ℝ} {D : ℝ}

/-- Accumulate an arbitrary payment along a word of refinements. -/
def along (u : Pay) (s : Finset ℕ) : List ℕ → ℝ
  | [] => 0
  | a :: w => u s a + along u (insert a s) w

lemma along_append (u : Pay) (s : Finset ℕ) (l r : List ℕ) :
    along u s (l ++ r) = along u s l + along u (s ∪ l.toFinset) r := by
  induction l generalizing s with
  | nil => simp [along]
  | cons a l ih => simp [along, ih, Finset.insert_union, Finset.union_insert, add_assoc]

lemma along_bound {u : Pay} {C : ℝ} (hu : ∀ t a, u t a ≤ C * inc H t a) :
    along u s w ≤ C * (H (s ∪ w.toFinset) - H s) := by
  induction w generalizing s with
  | nil => simp [along]
  | cons a w ih =>
    simp only [along, List.toFinset_cons, Finset.union_insert]
    refine (add_le_add (hu s a) (ih (s := insert a s))).trans_eq ?_
    rw [Finset.insert_union]
    unfold inc
    ring

/-- Single-axis cost from the local conditional variance estimate. -/
theorem initial_energy {u : Pay} (hu : ∀ t a, u t a ≤ 6 * inc H t a) :
    along u ∅ w ≤ 6 * (H w.toFinset - H ∅) := by
  simpa using along_bound (w := w) (s := ∅) hu

def potential (H : Mean) (W : ℕ → ℝ) (w : List ℕ) : ℝ :=
  along (fun t a => W a * inc H t a) ∅ w

theorem potential_bounds (m : ∀ t a, 0 ≤ inc H t a)
    (weights : ∀ a, 0 ≤ W a ∧ W a ≤ D) :
    0 ≤ potential H W w ∧ potential H W w ≤ D * (H w.toFinset - H ∅) := by
  constructor
  · suffices hh : ∀ s, 0 ≤ along (fun t a => W a * inc H t a) s w from hh ∅
    induction w with
    | nil => exact fun _ => le_rfl
    | cons a w ih =>
      intro s
      rw [along]
      exact add_nonneg (mul_nonneg (weights a).1 (m s a)) (ih _)
  · simpa [potential] using along_bound (s := ∅) (w := w)
      (u := fun t a => W a * inc H t a)
      (fun t a => mul_le_mul_of_nonneg_right (weights a).2 (m t a))

theorem potential_step (l r : List ℕ) (a b : ℕ) (H : Mean) (W : ℕ → ℝ) :
    potential H W (l ++ b :: a :: r) - potential H W (l ++ a :: b :: r) =
    (W a - W b) * mixed H ⟨l.toFinset, a, b⟩ := by
  unfold potential
  rw [along_append, along_append]
  simp only [along, Finset.empty_union, inc, mixed, Finset.insert_comm a b]
  ring

/-- All intermediate states can be discarded after charging the path. -/
lemma path_charge (p : Path start w h) (cost : Event → ℝ)
    (priced : ∀ e ∈ h, cost e ≤ 864 * mixed H e)
    (gap : ∀ e ∈ h, 0 ≤ mixed H e)
    (sep : ∀ e ∈ h, 1 ≤ W e.a - W e.b) :
    (h.map cost).sum ≤ 864 * (potential H W w - potential H W start) := by
  induction p with
  | nil => simp
  | @swap l r a b h lt prev ih =>
    let e : Event := ⟨l.toFinset, a, b⟩
    have mem : e ∈ e :: h := List.mem_cons_self
    have prevb := ih (fun x hx => priced x (by simp [hx]))
      (fun x hx => gap x (by simp [hx])) (fun x hx => sep x (by simp [hx]))
    have hstep : cost e ≤ 864 * (potential H W (l ++ b :: a :: r) -
        potential H W (l ++ a :: b :: r)) := by
      rw [potential_step]
      exact (priced e mem).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (gap e mem) (sep e mem)) (by norm_num))
    rw [List.map_cons, List.sum_cons]
    exact (add_le_add hstep prevb).trans_eq (by ring)

/-- Estimate (6), with the sharper telescoping difference on the right. -/
theorem path_energy (p : Path start w h) (cost : Event → ℝ)
    (priced : ∀ e ∈ h, cost e ≤ 864 * mixed H e)
    (gap : ∀ e ∈ h, 0 ≤ mixed H e)
    (sep : ∀ e ∈ h, 1 ≤ W e.a - W e.b)
    (m : ∀ t a, 0 ≤ inc H t a) (weights : ∀ a, 0 ≤ W a ∧ W a ≤ D) :
    (h.map cost).sum ≤ 864 * D * (H w.toFinset - H ∅) := by
  have h0 := (potential_bounds (w := start) m weights).1
  have h1 := (potential_bounds (w := w) m weights).2
  linarith only [h0, h1, path_charge p cost priced gap sep]

/-- A future exchange always had its left bit before its right bit. -/
lemma future_order (p : Path start w h) {e : Event} (he : e ∈ h) :
    ¬ before e.a e.b start := by
  have preserve : ∀ {u v : List ℕ} {g : List Event}, Path u v g →
      ∀ {i j : ℕ}, i < j → before i j u → before i j v := by
    intro u v g q i j lt init
    induction q with
    | nil => exact init
    | swap hxy prev ih => exact still_before lt hxy ih
  induction p with
  | nil => simp at he
  | @swap l r a b h lt prev ih =>
    rcases List.mem_cons.mp he with rfl | old
    · intro ini
      have hbad := (List.pairwise_append.mp (preserve prev lt ini)).2.1
      exact (List.pairwise_cons.mp hbad).1 b (by simp) rfl rfl
    · exact ih old

/-- Any future event that would enter the mixed sum at an earlier prefix
is impossible. This permits the same full array at every stopping location. -/
theorem future_zero (p : Path (l ++ r) w h) (z : Event → ℝ)
    (hn : (l ++ r).Nodup) {e : Event} (he : e ∈ h) :
    debit z l.toFinset e = 0 := by
  unfold debit
  apply ite_eq_right
  intro bad
  have ha : e.a ∉ l := fun hl => bad.1 (List.mem_toFinset.mpr hl)
  have hb : e.b ∉ r := fun hr =>
    (List.nodup_append.mp hn).2.2 _ (List.mem_toFinset.mp bad.2) _ hr rfl
  apply future_order p he
  apply List.pairwise_append.mpr
  refine ⟨before_missing (Or.inl ha), before_missing (Or.inr hb), ?_⟩
  exact fun x hx _ _ eq => (ha (eq ▸ hx)).elim

theorem full_history {v : List ℕ} {g : List Event} (p : Path start (l ++ r) h)
    (q : Path (l ++ r) v g) (hn : start.Nodup) {F : Mean}
    (initial : ready F l.toFinset ∅ start) (parents : ∀ e ∈ h, F e.s ≤ 1) :
    F l.toFinset = F ∅ + charge l.toFinset (cut F) ∅ start -
      ((g ++ h).map (debit (stopped F) l.toFinset)).sum := by
  have eq : g.map (debit (stopped F) l.toFinset) = g.map (fun _ => (0 : ℝ)) :=
    List.map_congr_left fun _ he => future_zero q _ (nodup p hn) he
  have hz : ∀ v : List Event, (v.map (fun _ => (0 : ℝ))).sum = 0 := by
    intro v
    induction v with
    | nil => rfl
    | cons x v ih => rw [List.map_cons, List.sum_cons, ih, zero_add]
  rw [List.map_append, List.sum_append, eq, hz, zero_add]
  exact reconstruct_stopped p hn initial parents

#print axioms initial_energy
#print axioms path_energy
#print axioms full_history

end Soria.Sweep
