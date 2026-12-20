import SoriaMaximal
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Actual conditional means on a fair bit cube

We retain the indicated bits of x and fill every other bit from y.
Uniformly averaging in y is exactly conditional expectation. A flip of an
unrevealed bit preserves this average. The parent cutoff respects that flip.
-/

noncomputable section
namespace Soria.Cube
open Soria.Maximal

abbrev Point (A : Type) := A → Bool
variable {A : Type} [Fintype A] [DecidableEq A] {S T : Finset A} {a b : A}

def fill (S : Finset A) (x y : Point A) : Point A :=
  fun i => if i ∈ S then x i else y i

def flip (a : A) (x : Point A) : Point A :=
  fun i => if i = a then !(x i) else x i

omit [Fintype A] in
lemma flip_twice (a : A) (x : Point A) : flip a (flip a x) = x := by
  funext i
  by_cases h : i = a <;> simp [flip, h]

def av (S : Finset A) : (Point A → ℝ) →ₗ[ℝ] (Point A → ℝ) where
  toFun f x := (Fintype.card (Point A) : ℝ)⁻¹ * ∑ y, f (fill S x y)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c u := by
    funext x
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring

lemma av_eq (S : Finset A) (f : Point A → ℝ) (x : Point A) :
    av S f x = (Fintype.card (Point A) : ℝ)⁻¹ * ∑ y, f (fill S x y) := rfl

lemma av_mono (S : Finset A) : Monotone (av S) := by
  intro u v h x
  rw [av_eq, av_eq]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma av_symm (S : Finset A) (u v : Point A → ℝ) :
    dot (av S u) v = dot u (av S v) := by
  let σ : Point A × Point A → Point A × Point A :=
    fun p => (fill S p.1 p.2, fill S p.2 p.1)
  have rev : ∀ p, σ (σ p) = p := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ S <;> simp [σ, fill, h]
  unfold dot
  simp only [av_eq, Finset.mul_sum, Finset.sum_mul]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  apply Finset.sum_nbij' σ σ (by simp) (by simp) (fun p _ => rev p) (fun p _ => rev p)
  intro p _
  change _ = u (σ p).1 * (_ * v (σ (σ p)).1)
  rw [rev]
  dsimp [σ]
  ring

def Uses (S : Finset A) (f : Point A → ℝ) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

lemma depends (f : Point A → ℝ) (st : S ⊆ T) : Uses T (av S f) := by
  intro x y h
  rw [av_eq, av_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  funext i
  by_cases hi : i ∈ S
  · simp [fill, hi, h i (st hi)]
  · simp [fill, hi]

lemma fixed {f : Point A → ℝ} (h : Uses S f) : av S f = f := by
  funext x
  have hc : ∀ y, f (fill S x y) = f x :=
    fun y => h _ _ (fun i hi => by simp [fill, hi])
  have hp : 0 < (Fintype.card (Point A) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  simp only [av_eq, hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hp.ne' _

variable {I : Type} [LinearOrder I]

def averages (U : I → Finset A) (hu : Monotone U) : Averages (Point A) I where
  op i := av (U i)
  mono _ := av_mono _
  symm _ := av_symm _
  refine _ _ h f := fixed (depends f (hu h))
  stable i f g hf hg := by
    apply fixed
    intro x y h
    have eq (u : Point A → ℝ) (he : av (U i) u = u) : u x = u y := by
      simpa only [he] using depends u (show U i ⊆ U i from le_rfl) x y h
    simp only [Pi.sup_apply, eq f hf, eq g hg]

lemma sum_flip (a : A) (f : Point A → ℝ) : ∑ y, f (flip a y) = ∑ y, f y :=
  Finset.sum_nbij' (flip a) (flip a) (by simp) (by simp)
    (fun y _ => flip_twice a y) (fun y _ => flip_twice a y) (fun _ _ => rfl)

lemma unchanged (f : Point A → ℝ) (ha : a ∉ S) (x : Point A) :
    av S f (flip a x) = av S f x := by
  apply depends f (show S ⊆ S from le_rfl)
  intro i hi
  have h : i ≠ a := by rintro rfl; exact ha hi
  simp [flip, h]

omit [Fintype A] in
lemma replace_bit (ha : a ∉ S) (u v x : Point A)
    (matcha : u a = v a) (rest : ∀ i, i ≠ a → u i = x i) :
    ∀ y : Point A, (∀ i, i ≠ a → y i = v i) →
      fill (insert a S) u y = fill S x v := by
  intro y hy
  funext i
  by_cases hi : i = a
  · subst i
    simp [fill, ha, matcha]
  · simp [fill, hi, rest i hi, hy i hi]

lemma children (f : Point A → ℝ) (ha : a ∉ S) (x : Point A) :
    av (insert a S) f x + av (insert a S) f (flip a x) = 2 * av S f x := by
  have eq (y : Point A) : f (fill (insert a S) x y) + f (fill (insert a S) (flip a x) y) =
      f (fill S x y) + f (fill S x (flip a y)) := by
    have hx : ∀ i, i ≠ a → flip a x i = x i := fun i h => by simp [flip, h]
    have hy : ∀ i, i ≠ a → y i = flip a y i := fun i h => by simp [flip, h]
    by_cases h : x a = y a
    · rw [replace_bit ha x y x h (fun _ _ => rfl) y (fun _ _ => rfl),
        replace_bit ha (flip a x) (flip a y) x (by simp [flip, h]) hx y hy]
    · have nh : x a = !(y a) := by
        revert h
        cases x a <;> cases y a <;> simp
      rw [replace_bit ha x (flip a y) x (by simp [flip, nh]) (fun _ _ => rfl) y hy,
        replace_bit ha (flip a x) y x (by simp [flip, nh]) hx y (fun _ _ => rfl), add_comm]
  simp only [av_eq]
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun y _ => eq y),
    Finset.sum_add_distrib, sum_flip a (fun y => f (fill S x y))]
  ring

lemma cancels {g : Point A → ℝ} (ha : a ∉ S)
    (odd : ∀ x, g (flip a x) = - g x) : av S g = 0 := by
  funext x
  have eq (y : Point A) : fill S x (flip a y) = flip a (fill S x y) := by
    funext i
    by_cases hi : i = a <;> simp [fill, flip, hi, ha]
  have h := sum_flip a (fun y => g (fill S x y))
  simp only [eq, odd, Finset.sum_neg_distrib] at h
  have h0 : ∑ y, g (fill S x y) = 0 := by linarith only [h]
  rw [av_eq, h0, mul_zero]
  rfl

def first (f : Point A → ℝ) (S : Finset A) (a : A) : Point A → ℝ :=
  fun x => if av S f x ≤ 1 then av (insert a S) f x - av S f x else 0

def interaction (f : Point A → ℝ) (S : Finset A) (a b : A) : Point A → ℝ :=
  fun x => if av S f x ≤ 1 then av (insert a (insert b S)) f x -
    av (insert a S) f x - av (insert b S) f x + av S f x else 0

lemma first_flip (f : Point A → ℝ) (ha : a ∉ S) (x : Point A) :
    first f S a (flip a x) = -first f S a x := by
  unfold first
  rw [unchanged f ha]
  split
  · linarith only [children f ha x]
  · simp

lemma interaction_flip (f : Point A → ℝ) (ha : a ∉ S) (ne : a ≠ b) (x : Point A) :
    interaction f S a b (flip a x) = -interaction f S a b x := by
  have hab : a ∉ insert b S := by simp [ha, ne]
  unfold interaction
  rw [unchanged f ha, unchanged f hab]
  split
  · linarith only [children f ha x, children f hab x]
  · simp

lemma interaction_symm (f : Point A → ℝ) (S : Finset A) (a b : A) :
    interaction f S a b = interaction f S b a := by
  funext x
  unfold interaction
  rw [Finset.insert_comm a b]
  split
  · ring
  · rfl

lemma first_fixed (f : Point A → ℝ) (st : S ⊆ T) (ht : a ∈ T) :
    av T (first f S a) = first f S a := by
  apply fixed
  intro x y h
  have h1 := depends f st x y h
  have h2 := depends f (Finset.insert_subset ht st) x y h
  simp only [first, h1, h2]

lemma interaction_fixed (f : Point A → ℝ) (st : S ⊆ T) (ht : a ∈ T) (hb : b ∈ T) :
    av T (interaction f S a b) = interaction f S a b := by
  apply fixed
  intro x y h
  have h1 := depends f st x y h
  have h2 := depends f (Finset.insert_subset ht st) x y h
  have h3 := depends f (Finset.insert_subset hb st) x y h
  have h4 := depends f (Finset.insert_subset ht (Finset.insert_subset hb st)) x y h
  simp only [interaction, h1, h2, h3, h4]

/-- At level p the bit a becomes visible. All bits in S are then visible. -/
def Revealed (U : I → Finset A) (p : I) (a : A) (S : Finset A) : Prop :=
  (∀ r, a ∈ U r ↔ p ≤ r) ∧ S ⊆ U p

variable {U : I → Finset A} {p : I}

lemma first_projection (f : Point A → ℝ) (hu : Monotone U)
    (ha : a ∉ S) (vis : Revealed U p a S) (r : I) :
    av (U r) (first f S a) = if p ≤ r then first f S a else 0 := by
  split
  next h => exact first_fixed f (vis.2.trans (hu h)) ((vis.1 r).mpr h)
  next h => exact cancels (mt (vis.1 r).mp h) (first_flip f ha)

lemma pair_projection (f : Point A → ℝ) (hu : Monotone U)
    (ha : a ∉ S) (ne : a ≠ b) (vis : Revealed U p a (insert b S)) (r : I) :
    av (U r) (interaction f S a b) = if p ≤ r then interaction f S a b else 0 := by
  split
  next h =>
    obtain ⟨hb, hs⟩ := Finset.insert_subset_iff.mp (vis.2.trans (hu h))
    exact interaction_fixed f hs ((vis.1 r).mpr h) hb
  next h => exact cancels (mt (vis.1 r).mp h) (interaction_flip f ha ne)

variable {J : Type} [LinearOrder J] {V : J → Finset A} [Fintype I] [Fintype J]

theorem first_bound (f : Point A → ℝ) (hu : Monotone U) (d : I → Point A → ℝ)
    (data : ∀ p, d p = 0 ∨ ∃ S a, d p = first f S a ∧ a ∉ S ∧ Revealed U p a S) :
    ∃ v : Point A → ℝ, (∀ (r : I) x, |(∑ p, if p ≤ r then d p else 0) x| ≤ v x) ∧
      dot v v ≤ 4 * ∑ p, dot (d p) (d p) := by
  apply single (averages U hu) d
  intro p r
  rcases data p with zero | ⟨S, a, e, ha, va⟩
  · simp [zero]
  · rw [e]
    exact first_projection f hu ha va r

/-- Each nonzero entry is an actual clipped interaction. The sets of
revealed bits can differ from entry to entry outside the two strings. -/
theorem mixed_bound (f : Point A → ℝ) (hu : Monotone U) (hv : Monotone V)
    (z : I × J → Point A → ℝ)
    (data : ∀ k, z k = 0 ∨ ∃ S a b, z k = interaction f S a b ∧
      a ∉ S ∧ b ∉ S ∧ a ≠ b ∧ Revealed U k.1 a (insert b S) ∧
      Revealed V k.2 b (insert a S)) :
    ∃ v : Point A → ℝ, (∀ (r : I) (s : J) x,
      |(∑ k : I × J, if r < k.1 ∧ k.2 ≤ s then z k else 0) x| ≤ v x) ∧
      dot v v ≤ 36 * ∑ k, dot (z k) (z k) := by
  apply block (averages U hu) (averages V hv) z
  · intro k r
    rcases data k with zero | ⟨S, a, b, e, ha, _, ne, va, _⟩
    · simp [zero]
    · rw [e]
      exact pair_projection f hu ha ne va r
  · intro k s
    rcases data k with zero | ⟨S, a, b, e, _, hb, ne, _, vb⟩
    · simp [zero]
    · rw [e, interaction_symm f S a b]
      exact pair_projection f hv hb ne.symm vb s

#print axioms first_bound
#print axioms mixed_bound

end Soria.Cube
