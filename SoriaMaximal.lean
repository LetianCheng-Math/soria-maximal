import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The maximal estimate for a block of mixed differences

On a finite sample space we use unnormalized sums. The hypotheses on the
averaging operators are proved by averaging on each atom in the paper.
No commutation hypothesis between the two families is needed here.
-/

noncomputable section
namespace Soria.Maximal

variable {Ω I J : Type} [Fintype Ω] [LinearOrder I] [LinearOrder J]

def dot (f g : Ω → ℝ) : ℝ := ∑ x, f x * g x

/-- The algebra of conditional averages on a finite refining partition. -/
structure Averages (Ω I : Type) [Fintype Ω] [LinearOrder I] where
  op : I → (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)
  mono : ∀ i, Monotone (op i)
  symm : ∀ i f g, dot (op i f) g = dot f (op i g)
  refine : ∀ i j, j ≤ i → ∀ f, op i (op j f) = op j f
  stable : ∀ i f g, op i f = f → op i g = g → op i (f ⊔ g) = f ⊔ g

lemma dot_zero (f : Ω → ℝ) : dot 0 f = 0 := by simp [dot]
lemma dot_zero' (f : Ω → ℝ) : dot f 0 = 0 := by simp [dot]
lemma dot_sub (f g h : Ω → ℝ) : dot f (g-h) = dot f g - dot f h := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

variable (P : Averages Ω I)

def record (f : Ω → ℝ) : List I → Ω → ℝ
  | [] => 0
  | i :: l => record f l ⊔ P.op i f

lemma record_fixed (f : Ω → ℝ) (i : I) (l : List I) (h : ∀ j ∈ l, j ≤ i) :
    P.op i (record P f l) = record P f l := by
  induction l with
  | nil => simp [record]
  | cons j l ih =>
    rw [record]
    exact P.stable _ _ _ (ih (fun k hk => h k (by simp [hk])))
      (P.refine _ _ (h j (by simp)) f)

lemma record_dominates (f : Ω → ℝ) (l : List I) (i : I) (hi : i ∈ l) :
    P.op i f ≤ record P f l := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [record]
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_sup_right
    · exact (ih h).trans le_sup_left

lemma increase (a b : ℝ) : (a ⊔ b)*(a ⊔ b) - a*a ≤ 2 * (b*((a ⊔ b)-a)) := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h]
    nlinarith [sq_nonneg (a-b)]
  · simp [sup_eq_left.mpr h]

/-- A discrete proof of the maximal estimate, with no level-set integrals. -/
theorem record_estimate (f : Ω → ℝ) (l : List I) (hl : l.Pairwise (· ≥ ·)) :
    dot (record P f l) (record P f l) ≤ 2 * dot f (record P f l) := by
  induction l with
  | nil => simp [record, dot]
  | cons i l ih =>
    obtain ⟨h, hl'⟩ := List.pairwise_cons.mp hl
    let u := record P f l
    let v := record P f (i :: l)
    have hu : P.op i u = u := record_fixed P f i l h
    have hv : P.op i v = v := P.stable i u (P.op i f) hu (P.refine i i le_rfl f)
    have d : dot v v - dot u u ≤ 2 * dot (P.op i f) (v-u) := by
      unfold dot
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      exact increase (u x) (P.op i f x)
    rw [P.symm, map_sub, hv, hu, dot_sub] at d
    have h0 : dot u u ≤ 2 * dot f u := ih hl'
    change dot v v ≤ 2 * dot f v
    linarith only [d, h0]

variable [Fintype I]

def peak (f : Ω → ℝ) := record P (fun x => |f x|) (Finset.univ.sort (· ≥ ·))

omit [Fintype I] in
lemma abs_average {u v : Ω → ℝ} (i : I) (h : ∀ x, |u x| ≤ v x) :
    ∀ x, |P.op i u x| ≤ P.op i v x := by
  have l : -u ≤ v := fun x => (neg_le_abs (u x)).trans (h x)
  have r : u ≤ v := fun x => (le_abs_self (u x)).trans (h x)
  have pl := P.mono i l
  rw [map_neg] at pl
  exact fun x => abs_le.mpr ⟨neg_le.mp (pl x), P.mono i r x⟩

lemma peak_ge (f : Ω → ℝ) (i : I) (x : Ω) : |P.op i f x| ≤ peak P f x := by
  exact (abs_average P (u := f) (v := fun y => |f y|) i (fun _ => le_rfl) x).trans
    (record_dominates P _ (Finset.univ.sort (· ≥ ·)) i (by simp) x)

theorem peak_bound (f : Ω → ℝ) : dot (peak P f) (peak P f) ≤ 4 * dot f f := by
  let v := peak P f
  have h : dot v v ≤ 2 * dot (fun y => |f y|) v :=
    record_estimate P _ _ (Finset.pairwise_sort _ _)
  have k : 4 * dot (fun y => |f y|) v ≤ 4 * dot f f + dot v v := by
    unfold dot
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    nlinarith only [sq_nonneg (2*|f x| - v x), sq_abs (f x)]
  change dot v v ≤ 4 * dot f f
  linarith only [h, k]

/-- Pythagoras for families selected by successive projections. -/
theorem orthogonal_sum {K : Type} [Fintype K] (g : K → Ω → ℝ)
    (ort : ∀ k l, k ≠ l → dot (g k) (g l) = 0) :
    dot (∑ k, g k) (∑ k, g k) = ∑ k, dot (g k) (g k) := by
  classical
  have left (v : Ω → ℝ) : dot (∑ k, g k) v = ∑ k, dot (g k) v := by
    unfold dot
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have right (v : Ω → ℝ) : dot v (∑ k, g k) = ∑ k, dot v (g k) := by
    unfold dot
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [left]
  apply Finset.sum_congr rfl
  intro k _
  rw [right]
  exact Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    (fun l _ h => ort k l (Ne.symm h))

omit [Fintype I] in
lemma different_levels {u v : Ω → ℝ} {p q : I}
    (hu : ∀ r, P.op r u = if p ≤ r then u else 0)
    (hv : ∀ r, P.op r v = if q ≤ r then v else 0) (hne : p ≠ q) :
    dot u v = 0 := by
  rcases lt_or_gt_of_ne hne with lt | lt
  · have e := P.symm p u v
    simpa [hu p, hv p, not_le.mpr lt, dot_zero'] using e
  · have e := P.symm q u v
    simpa [hu q, hv q, not_le.mpr lt, dot_zero] using e.symm

theorem single (d : I → Ω → ℝ)
    (hd : ∀ p r, P.op r (d p) = if p ≤ r then d p else 0) :
    ∃ b : Ω → ℝ, (∀ (r : I) x, |(∑ p, if p ≤ r then d p else 0) x| ≤ b x) ∧
      dot b b ≤ 4 * ∑ p, dot (d p) (d p) := by
  refine ⟨peak P (∑ p, d p), ?_, ?_⟩
  · intro r x
    simpa only [map_sum, hd] using peak_ge P (∑ p, d p) r x
  · have ort := orthogonal_sum d (fun p q => different_levels P (hd p) (hd q))
    rw [← ort]
    exact peak_bound P _

variable (Q : Averages Ω J) [Fintype J]

/-- The difference between a one-coordinate average and a double average. -/
theorem tail_bound (f : Ω → ℝ) :
    ∃ b : Ω → ℝ, (∀ r s x, |Q.op s f x - P.op r (Q.op s f) x| ≤ b x) ∧
      dot b b ≤ 36 * dot f f := by
  let u := peak Q f
  let v := peak P u
  refine ⟨u + v, ?_, ?_⟩
  · intro r s x
    have e : |P.op r (Q.op s f) x| ≤ P.op r u x :=
      abs_average P r (peak_ge Q f s) x
    exact (abs_sub _ _).trans (add_le_add (peak_ge Q f s x)
      (e.trans ((le_abs_self _).trans (peak_ge P u r x))))
  · have a : dot u u ≤ 4 * dot f f := peak_bound Q f
    have b : dot v v ≤ 4 * dot u u := peak_bound P u
    have c : 2 * dot (u+v) (u+v) ≤ 6 * dot u u + 3 * dot v v := by
      unfold dot
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (2*u x - v x)]
    linarith only [a, b, c]

/-- The indices include depth zero. For a bit string the zero row and
zero column are filled with zero, as are the absent exchanges. -/
theorem block (z : I × J → Ω → ℝ)
    (hp : ∀ k r, P.op r (z k) = if k.1 ≤ r then z k else 0)
    (hq : ∀ k s, Q.op s (z k) = if k.2 ≤ s then z k else 0) :
    ∃ b : Ω → ℝ, (∀ (r : I) (s : J) x,
      |(∑ k : I × J, if r < k.1 ∧ k.2 ≤ s then z k else 0) x| ≤ b x) ∧
      dot b b ≤ 36 * ∑ k, dot (z k) (z k) := by
  have ort : ∀ k l, k ≠ l → dot (z k) (z l) = 0 := by
    intro k l hne
    by_cases h : k.1 = l.1
    · exact different_levels Q (hq k) (hq l) (fun h' => hne (Prod.ext h h'))
    · exact different_levels P (hp k) (hp l) h
  obtain ⟨b, hb, size⟩ := tail_bound P Q (∑ k, z k)
  rw [orthogonal_sum z ort] at size
  refine ⟨b, ?_, size⟩
  intro r s x
  have cut : Q.op s (∑ k, z k) - P.op r (Q.op s (∑ k, z k)) =
      ∑ k : I × J, if r < k.1 ∧ k.2 ≤ s then z k else 0 := by
    simp only [map_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : k.2 ≤ s
    · by_cases g : k.1 ≤ r
      · simp [hq, hp, h, g, not_lt.mpr g]
      · simp [hq, hp, h, g, lt_of_not_ge g]
    · simp [hq, h]
  rw [← cut]
  exact hb r s x

#print axioms peak_bound
#print axioms single
#print axioms block

end Soria.Maximal
