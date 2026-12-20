import SoriaCube
import SoriaEntropy

/-!
# From an individual table to the entropy increments of Section 4

All sums use counting measure. The entropy below agrees with Φ up to an
affine term. Both first and mixed gaps are unchanged by this choice.
-/

noncomputable section
namespace Soria.Cube
open Real Soria.Maximal

def theta (x : ℝ) := ent (x+1) + ent (x+2)
def cost (x m : ℝ) := loss (x+1) (m+1) + loss (x+2) (m+2)

lemma cost_small {x y C : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 2*(x+y) ≤ C) :
    (x-y)^2 ≤ C * loss x y := by
  have hs : (√x + √y)^2 ≤ C := by
    nlinarith only [h, sq_sqrt hx.le, sq_sqrt hy.le, sq_nonneg (√x - √y)]
  have eq : (x-y)^2 = (√x + √y)^2 * (√x - √y)^2 := by
    rw [← mul_pow]
    have e : (√x + √y) * (√x - √y) = x-y := by
      nlinarith only [sq_sqrt hx.le, sq_sqrt hy.le]
    rw [e]
  rw [eq]
  exact mul_le_mul hs (root_cost hx hy) (sq_nonneg _) ((sq_nonneg _).trans hs)

lemma cut_cost {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (h : x ≤ 2*m) :
    (if m ≤ 1 then x-m else 0)^2 ≤ 6 * cost x m := by
  unfold cost
  split
  next u =>
    have p := cost_small (x := x+1) (y := m+1) (C := 10)
      (by linarith) (by linarith) (by linarith)
    have q := cost_small (x := x+2) (y := m+2) (C := 14)
      (by linarith) (by linarith) (by linarith)
    nlinarith only [p, q, sq_nonneg (x-m)]
  next =>
    have p := cost_nonneg (x := x+1) (y := m+1) (by linarith) (by linarith)
    have q := cost_nonneg (x := x+2) (y := m+2) (by linarith) (by linarith)
    linarith only [p, q]

lemma binary {x y m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+y = 2*m) :
    (if m ≤ 1 then x-m else 0)^2 ≤ 6 * (avg (theta x) (theta y) - theta m) := by
  have he : avg (theta x) (theta y) - theta m = (cost x m + cost y m)/2 := by
    have hy' : y = 2*m-x := by linarith
    rw [hy']
    unfold avg theta ent cost loss
    ring
  have hv : 0 ≤ m := by linarith
  have hs : (if m ≤ 1 then x-m else 0)^2 = (if m ≤ 1 then y-m else 0)^2 := by
    split
    · rw [show x-m = -(y-m) by linarith, neg_sq]
    · rfl
  rw [he]
  linarith only [hs, cut_cost hx hv (by linarith), cut_cost hy hv (by linarith)]

lemma table {x y z w u v r s m : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hu : x+y = 2*u) (hv : z+w = 2*v) (hr : x+z = 2*r) (hs : y+w = 2*s)
    (hm : u+v = 2*m) :
    (if m ≤ 1 then x-r-u+m else 0)^2 ≤ 864 *
      (avg (avg (theta x) (theta y)) (avg (theta z) (theta w)) + theta m -
        avg (theta r) (theta s) - avg (theta u) (theta v)) := by
  have g (t : ℝ) : mean (x+t) (y+t) (z+t) (w+t) = m+t := by unfold mean; linarith
  have e (t : ℝ) : avg (x+t) (y+t) = u+t := by unfold avg; linarith
  have f (t : ℝ) : avg (z+t) (w+t) = v+t := by unfold avg; linarith
  have i (t : ℝ) : avg (x+t) (z+t) = r+t := by unfold avg; linarith
  have j (t : ℝ) : avg (y+t) (w+t) = s+t := by unfold avg; linarith
  have eq : avg (avg (theta x) (theta y)) (avg (theta z) (theta w)) + theta m -
      avg (theta r) (theta s) - avg (theta u) (theta v) = swapCost x y z w := by
    simp only [swapCost, shiftGap, gap, g, e, f, i, j]
    unfold theta avg mean
    ring
  rw [eq]
  split
  next h =>
    rw [show x-r-u+m = Soria.interaction x y z w by unfold Soria.interaction; linarith]
    exact swap_bound hx hy hz hw (by unfold mean; linarith)
  next =>
    linarith only [swap_nonneg hx hy hz hw]

variable {A : Type} [Fintype A] [DecidableEq A] {S : Finset A} {a b : A}
variable {f : Point A → ℝ}

def value (f : Point A → ℝ) (S : Finset A) (x : Point A) := theta (av S f x)
def H (f : Point A → ℝ) (S : Finset A) := ∑ x, value f S x
def blend (a : A) (g : Point A → ℝ) (x : Point A) := avg (g x) (g (flip a x))

lemma blend_sum (a : A) (g : Point A → ℝ) : ∑ x, blend a g x = ∑ x, g x := by
  simp only [blend, avg, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, sum_flip]
  ring

lemma pos (hf : 0 ≤ f) (S : Finset A) (x : Point A) : 0 ≤ av S f x := by
  have h := av_mono S hf
  rw [map_zero] at h
  exact h x

theorem first_energy (hf : 0 ≤ f) (ha : a ∉ S) :
    dot (first f S a) (first f S a) ≤ 6 * (H f (insert a S) - H f S) := by
  have le (x : Point A) : first f S a x * first f S a x ≤
      6 * (blend a (value f (insert a S)) x - value f S x) := by
    rw [← sq]
    exact binary (pos hf _ _) (pos hf _ _) (children f ha x)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => le x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, blend_sum] at h
  exact h

omit [Fintype A] in
lemma flip_comm (ne : a ≠ b) (x : Point A) : flip a (flip b x) = flip b (flip a x) := by
  funext i
  by_cases h : i = a
  · simp [flip, h, ne]
  · simp [flip, h]

theorem exchange_energy (hf : 0 ≤ f) (ha : a ∉ S) (hb : b ∉ S) (ne : a ≠ b) :
    dot (interaction f S a b) (interaction f S a b) ≤ 864 *
      (H f (insert a (insert b S)) - H f (insert a S) - H f (insert b S) + H f S) := by
  have hab : a ∉ insert b S := by simp [ha, ne]
  have hba : b ∉ insert a S := by simp [hb, Ne.symm ne]
  have cols (x : Point A) : av (insert a (insert b S)) f x +
      av (insert a (insert b S)) f (flip b x) = 2 * av (insert a S) f x := by
    rw [Finset.insert_comm a b]
    exact children f hba x
  have le (x : Point A) : interaction f S a b x * interaction f S a b x ≤ 864 *
      (blend b (blend a (value f (insert a (insert b S)))) x + value f S x -
        blend a (value f (insert a S)) x - blend b (value f (insert b S)) x) := by
    have cols' := cols (flip a x)
    rw [← flip_comm ne] at cols'
    rw [← sq]
    exact table (pos hf _ _) (pos hf _ _) (pos hf _ _) (pos hf _ _)
      (children f hab x) (children f hab (flip b x)) (cols x) cols' (children f hb x)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => le x)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, blend_sum, blend_sum, blend_sum, blend_sum] at h
  unfold dot H
  linarith only [h]

#print axioms first_energy
#print axioms exchange_energy

end Soria.Cube
