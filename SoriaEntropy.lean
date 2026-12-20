import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Soria
open Real

/-!
# The entropy cost of a swap

The four entries are conditional means of a nonnegative function on four
equal children. We prove nonnegativity at every size and a quantitative
bound for the mixed difference when the parent mean is at most one.
-/

def loss (x y : ℝ) := x * (log x - log y) - x + y

lemma root_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (√x - √y)^2 ≤ loss x y := by
  have sx := sqrt_pos_of_pos hx
  have sy := sqrt_pos_of_pos hy
  have z := log_le_sub_one_of_pos (div_pos sy sx)
  rw [log_div sy.ne' sx.ne', log_sqrt hx.le, log_sqrt hy.le] at z
  have h : x * (√y / √x) = √x * √y := by
    rw [← mul_div_assoc, div_eq_iff sx.ne']
    nlinarith [congrArg (fun t : ℝ => t * √y) (sq_sqrt hx.le)]
  have q := mul_le_mul_of_nonneg_left z hx.le
  rw [mul_sub x (√y / √x), h] at q
  unfold loss
  nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]

lemma cost_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ loss x y :=
  le_trans (sq_nonneg _) (root_cost hx hy)

lemma bounded_cost {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ux : x ≤ 36) (uy : y ≤ 36) : (x-y)^2 ≤ 144 * loss x y := by
  have bx : √x ≤ 6 := by nlinarith [sq_sqrt hx.le, sqrt_nonneg x]
  have by' : √y ≤ 6 := by nlinarith [sq_sqrt hy.le, sqrt_nonneg y]
  have bs : (√x + √y)^2 ≤ 144 := by
    nlinarith [sqrt_nonneg x, sqrt_nonneg y, show √x + √y ≤ 12 by linarith]
  calc
    (x-y)^2 = (√x + √y)^2 * (√x - √y)^2 := by
      rw [← mul_pow, show (√x + √y) * (√x - √y) = x-y by
        nlinarith [sq_sqrt hx.le, sq_sqrt hy.le]]
    _ ≤ 144 * loss x y :=
      mul_le_mul bs (root_cost hx hy) (sq_nonneg _) (by norm_num)

def avg (a b : ℝ) : ℝ := (a+b)/2
def mean (a b c d : ℝ) : ℝ := (a+b+c+d)/4
def ent (x : ℝ) := x * log x
def gap (a b c d : ℝ) :=
  mean (ent a) (ent b) (ent c) (ent d) + ent (mean a b c d) -
    avg (ent (avg a b)) (ent (avg c d)) - avg (ent (avg a c)) (ent (avg b d))

def det (a b c d : ℝ) := (a*d-b*c)/4
def part (a b c d : ℝ) :=
  loss (mean a b c d * a) (avg a b * avg a c)

lemma part_nonneg {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ part a b c d := by
  unfold part mean avg
  exact cost_nonneg (by positivity) (by positivity)

lemma part_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : mean a b c d ≤ 3) : (det a b c d)^2 ≤ 144 * part a b c d := by
  have h : det a b c d = mean a b c d * a - avg a b * avg a c := by
    unfold det mean avg
    ring
  rw [h]
  unfold part
  unfold mean at hm
  unfold mean avg
  apply bounded_cost (by positivity) (by positivity)
  · exact mul_le_mul hm (by linarith : a ≤ 12) ha.le (by norm_num) |>.trans (by norm_num)
  · have e : 0 ≤ (a+c)/2 := by positivity
    exact mul_le_mul (by linarith : (a+b)/2 ≤ 6) (by linarith : (a+c)/2 ≤ 6)
      e (by norm_num) |>.trans (by norm_num)

lemma part_eq {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    part a b c d =
      mean a b c d * a * (log (mean a b c d) + log a - (log (avg a b) + log (avg a c))) -
      mean a b c d * a + avg a b * avg a c := by
  unfold part loss mean avg
  rw [log_mul (by positivity) ha.ne', log_mul (by positivity) (by positivity)]

set_option maxHeartbeats 800000 in
/-- Four times the mean times the Jensen difference is the sum of four losses. -/
lemma gap_eq {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    4 * mean a b c d * gap a b c d =
      part a b c d + part b a d c + part c d a b + part d c b a := by
  rw [part_eq ha hb hc hd, part_eq hb ha hd hc, part_eq hc hd ha hb, part_eq hd hc hb ha]
  unfold gap ent mean avg
  ring_nf

lemma gap_nonneg {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    0 ≤ gap a b c d := by
  have h : 0 ≤ 4 * mean a b c d * gap a b c d := by
    rw [gap_eq ha hb hc hd]
    exact add_nonneg (add_nonneg (add_nonneg (part_nonneg ha hb hc hd)
      (part_nonneg hb ha hd hc)) (part_nonneg hc hd ha hb)) (part_nonneg hd hc hb ha)
  have hpos : 0 < 4 * mean a b c d := by unfold mean; positivity
  exact nonneg_of_mul_nonneg_right h hpos

lemma det_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : mean a b c d ≤ 3) : (det a b c d)^2 ≤ 432 * gap a b c d := by
  have h1 := part_bound ha hb hc hd hm
  have h2 := part_bound hb ha hd hc (by unfold mean at *; linarith)
  have h3 := part_bound hc hd ha hb (by unfold mean at *; linarith)
  have h4 := part_bound hd hc hb ha (by unfold mean at *; linarith)
  rw [show det b a d c = -det a b c d by unfold det; ring_nf, neg_sq] at h2
  rw [show det c d a b = -det a b c d by unfold det; ring_nf, neg_sq] at h3
  rw [show det d c b a = det a b c d by unfold det; ring_nf] at h4
  have h5 := mul_le_mul_of_nonneg_right hm (gap_nonneg ha hb hc hd)
  linarith only [h1, h2, h3, h4, h5, gap_eq ha hb hc hd]

def shiftGap (a b c d s : ℝ) := gap (a+s) (b+s) (c+s) (d+s)
def swapCost (a b c d : ℝ) := shiftGap a b c d 1 + shiftGap a b c d 2
def interaction (a b c d : ℝ) := (a-b-c+d)/4

theorem swap_nonneg {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ swapCost a b c d := by
  unfold swapCost shiftGap
  apply add_nonneg <;> apply gap_nonneg <;> positivity

theorem swap_bound {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hm : mean a b c d ≤ 1) :
    (interaction a b c d)^2 ≤ 864 * swapCost a b c d := by
  have small (s : ℝ) (hs : 0 < s) (hs' : s ≤ 2) :
      (det (a+s) (b+s) (c+s) (d+s))^2 ≤ 432 * shiftGap a b c d s := by
    apply det_bound (by positivity) (by positivity) (by positivity) (by positivity)
    unfold mean at *
    linarith
  have h1 := small 1 (by norm_num) (by norm_num)
  have h2 := small 2 (by norm_num) (by norm_num)
  have e : interaction a b c d = det (a+2) (b+2) (c+2) (d+2) -
      det (a+1) (b+1) (c+1) (d+1) := by
    unfold interaction det
    ring_nf
  rw [e, swapCost]
  nlinarith only [h1, h2,
    sq_nonneg (det (a+2) (b+2) (c+2) (d+2) + det (a+1) (b+1) (c+1) (d+1))]

#print axioms swap_nonneg
#print axioms swap_bound

end Soria
