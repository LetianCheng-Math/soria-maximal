import SoriaEnergy
import SoriaLocal

/-!
# Energy inequalities for actual paths of bit refinements

Natural numbers label bits along the initial word. The function κ assigns
a cube coordinate to each label. Only the labels that occur must be distinct.
-/

noncomputable section
namespace Soria.PathBounds

open Soria.Cube Soria.Maximal Soria.Sweep

variable {A : Type} [Fintype A] [DecidableEq A]
  {start w : List ℕ} {h : List Event} {κ : ℕ → A} {f : Point A → ℝ}

omit [Fintype A] in
lemma fresh (p : Path start w h) (nd : (start.map κ).Nodup) :
    (w.map κ).Nodup ∧ ∀ e ∈ h, κ e.a ∉ e.s.image κ ∧ κ e.b ∉ e.s.image κ ∧
      κ e.a ≠ κ e.b := by
  induction p with
  | nil => exact ⟨nd, by simp⟩
  | @swap l r a b h lt prev ih =>
    have hnd := ih.1
    rw [List.map_append, List.map_cons, List.map_cons] at hnd
    constructor
    · rw [List.map_append, List.map_cons, List.map_cons]
      exact ((List.Perm.swap (κ b) (κ a) (r.map κ)).append_left (l.map κ)).nodup_iff.mp hnd
    · intro e he
      rcases List.mem_cons.mp he with rfl | old
      · have sep := (List.nodup_append.mp hnd).2.2
        have diff := (List.nodup_append.mp hnd).2.1
        have ha : κ a ∉ l.map κ := fun hx => sep _ hx _ (by simp) rfl
        have hb : κ b ∉ l.map κ := fun hx => sep _ hx _ (by simp) rfl
        have ne : κ a ≠ κ b := fun heq =>
          (List.nodup_cons.mp diff).1 (by simp [heq])
        simp only [List.mem_map] at ha hb
        simpa [Finset.mem_image] using And.intro ha (And.intro hb ne)
      · exact ih.2 _ old

def total (f : Point A → ℝ) (κ : ℕ → A) (s : Finset ℕ) := H f (s.image κ)
def one (f : Point A → ℝ) (κ : ℕ → A) (s : Finset ℕ) (a : ℕ) :=
  let d := first f (s.image κ) (κ a)
  dot d d
def two (f : Point A → ℝ) (κ : ℕ → A) (e : Event) :=
  let z := Soria.Cube.interaction f (e.s.image κ) (κ e.a) (κ e.b)
  dot z z

lemma positive_square (u : Point A → ℝ) : 0 ≤ dot u u :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma one_step (hf : 0 ≤ f) (κ : ℕ → A) (t : Finset ℕ) (a : ℕ) :
    one f κ t a ≤ 6 * inc (total f κ) t a := by
  unfold one inc total
  rw [Finset.image_insert]
  by_cases ha : κ a ∈ t.image κ
  · have hz : first f (t.image κ) (κ a) = 0 := by
      funext x
      simp [first, Finset.insert_eq_of_mem ha]
    simp [hz, dot, Finset.insert_eq_of_mem ha]
  · exact first_energy hf ha

/-- Formula (7) with counting measure. -/
theorem initial (w : List ℕ) (κ : ℕ → A) (hf : 0 ≤ f) :
    along (one f κ) ∅ w ≤ 6 * (H f (w.toFinset.image κ) - H f ∅) := by
  simpa [total] using initial_energy (w := w) (one_step hf κ)

/-- Formula (6) with counting measure. Assign weight d-i to each bit
of string i and take D = d-1. The initial entropy is retained. -/
theorem exchanges (p : Path start w h) (nd : (start.map κ).Nodup) (hf : 0 ≤ f)
    {W : ℕ → ℝ} {D : ℝ} (weights : ∀ a, 0 ≤ W a ∧ W a ≤ D)
    (sep : ∀ e ∈ h, 1 ≤ W e.a - W e.b) :
    (h.map (two f κ)).sum ≤ 864 * D * (H f (w.toFinset.image κ) - H f ∅) := by
  have m (t : Finset ℕ) (a : ℕ) : 0 ≤ inc (total f κ) t a := by
    have h0 : 0 ≤ one f κ t a := positive_square _
    linarith only [h0, one_step hf κ t a]
  have priced (e : Event) (he : e ∈ h) :
      two f κ e ≤ 864 * mixed (total f κ) e := by
    obtain ⟨ha, hb, ne⟩ := (fresh p nd).2 e he
    unfold mixed total
    simp only [Finset.image_insert, Finset.insert_comm (κ e.b) (κ e.a)]
    exact exchange_energy hf ha hb ne
  have gap (e : Event) (he : e ∈ h) : 0 ≤ mixed (total f κ) e := by
    have h0 : 0 ≤ two f κ e := positive_square _
    linarith only [h0, priced e he]
  simpa [total] using path_energy p (two f κ) priced gap sep m weights

#print axioms initial
#print axioms exchanges

end Soria.PathBounds
