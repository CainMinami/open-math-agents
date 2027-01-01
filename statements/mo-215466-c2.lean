-- corrects: mo-215466
import Mathlib

/-!
https://mathoverflow.net/questions/215466

Translate the supplied inscribed ball (in particular a Chebyshev ball) to the
origin. Start with its inscribed cube of half-width s. Scan the axes once,
adding the smallest residual slack divided by the absolute coefficient among
rows involving that axis. This takes O(m n²) real arithmetic operations even
when recomputing every slack. Boundedness ensures every column is active.
The result is inclusion-maximal among concentric axis-aligned boxes.
It strictly beats the cube whenever any such enlargement is possible,
without claiming global volume optimality.
-/
namespace OMA.S_mo_215466_c2

noncomputable section
variable {n m : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)

def inside (x : Fin n → ℝ) : Prop :=
  ∀ j, ∑ i, A j i * x i ≤ b j

def fits (w : Fin n → ℝ) : Prop :=
  ∀ x, (∀ i, |x i| ≤ w i) → inside A b x

def support (w : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i, |A j i| * w i

def rows (i : Fin n) := Finset.univ.filter fun j => 0 < |A j i|

def grow (h : ∀ i, (rows A i).Nonempty) (w : Fin n → ℝ) (i : Fin n) :=
  let δ := (rows A i).inf' (h i) fun j => (b j - support A w j) / |A j i|
  fun k => w k + if k = i then δ else 0

def volume (w : Fin n → ℝ) : ℝ := ∏ i, 2 * w i

theorem main : ∀ (n m : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (s : ℝ), 0 < n → 0 < s →
    (∃ R : ℝ, ∀ x, inside A b x → ∀ i, |x i| ≤ R) →
    (∀ x : Fin n → ℝ, (∑ i, x i ^ 2) ≤ (n : ℝ) * s ^ 2 → inside A b x) →
    ∃ h : ∀ i, (rows A i).Nonempty,
      let c : Fin n → ℝ := fun _ => s
      let w := (List.finRange n).foldl (grow A b h) c
      fits A b w ∧ c ≤ w ∧ volume c ≤ volume w ∧
      (∀ v, w ≤ v → fits A b v → v = w) ∧
      ((∃ v, c < v ∧ fits A b v) → volume c < volume w) := by sorry

end
end OMA.S_mo_215466_c2
