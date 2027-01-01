-- corrects: mo-91720
import Mathlib

/-!
MathOverflow 91720. On each finite time slab the supersolution is bounded
below and the reaction coefficient is bounded above. The drift is bounded.
The transverse section is a compact regular sublevel set of a C² defining
function r, shifted to be at least one there. Its unnormalized outward
normal is the gradient a. The bound on the transverse drift-Laplacian of r
is written explicitly (automatic by compactness and bounded drift).
The derivative data below are classical derivatives along coordinate lines.
-/
namespace OMA.S_mo_91720_c2
open Set
abbrev Y (n : ℕ) := Fin n → ℝ
abbrev P (n : ℕ) := ℝ × ℝ × Y n

def Spatial {n : ℕ} (f : Y n → ℝ) (g h : Y n → Y n) : Prop :=
  ∀ (y : Y n) (i : Fin n) (s : ℝ),
    let line := fun z : ℝ => y + z • (Pi.single i (1 : ℝ) : Y n)
    HasDerivAt (fun z => f (line z)) (g (line s) i) s ∧
    HasDerivAt (fun z => g (line z) i) (h (line s) i) s

theorem main : ∀ (n : ℕ) (r : Y n → ℝ) (a b : Y n → Y n) (D : ℝ)
    (q : ℝ × Y n → ℝ) (w : ℝ × Y n → Y n) (k : P n → ℝ)
    (u ut ux uxx : P n → ℝ) (g h : P n → Y n),
    ContDiff ℝ 2 r → Spatial r a b → IsCompact {y | r y ≤ D} →
    (∀ y, r y ≤ D → 1 ≤ r y) →
    (∀ y, r y = D → ∃ d : ℝ, 0 < d ∧
      HasDerivAt (fun s : ℝ => r (y + s • a y)) d 0) →
    Continuous q → Continuous w → Continuous k →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x y, r y ≤ D →
      |q (x,y)| ≤ C ∧ (∀ i, |w (x,y) i| ≤ C) ∧
      (∑ i, (b y i - w (x,y) i * a y i)) ≤ C) →
    ContDiff ℝ 1 u → (∀ t, ContDiff ℝ 2 (fun z => u (t,z))) →
    (∀ t x y, HasDerivAt (fun s => u (s,x,y)) (ut (t,x,y)) t) →
    (∀ t x y, HasDerivAt (fun s => u (t,s,y)) (ux (t,x,y)) x ∧
      HasDerivAt (fun s => ux (t,s,y)) (uxx (t,x,y)) x) →
    (∀ t x, Spatial (fun y => u (t,x,y)) (fun y => g (t,x,y)) (fun y => h (t,x,y))) →
    (∀ T : ℝ, 0 ≤ T → ∃ K M : ℝ, ∀ t ∈ Icc 0 T, ∀ x y, r y ≤ D →
      k (t,x,y) ≤ K ∧ -M ≤ u (t,x,y)) →
    (∀ t x y, 0 < t → r y < D → let p : P n := (t,x,y);
      0 ≤ ut p - uxx p + q (x,y) * ux p -
        (∑ i, (h p i - w (x,y) i * g p i)) - k p * u p) →
    (∀ t x y, 0 < t → r y = D →
      HasDerivAt (fun s : ℝ => u (t,x,y + s • a y)) 0 0) →
    (∀ x y, r y ≤ D → 0 ≤ u (0,x,y)) →
    ∀ t x y, 0 ≤ t → r y ≤ D → 0 ≤ u (t,x,y) := by sorry

end OMA.S_mo_91720_c2
