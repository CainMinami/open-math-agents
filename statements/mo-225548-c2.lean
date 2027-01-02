-- corrects: mo-225548
import Mathlib

/-!
https://mathoverflow.net/questions/225548

An irreducible affine plane curve is given by its height-one prime
vanishing ideal, presented by an irreducible generator (the plane
coordinate ring is factorial). We use the affine chart for inversion,
so the origin exchanges with infinity and only nonzero parameters
are inverted. The second question uses the literal x parameter,
not signed Euclidean distance. None denotes the vertical direction.
-/
namespace OMA.S_mo_225548_c2
open MvPolynomial
open scoped ComplexConjugate

abbrev Poly := MvPolynomial Bool ℝ

noncomputable def val (p : Poly) (x y : ℂ) : ℂ :=
  aeval (fun i : Bool => if i then y else x) p

def Defines (R : Set (ℝ × ℝ)) (p : Poly) : Prop :=
  ∀ x y : ℝ, (x,y) ∈ R ↔ val p x y = 0

def Vanishes (R : Set (ℝ × ℝ)) (p : Poly) : Prop :=
  ∀ x y : ℝ, (x,y) ∈ R → val p x y = 0

def Curve (R : Set (ℝ × ℝ)) : Prop :=
  (∃ p : Poly, Irreducible p ∧ Defines R p ∧
    ∀ q : Poly, Vanishes R q ↔ p ∣ q) ∧
  (∀ a ∈ R, ∀ ε : ℝ, 0 < ε → ∃ b ∈ R, b ≠ a ∧ dist a b < ε) ∧
  ∀ x y : ℝ, (x,y) ∈ R → x^2 + y^2 ≠ 0 →
    (x / (x^2 + y^2), y / (x^2 + y^2)) ∈ R

noncomputable def sectionAt (p : Poly) (k : Option ℝ) (z : ℂ) : ℂ :=
  match k with
  | none => val p 0 z
  | some t => val p z (t * z)

def ComplexLocus (R : Set (ℝ × ℝ)) (x y : ℂ) : Prop :=
  ∀ p : Poly, Vanishes R p → val p x y = 0

theorem main : ∀ R : Set (ℝ × ℝ), Curve R →
    ((∃ f : Poly, Defines R f ∧ ∀ k z, sectionAt f k z = 0 → z.im = 0) ↔
      ∀ x y : ℂ, ComplexLocus R x y → x.re * y.im = x.im * y.re →
        x.im = 0 ∧ y.im = 0) ∧
    ((∃ f : Poly, Defines R f ∧ ∀ k z, z ≠ 0 → sectionAt f k z = 0 →
      sectionAt f k (conj z)⁻¹ = 0) ↔
      ∀ x y t : ℝ, (x,y) ∈ R → (t*x,t*y) ∈ R) := by sorry

end OMA.S_mo_225548_c2
