-- corrects: mo-357196
import Mathlib

/-!
Stably deforming vector bundles, https://mathoverflow.net/questions/357196
Credit: @pankajarm

The parent states only the first question, which the post itself already answers. Here we answer "Edit 2": two extensions
0 → V₁ → V₂ → V₃ → 0 of the same bundles V₃ by V₁ on a scheme X can be deformed into each other, and both can be deformed
to the same (split) extension. The deformations are extensions of bundles on X × 𝔸¹ in which V₁ and V₃ stay constant.
Extensions are given by transition matrices: on an open cover U of X, V₁ and V₃ are trivial of ranks p and q on each
U i, and V₂ has block upper triangular transition matrices on the overlaps. (An extension of bundles is of this form on
every affine cover trivialising V₁ and V₃; this remark is not formalized.) X is any scheme, in particular any smooth
projective variety. Partial answer: the second question, a deformation of V₁ ⊕ K to V₂ ⊕ K that is constant on
X × {0} × 𝔸¹ and X × {1} × 𝔸¹, is not covered. The idea that extensions form an affine space is from
R. van Dobben de Bruyn's comment.
-/

namespace OMA.S_mo_357196_c2

open AlgebraicGeometry CategoryTheory

/-- Pull back a matrix of functions along `f : Y ⟶ X`, from an open `V` of `X` to an open `W ⊆ f⁻¹ V`. -/
def pull {X Y : Scheme.{0}} (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) {m n : Type}
    (M : Matrix m n Γ(X, V)) : Matrix m n Γ(Y, W) := M.map (f.appLE V W h).hom

/-- Restrict a matrix of functions to a smaller open set. -/
def res {X : Scheme.{0}} {V W : X.Opens} (h : W ≤ V) {m n : Type} (M : Matrix m n Γ(X, V)) :
    Matrix m n Γ(X, W) := M.map (X.presheaf.map (homOfLE h).op).hom

/-- `g` is a system of transition matrices of a vector bundle that is trivial on each `U i`. -/
def IsCocycle {X : Scheme.{0}} {ι r : Type} [Fintype r] [DecidableEq r] (U : ι → X.Opens)
    (g : ∀ i j, Matrix r r Γ(X, U i ⊓ U j)) : Prop :=
  (∀ i, g i i = 1) ∧ ∀ i j k,
    res (W := U i ⊓ U j ⊓ U k) inf_le_left (g i j) *
      res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g j k) =
    res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (g i k)

/-- An extension of a bundle of rank `q` (cocycle `quo`) by a bundle of rank `p` (cocycle `sub`), trivial on `U`. -/
structure Extension (X : Scheme.{0}) {ι : Type} (U : ι → X.Opens) (p q : ℕ) where
  sub : ∀ i j, Matrix (Fin p) (Fin p) Γ(X, U i ⊓ U j)
  quo : ∀ i j, Matrix (Fin q) (Fin q) Γ(X, U i ⊓ U j)
  glue : ∀ i j, Matrix (Fin p) (Fin q) Γ(X, U i ⊓ U j)
  cocycle : IsCocycle U fun i j => Matrix.fromBlocks (sub i j) (glue i j) 0 (quo i j)

/-- `X × 𝔸¹`. -/
noncomputable abbrev Cyl (X : Scheme.{0}) : Scheme.{0} := AffineSpace Unit X

/-- The projection `X × 𝔸¹ → X`. -/
noncomputable abbrev proj (X : Scheme.{0}) : Cyl X ⟶ X := Cyl X ↘ X

/-- The section `x ↦ (x, e)` of the projection. -/
noncomputable def slice (X : Scheme.{0}) (e : ℕ) : X ⟶ Cyl X := 
  AffineSpace.homOfVector (𝟙 X) fun _ => (e : Γ(X, ⊤))

/-- `F`, an extension on `X × 𝔸¹`, has constant sub and quotient bundle equal to those of `E`. -/
def ConstantEnds {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {p q : ℕ} (E : Extension X U p q)
    (F : Extension (Cyl X) (fun i => proj X ⁻¹ᵁ U i) p q) : Prop :=
  ∀ i j, F.sub i j = pull (proj X) le_rfl (E.sub i j) ∧ F.quo i j = pull (proj X) le_rfl (E.quo i j)

/-- The restriction of `F` to `X × {e}` is `E`. -/
def RestrictsTo {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {p q : ℕ}
    (F : Extension (Cyl X) (fun i => proj X ⁻¹ᵁ U i) p q) (e : ℕ) (E : Extension X U p q) : Prop :=
  ∀ (i j : ι) (h : U i ⊓ U j ≤ slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j)),
    pull (slice X e) h (F.sub i j) = E.sub i j ∧ pull (slice X e) h (F.glue i j) = E.glue i j ∧
      pull (slice X e) h (F.quo i j) = E.quo i j

theorem main : ∀ (X : Scheme.{0}) (ι : Type) (U : ι → X.Opens), (⨆ i, U i) = ⊤ → ∀ (p q : ℕ)
    (E E' : Extension X U p q), E.sub = E'.sub → E.quo = E'.quo →
    (∀ (e : ℕ) (i j : ι), U i ⊓ U j ≤ slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j)) ∧
    (∃ F, ConstantEnds E F ∧ RestrictsTo F 0 E ∧ RestrictsTo F 1 E') ∧
    ∃ F F' S, ConstantEnds E F ∧ ConstantEnds E F' ∧ (∀ i j, S.glue i j = 0) ∧
      RestrictsTo F 0 E ∧ RestrictsTo F' 0 E' ∧ RestrictsTo F 1 S ∧ RestrictsTo F' 1 S := by sorry

end OMA.S_mo_357196_c2
