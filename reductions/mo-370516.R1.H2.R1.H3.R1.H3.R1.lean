import OMAReductions.R_mo_370516_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-370516.R1.H2.R1.H3.R1.H3 into its two independent conjuncts:
--   H1 (sole open step): Sydler 2-cocycle identity S2 on canonical orthoschemes oT(u, v).
--       H1 is strictly easier than mo-370516.R1.H2.R1.H3.R1.H3: it removes all 3D half-space
--       tetrahedral refinement, oblique-prism-to-box dissection, Grothendieck-group unpacking,
--       and Zylev homothety cancellation, leaving only the single 4-term orthoscheme identity
--       f (oT u v) + f (oT (u*v) w) = f (oT u (v*w)) + f (oT v w) mod prisms.
--   H2 (proved in R1.H2.lean): Prism and Zylev completeness over the algebraic reals K.

namespace OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1

open OMA.S_mo_370516
open scoped BigOperators TensorProduct

/-- Step 1 (sole open step): Sydler 2-cocycle identity S2 mod prisms. -/
def H1 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ) (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let ot (x y z : ℝ) : RTet := ![![0,0,0],![x,0,0],![x,y,0],![x,y,z]]
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let dj (A B : Set R3) := Disjoint (interior A) (interior B)
  let pw (L : List RTet) := L.Pairwise fun a b => dj (tetSet a) (tetSet b)
  let s (u w : R3) : R3 := fun j => u j + w j
  let u1 (x : K) := 0 < (x : ℝ) ∧ (x : ℝ) < 1
  let oT (u v : K) := let a := Real.sqrt ((1-(u:ℝ))/u); let b := Real.sqrt ((1-(v:ℝ))/v); ot a (a*b) b
  let gd (Y : Type) [AddCommGroup Y] (f : RTet → Y) :=
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t → f (fun i => applyIso R b (t i)) = f t) ∧
    (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q → (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) ∧
    (∀ A B C w, let t1 : RTet := ![A,B,C,s C w]; let t2 : RTet := ![A,B,s B w,s C w]; let t3 : RTet := ![A,s A w,s B w,s C w]; ok t1 → ok t2 → ok t3 → f t1 + f t2 + f t3 = 0)
  ∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y), gd Y f → ∀ u v w, u1 u → u1 v → u1 w →
    f (oT u v) + f (oT (u*v) w) = f (oT u (v*w)) + f (oT v w)

/-- Step 2 (proved in R1.H2.lean): Prism and Zylev completeness over K. -/
def H2 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ) (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let dj (A B : Set R3) := Disjoint (interior A) (interior B)
  let pw (L : List RTet) := L.Pairwise fun a b => dj (tetSet a) (tetSet b)
  let s (u w : R3) : R3 := fun j => u j + w j
  let P3 := RTet × Matrix (Fin 3) (Fin 3) ℝ × R3
  let img (p : P3) := applyIso p.2.1 p.2.2 '' tetSet p.1
  let gd (Y : Type) [AddCommGroup Y] (f : RTet → Y) :=
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t → f (fun i => applyIso R b (t i)) = f t) ∧
    (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q → (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) ∧
    (∀ A B C w, let t1 : RTet := ![A,B,C,s C w]; let t2 : RTet := ![A,B,s B w,s C w]; let t3 : RTet := ![A,s A w,s B w,s C w]; ok t1 → ok t2 → ok t3 → f t1 + f t2 + f t3 = 0)
  ∀ P Q : List QTet, ValidPoly P → ValidPoly Q → polyVol P = polyVol Q →
    (∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y), gd Y f → (P.map fun q => f (evalQTet q)).sum = (Q.map fun q => f (evalQTet q)).sum) →
    ∃ ps : List P3, (∀ p ∈ ps, (∀ i j, p.1 i j ∈ K) ∧ (∀ i j, p.2.1 i j ∈ K) ∧ (∀ i, p.2.2 i ∈ K)) ∧
      (∀ p ∈ ps, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
      ps.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧ ps.Pairwise (fun a b => dj (img a) (img b)) ∧
      (⋃ p ∈ ps, tetSet p.1) = polyUnion P ∧ (⋃ p ∈ ps, img p) = polyUnion Q

theorem main : H1 → H2 → OMA.R_mo_370516_R1_H2_R1_H3_R1.H3 := fun h1 h2 => ⟨h1, h2⟩

end OMA.R_mo_370516_R1_H2_R1_H3_R1_H3_R1
