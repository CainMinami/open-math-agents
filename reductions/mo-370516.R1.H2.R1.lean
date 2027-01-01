import OMAReductions.R_mo_370516_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Reduction of mo-370516.R1.H2 (Algebraic Sydler Theorem) into three steps:
--   H1: Real-algebraic isolating-interval encoding (algebraic scissors congruence implies
--       existence of a ValidScissorsCert). Proved in mo-370516.R1.H2.R1.H1.lean.
--   H2: Jessen-Karpf-Thorup functional equations + Jessen's algebraic Sydler kernel theorem
--       + explicit Dehn invariant of orthoschemes (constructing the Z-linear left inverse
--       Psi : DehnSpace ->+ X from Sydler's 4 orthoscheme identities).
--       Proved in mo-370516.R1.H2.R1.H2.lean.
--   H3: Pure 3D algebraic polyhedral dissection geometry (Grothendieck group mod prisms X,
--       Kuhn box + Sydler I/II 3D orthoscheme dissections, signed orthoscheme decomposition
--       of rational tetrahedra, and prism/Zylev completeness).
--       H3 is clearly easier than mo-370516.R1.H2: it removes all AlgEnc root isolation,
--       all Jessen-Karpf-Thorup functional equations, all square-zero ring extensions,
--       all S1-homomorphism / injective-module / Hamel-basis tensor algebra, and all
--       orthoscheme Dehn computations, leaving pure 3D Euclidean dissection geometry.

namespace OMA.R_mo_370516_R1_H2_R1

open OMA.S_mo_370516 OMA.R_mo_370516_R1
open scoped BigOperators TensorProduct

/-- Step 1: Every real-algebraic scissors congruence admits an isolating-interval certificate. -/
def H1 : Prop :=
  let K : IntermediateField ℚ ℝ :=
    Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
      (fun _ hx => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr hx)
  ∀ P Q : List QTet,
    (∃ pieces : List (RTet × Matrix (Fin 3) (Fin 3) ℝ × R3),
      (∀ p ∈ pieces, (∀ i j, p.1 i j ∈ K) ∧ (∀ i j, p.2.1 i j ∈ K) ∧ (∀ i, p.2.2 i ∈ K)) ∧
      (∀ p ∈ pieces, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
      pieces.Pairwise (fun p₁ p₂ => Disjoint (interior (tetSet p₁.1)) (interior (tetSet p₂.1))) ∧
      pieces.Pairwise (fun p₁ p₂ => Disjoint (interior (applyIso p₁.2.1 p₁.2.2 '' tetSet p₁.1))
        (interior (applyIso p₂.2.1 p₂.2.2 '' tetSet p₂.1))) ∧
      (⋃ p ∈ pieces, tetSet p.1) = polyUnion P ∧
      (⋃ p ∈ pieces, applyIso p.2.1 p.2.2 '' tetSet p.1) = polyUnion Q) →
    ∃ cert : List (AlgTet × AlgIso), ValidScissorsCert P Q cert

/-- Step 2: Algebraic Sydler kernel theorem (Jessen-Karpf-Thorup + Jessen's Dehn left-inverse). -/
def H2 : Prop :=
  let K : IntermediateField ℚ ℝ :=
    Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
      (fun _ hx => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr hx)
  let ot : ℝ → ℝ → ℝ → RTet := fun x y z => ![![0, 0, 0], ![x, 0, 0], ![x, y, 0], ![x, y, z]]
  let pos (x : K) : Prop := 0 < (x : ℝ)
  let u01 (x : K) : Prop := 0 < (x : ℝ) ∧ (x : ℝ) < 1
  ∀ (X : Type) [AddCommGroup X] [Module K X] (T : K → K → X),
    (∀ u v, u01 u → u01 v → T u v = T v u) →
    (∀ u v w, u01 u → u01 v → u01 w → T u v + T (u * v) w = T u (v * w) + T v w) →
    (∀ a b c, pos a → pos b → pos c →
      a • T (a / (a + b)) ((a + b) / (a + b + c)) + b • T (b / (b + a)) ((a + b) / (a + b + c)) =
      b • T (b / (b + c)) ((b + c) / (b + c + a)) + c • T (c / (c + b)) ((b + c) / (b + c + a))) →
    (∀ a b c, pos a → pos b → pos c →
      (b * c) • T (b / (b + a)) (c / (c + a)) + (c * a) • T (c / (c + b)) (a / (a + b)) +
      (a * b) • T (a / (a + c)) (b / (b + c)) = 0) →
    ∃ Ψ : DehnSpace →+ X,
      ∀ x y z, pos x → pos y → pos z →
        Ψ (tetDehn (ot x y z)) = (x * z / y) • T (z ^ 2 / (y ^ 2 + z ^ 2)) (x ^ 2 / (y ^ 2 + x ^ 2))

/-- Step 3: Pure 3D algebraic polyhedral dissection geometry (Grothendieck group mod prisms,
Sydler orthoscheme dissections, signed orthoscheme decomposition, and Zylev/prism completeness). -/
def H3 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ) (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let ot (x y z : ℝ) : RTet := ![![0, 0, 0], ![x, 0, 0], ![x, y, 0], ![x, y, z]]
  let pos (x : K) := 0 < (x : ℝ)
  let u01 (x : K) := 0 < (x : ℝ) ∧ (x : ℝ) < 1
  let fr (a b : K) := a / (a + b)
  let P3 := RTet × Matrix (Fin 3) (Fin 3) ℝ × R3
  let img (p : P3) := applyIso p.2.1 p.2.2 '' tetSet p.1
  let dj (A B : Set R3) := Disjoint (interior A) (interior B)
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module K X) (cls : RTet → X) (T : K → K → X),
  (∀ u v, u01 u → u01 v → T u v = T v u) ∧
  (∀ u v w, u01 u → u01 v → u01 w → T u v + T (u * v) w = T u (v * w) + T v w) ∧
  (∀ a b c, pos a → pos b → pos c → a • T (fr a b) (fr (a + b) c) + b • T (fr b a) (fr (a + b) c) = b • T (fr b c) (fr (b + c) a) + c • T (fr c b) (fr (b + c) a)) ∧
  (∀ a b c, pos a → pos b → pos c → (b * c) • T (fr b a) (fr c a) + (c * a) • T (fr c b) (fr a b) + (a * b) • T (fr a c) (fr b c) = 0) ∧
  (∀ x y z, pos x → pos y → pos z → cls (ot x y z) = (x * z / y) • T (z ^ 2 / (y ^ 2 + z ^ 2)) (x ^ 2 / (y ^ 2 + x ^ 2))) ∧
  (∀ q : QTet, tetDet (evalQTet q) ≠ 0 → ∃ ps : List (ℤ × K × K × K), (∀ p ∈ ps, pos p.2.1 ∧ pos p.2.2.1 ∧ pos p.2.2.2) ∧
    cls (evalQTet q) = (ps.map fun p => p.1 • cls (ot p.2.1 p.2.2.1 p.2.2.2)).sum ∧
    tetDehn (evalQTet q) = (ps.map fun p => p.1 • tetDehn (ot p.2.1 p.2.2.1 p.2.2.2)).sum) ∧
  (∀ P Q : List QTet, ValidPoly P → ValidPoly Q → polyVol P = polyVol Q → (P.map fun q => cls (evalQTet q)).sum = (Q.map fun q => cls (evalQTet q)).sum →
    ∃ ps : List P3, (∀ p ∈ ps, (∀ i j, p.1 i j ∈ K) ∧ (∀ i j, p.2.1 i j ∈ K) ∧ (∀ i, p.2.2 i ∈ K)) ∧
      (∀ p ∈ ps, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
      ps.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧ ps.Pairwise (fun a b => dj (img a) (img b)) ∧
      (⋃ p ∈ ps, tetSet p.1) = polyUnion P ∧ (⋃ p ∈ ps, img p) = polyUnion Q)

theorem main : H1 → H2 → H3 → OMA.R_mo_370516_R1.H2 := by
  intro h1 h2 h3 P Q hP hQ hvol hdehn
  rcases h3 with ⟨X, _, _, cls, T, h1s, h2s, h3s, h4s, hOrth, hDecomp, hComplete⟩
  obtain ⟨Ψ, hΨ⟩ := h2 X T h1s h2s h3s h4s
  have hΨ_tet : ∀ q : QTet, tetDet (evalQTet q) ≠ 0 → Ψ (tetDehn (evalQTet q)) = cls (evalQTet q) := by
    intro q hq
    obtain ⟨ps, hpos, hcls, hd⟩ := hDecomp q hq
    rw [hd, hcls, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left ?_
    intro p hp
    dsimp only [Function.comp_apply]
    obtain ⟨hx, hy, hz⟩ := hpos p hp
    rw [map_zsmul, hΨ p.2.1 p.2.2.1 p.2.2.2 hx hy hz, hOrth p.2.1 p.2.2.1 p.2.2.2 hx hy hz]
  have hsum : ∀ L : List QTet, (∀ q ∈ L, tetDet (evalQTet q) ≠ 0) →
      (L.map fun q => cls (evalQTet q)).sum = Ψ (polyDehn L) := by
    intro L hL
    unfold polyDehn
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left ?_
    intro q hq
    exact (hΨ_tet q (hL q hq)).symm
  have hcls_eq : (P.map fun q => cls (evalQTet q)).sum = (Q.map fun q => cls (evalQTet q)).sum := by
    rw [hsum P hP.1, hsum Q hQ.1, hdehn]
  exact h1 P Q (hComplete P Q hP hQ hvol hcls_eq)

end OMA.R_mo_370516_R1_H2_R1
