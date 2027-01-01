import OMAReductions.R_mo_370516_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-370516.R1.H2.R1.H3 (Pure 3D Algebraic Polyhedral Dissection Geometry)
-- into three steps:
--   H1: Concrete Grothendieck group X = P(K) / Prisms(K) as a K-vector space via homothety
--       mod oblique prisms, universal property, edge-cut additivity, and Sydler identities
--       S1, S3 (right-corner), S4 (Kuhn prism), and Orth. Proved in R1.H1.lean.
--   H2: Signed orthoscheme decomposition of every nondegenerate rational tetrahedron preserving
--       both cls and tetDehn from isometry/permutation invariance and edge-cut additivity.
--       Proved in R1.H2.lean.
--   H3 (sole open step): Sydler 2-cocycle dissection S2 and prism/Zylev completeness.
--       H3 is strictly easier than mo-370516.R1.H2.R1.H3: the K-module X = P(K) / Prisms(K),
--       S1/S3/S4/Orth dissections, and full signed orthoscheme decomposition preserving tetDehn
--       are all constructed and proved in H1 and H2, leaving only S2 and prism/Zylev completeness.

namespace OMA.R_mo_370516_R1_H2_R1_H3_R1

open OMA.S_mo_370516
open scoped BigOperators TensorProduct

/-- Step 1: K-vector space X = P(K) / Prisms(K) with universal property, CutEdge, S1, S3, S4, Orth. -/
def H1 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ) (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let ot (x y z : ℝ) : RTet := ![![0,0,0],![x,0,0],![x,y,0],![x,y,z]]
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let pw (L : List RTet) := L.Pairwise fun a b => Disjoint (interior (tetSet a)) (interior (tetSet b))
  let s (u w : R3) : R3 := fun j => u j + w j
  let p (x : K) := 0 < (x : ℝ)
  let u1 (x : K) := p x ∧ (x : ℝ) < 1
  let r (a b : K) := a / (a + b)
  let oT (u v : K) := let a := Real.sqrt ((1-(u:ℝ))/u); let b := Real.sqrt ((1-(v:ℝ))/v); ot a (a*b) b
  let gd (Y : Type) [AddCommGroup Y] (f : RTet → Y) :=
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t → f (fun i => applyIso R b (t i)) = f t) ∧
    (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q → (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) ∧
    (∀ A B C w, let t1 : RTet := ![A,B,C,s C w]; let t2 : RTet := ![A,B,s B w,s C w]; let t3 : RTet := ![A,s A w,s B w,s C w]; ok t1 → ok t2 → ok t3 → f t1 + f t2 + f t3 = 0)
  ∃ (X : Type) (_ : AddCommGroup X) (_ : Module K X) (cls : RTet → X) (T : K → K → X),
    gd X cls ∧ (∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y), gd Y f → ∃ φ : X →+ Y, ∀ t, ok t → φ (cls t) = f t) ∧
    (∀ P Q R S, ok ![P,Q,R,S] → ∀ u : K, u1 u → let M : R3 := fun k => (1-(u:ℝ))*Q k+(u:ℝ)*R k; cls ![P,Q,R,S] = cls ![P,Q,M,S] + cls ![P,M,R,S]) ∧
    (∀ u v, u1 u → u1 v → T u v = cls (oT u v)) ∧ (∀ u v, u1 u → u1 v → T u v = T v u) ∧
    (∀ a b c, p a → p b → p c → a•T (r a b) (r (a+b) c) + b•T (r b a) (r (a+b) c) = b•T (r b c) (r (b+c) a) + c•T (r c b) (r (b+c) a)) ∧
    (∀ a b c, p a → p b → p c → (b*c)•T (r b a) (r c a) + (c*a)•T (r c b) (r a b) + (a*b)•T (r a c) (r b c) = 0) ∧
    (∀ x y z, p x → p y → p z → cls (ot x y z) = (x*z/y)•T (z^2/(y^2+z^2)) (x^2/(y^2+x^2)))

/-- Step 2: Signed orthoscheme decomposition preserving cls and tetDehn from Iso, Perm, CutEdge. -/
def H2 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ) (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let ot (x y z : ℝ) : RTet := ![![0,0,0],![x,0,0],![x,y,0],![x,y,z]]
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let u1 (x : K) := 0 < (x : ℝ) ∧ (x : ℝ) < 1
  ∀ (X : Type) [AddCommGroup X] (cls : RTet → X),
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t → cls (fun i => applyIso R b (t i)) = cls t) →
    (∀ t (σ : Equiv.Perm (Fin 4)), ok t → ok (t ∘ σ) → cls (t ∘ σ) = cls t) →
    (∀ P Q R S, ok ![P,Q,R,S] → ∀ u : K, u1 u → let M : R3 := fun k => (1-(u:ℝ))*Q k+(u:ℝ)*R k; cls ![P,Q,R,S] = cls ![P,Q,M,S] + cls ![P,M,R,S]) →
    ∀ q : QTet, tetDet (evalQTet q) ≠ 0 → ∃ ps : List (ℤ × K × K × K),
      (∀ p ∈ ps, 0 < (p.2.1 : ℝ) ∧ 0 < (p.2.2.1 : ℝ) ∧ 0 < (p.2.2.2 : ℝ)) ∧
      cls (evalQTet q) = (ps.map fun p => p.1 • cls (ot p.2.1 p.2.2.1 p.2.2.2)).sum ∧
      tetDehn (evalQTet q) = (ps.map fun p => p.1 • tetDehn (ot p.2.1 p.2.2.1 p.2.2.2)).sum

/-- Step 3 (sole open step): Sydler 2-cocycle S2 and prism/Zylev completeness. -/
def H3 : Prop :=
  let K : IntermediateField ℚ ℝ := Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ) (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)
  let ot (x y z : ℝ) : RTet := ![![0,0,0],![x,0,0],![x,y,0],![x,y,z]]
  let ok (t : RTet) := (∀ i j, t i j ∈ K) ∧ tetDet t ≠ 0
  let dj (A B : Set R3) := Disjoint (interior A) (interior B)
  let pw (L : List RTet) := L.Pairwise fun a b => dj (tetSet a) (tetSet b)
  let s (u w : R3) : R3 := fun j => u j + w j
  let u1 (x : K) := 0 < (x : ℝ) ∧ (x : ℝ) < 1
  let oT (u v : K) := let a := Real.sqrt ((1-(u:ℝ))/u); let b := Real.sqrt ((1-(v:ℝ))/v); ot a (a*b) b
  let P3 := RTet × Matrix (Fin 3) (Fin 3) ℝ × R3
  let img (p : P3) := applyIso p.2.1 p.2.2 '' tetSet p.1
  let gd (Y : Type) [AddCommGroup Y] (f : RTet → Y) :=
    (∀ R b t, IsOrthogonal R → (∀ i j, R i j ∈ K) → (∀ i, b i ∈ K) → ok t → f (fun i => applyIso R b (t i)) = f t) ∧
    (∀ P Q, (∀ t ∈ P, ok t) → (∀ t ∈ Q, ok t) → pw P → pw Q → (⋃ t ∈ P, tetSet t) = (⋃ t ∈ Q, tetSet t) → (P.map f).sum = (Q.map f).sum) ∧
    (∀ A B C w, let t1 : RTet := ![A,B,C,s C w]; let t2 : RTet := ![A,B,s B w,s C w]; let t3 : RTet := ![A,s A w,s B w,s C w]; ok t1 → ok t2 → ok t3 → f t1 + f t2 + f t3 = 0)
  (∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y), gd Y f → ∀ u v w, u1 u → u1 v → u1 w → f (oT u v) + f (oT (u*v) w) = f (oT u (v*w)) + f (oT v w)) ∧
  (∀ P Q : List QTet, ValidPoly P → ValidPoly Q → polyVol P = polyVol Q →
    (∀ (Y : Type) [AddCommGroup Y] (f : RTet → Y), gd Y f → (P.map fun q => f (evalQTet q)).sum = (Q.map fun q => f (evalQTet q)).sum) →
    ∃ ps : List P3, (∀ p ∈ ps, (∀ i j, p.1 i j ∈ K) ∧ (∀ i j, p.2.1 i j ∈ K) ∧ (∀ i, p.2.2 i ∈ K)) ∧
      (∀ p ∈ ps, tetDet p.1 ≠ 0 ∧ IsOrthogonal p.2.1) ∧
      ps.Pairwise (fun a b => dj (tetSet a.1) (tetSet b.1)) ∧ ps.Pairwise (fun a b => dj (img a) (img b)) ∧
      (⋃ p ∈ ps, tetSet p.1) = polyUnion P ∧ (⋃ p ∈ ps, img p) = polyUnion Q)

theorem main : H1 → H2 → H3 → OMA.R_mo_370516_R1_H2_R1.H3 := by
  intro h1 h2 h3
  rcases h1 with ⟨X, instAG, instMod, cls, T, hgood, huniv, hcut, hTdef, hS1, hS3, hS4, hOrth⟩
  have hperm : ∀ t (σ : Equiv.Perm (Fin 4)),
      ((∀ i j, t i j ∈ Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
        (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)) ∧ tetDet t ≠ 0) →
      ((∀ i j, (t ∘ σ) i j ∈ Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
        (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h)) ∧ tetDet (t ∘ σ) ≠ 0) →
      cls (t ∘ σ) = cls t := by
    intro t σ ht htσ
    have hdis := hgood.2.1 [t ∘ σ] [t]
      (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact htσ)
      (by intro u hu; simp only [List.mem_singleton] at hu; subst hu; exact ht)
      (by simp) (by simp) (by
        simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
        unfold tetSet; congr 1; ext x; simp only [Set.mem_range, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩)
    simpa using hdis
  refine ⟨X, instAG, instMod, cls, T, hS1, ?_, hS3, hS4, hOrth, ?_, ?_⟩
  · intro u v w hu hv hw
    have huv : 0 < ((u * v : _) : ℝ) ∧ ((u * v : _) : ℝ) < 1 :=
      ⟨mul_pos hu.1 hv.1, by change (u : ℝ) * (v : ℝ) < 1; nlinarith [hu.1, hu.2, hv.1, hv.2]⟩
    have hvw : 0 < ((v * w : _) : ℝ) ∧ ((v * w : _) : ℝ) < 1 :=
      ⟨mul_pos hv.1 hw.1, by change (v : ℝ) * (w : ℝ) < 1; nlinarith [hv.1, hv.2, hw.1, hw.2]⟩
    rw [hTdef u v hu hv, hTdef (u * v) w huv hw, hTdef u (v * w) hu hvw, hTdef v w hv hw]
    exact h3.1 X cls hgood u v w hu hv hw
  · exact h2 X cls hgood.1 hperm hcut
  · intro P Q hP hQ hvol hcls_eq
    apply h3.2 P Q hP hQ hvol
    intro Y _ f hf
    obtain ⟨φ, hφ⟩ := huniv Y f hf
    have hmap : ∀ L : List QTet, (∀ q ∈ L, tetDet (evalQTet q) ≠ 0) →
        (L.map fun q => f (evalQTet q)).sum = φ ((L.map fun q => cls (evalQTet q)).sum) := by
      intro L hL
      induction L with
      | nil => simp
      | cons q qs ih =>
        simp only [List.map_cons, List.sum_cons, map_add]
        have hq : tetDet (evalQTet q) ≠ 0 := hL q (by simp)
        have hq_alg : ∀ i j, evalQTet q i j ∈
            Subalgebra.IsAlgebraic.toIntermediateField (S := integralClosure ℚ ℝ)
              (fun _ h => (isAlgebraic_iff_isIntegral (K := ℚ)).mpr h) := by
          intro i j; unfold evalQTet evalQ
          exact IntermediateField.div_mem _ (IntermediateField.intCast_mem _ (q i j).1)
            (IntermediateField.add_mem _ (IntermediateField.natCast_mem _ (q i j).2)
              (IntermediateField.one_mem _))
        rw [hφ (evalQTet q) ⟨hq_alg, hq⟩, ih (fun q' hq' => hL q' (by simp [hq']))]
    rw [hmap P hP.1, hmap Q hQ.1, hcls_eq]

end OMA.R_mo_370516_R1_H2_R1_H3_R1
