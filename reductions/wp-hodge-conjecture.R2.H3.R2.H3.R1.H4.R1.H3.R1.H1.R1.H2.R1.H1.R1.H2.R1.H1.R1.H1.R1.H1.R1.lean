import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @drdedge

namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# From a marked projective resolution to an analytic spread

H1 identifies the regular local rings on the normalized marked fibre.
Only the reduced vanishing ideal is used. The input equations need not
generate it, even locally.

H2 asks for the projective resolution preserving these regular points.
Its output permits a disconnected resolution and a map with local
holomorphic lifts. No global linear projection is assumed.

H3 converts scheme smoothness on affine patches to projector charts,
selects the component meeting the section, and takes the graph of the map.
This supplies both a global analytic projection and coordinate rows.

H4 identifies the normalized affine patches in the Segre incidence and
extracts the two parameters and the last factor from the graph.
-/
open AlgebraicGeometry OMA.S_wp_hodge_conjecture Set MvPolynomial Filter Topology
open scoped ContDiff
def H1 : Prop :=
  ∀ (s n j : ℕ) (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t →
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  let B := HSpace s × HSpace n
  ∀ (Q : MvPolynomial Bool L) (T : Set (MvPolynomial D L)),
  let q := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q
  let C := fun u b => {x : B | ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ (projPt z, projPt w) = x ∧
    ∀ P ∈ T, eval₂Hom (algebraMap L ℂ)
      (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) P = 0}
  q t a = 0 → deriv (q t) a ≠ 0 →
  (∀ P ∈ T, ∃ e, P.IsHomogeneous e) →
  (∀ x : D → ℂ, (∀ P ∈ T, eval₂Hom (algebraMap L ℂ) x P = 0) →
    ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) →
  IsConnected (C t a) →
  (∀ x ∈ C t a, ∃ (d : HChartSpace j) (g : HChartSpace j → B),
    g d = x ∧ ContDiffAt ℝ ω g d ∧ Function.Injective (fderiv ℝ g d) ∧
    (∀ᶠ v in 𝓝 d, g v ∈ C t a) ∧ (∀ W ∈ 𝓝 d, ∀ᶠ y in 𝓝[C t a] x, y ∈ g '' W)) →
  ∀ (x : D → ℂ) (i : Fin (s+1) × Fin (n+1)), x (0,i) = 1 → x (1,i) = t → x (2,i) = a →
  (∀ P ∈ T, eval₂Hom (algebraMap L ℂ) x P = 0) →
  let Y := {z : D → ℂ | z (0,i) = 1 ∧ q (z (1,i)) (z (2,i)) = 0 ∧
    ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) z P = 0}
  let I := vanishingIdeal ℂ Y
  let m := (RingHom.ker (eval x)).map (Ideal.Quotient.mk I)
  ∃ _ : m.IsPrime, IsRegularLocalRing (Localization.AtPrime m) ∧
    ringKrullDim (Localization.AtPrime m) = (j+1)
def H2 : Prop :=
  ∀ (N d : ℕ) (D : Type) (e : Fin (N+1) ≃ D) (X S : Set (HSpace N)),
  ProjAlg N X → S ⊆ X → IsConnected S →
  (∀ y ∈ S, ∃ (i : D) (x : D → ℂ), x i = 1 ∧ projPt (x ∘ e) = y ∧
    let I := vanishingIdeal ℂ {z : D → ℂ | z i = 1 ∧ projPt (z ∘ e) ∈ X}
    let m := (RingHom.ker (eval x)).map (Ideal.Quotient.mk I)
    ∃ _ : m.IsPrime, IsRegularLocalRing (Localization.AtPrime m) ∧
      ringKrullDim (Localization.AtPrime m) = d) →
  ∃ (m : ℕ) (M : Set (HSpace m)) (F : HSpace m → HSpace N) (I : HSpace N → HSpace m),
    ProjAlg m M ∧
    (∀ x ∈ M, ∃ (i : Fin (m+1)) (J : Ideal (MvPolynomial (Fin (m+1)) ℂ)), x (i,i) ≠ 0 ∧
      (∀ z, (∀ p ∈ J, eval z p = 0) ↔ z i = 1 ∧ projPt z ∈ M) ∧
      SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (m+1)) ℂ ⧸ J))))) ∧
    MapsTo F M X ∧
    (∀ x ∈ M, ∃ f : HSpace m → (Fin (N+1) → ℂ), ContinuousAt f x ∧
      ∀ᶠ y in 𝓝 x, y ∈ M → f y ≠ 0 ∧ projPt (f y) = F y ∧
        ∀ v, v ≠ 0 → projPt v = y → DifferentiableAt ℂ (f ∘ projPt) v) ∧
    ∀ x ∈ S, ∃ L : HSpace N → HSpace m, ContDiffAt ℝ ω L x ∧
      ∀ᶠ z in 𝓝[X] x, L z = I z ∧ I z ∈ M ∧ F (I z) = z
def H3 : Prop :=
  ∀ (N d : ℕ) (X S : Set (HSpace N)), S ⊆ X → IsConnected S →
  ∀ (m : ℕ) (M : Set (HSpace m)) (F : HSpace m → HSpace N) (I : HSpace N → HSpace m),
  ProjAlg m M →
    (∀ x ∈ M, ∃ (i : Fin (m+1)) (J : Ideal (MvPolynomial (Fin (m+1)) ℂ)), x (i,i) ≠ 0 ∧
      (∀ z, (∀ p ∈ J, eval z p = 0) ↔ z i = 1 ∧ projPt z ∈ M) ∧
      SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin (m+1)) ℂ ⧸ J))))) →
    MapsTo F M X →
    (∀ x ∈ M, ∃ f : HSpace m → (Fin (N+1) → ℂ), ContinuousAt f x ∧
      ∀ᶠ y in 𝓝 x, y ∈ M → f y ≠ 0 ∧ projPt (f y) = F y ∧
        ∀ v, v ≠ 0 → projPt v = y → DifferentiableAt ℂ (f ∘ projPt) v) →
    (∀ x ∈ S, ∃ L : HSpace N → HSpace m, ContDiffAt ℝ ω L x ∧
      ∀ᶠ z in 𝓝[X] x, L z = I z ∧ I z ∈ M ∧ F (I z) = z) →
  ∃ (b : ℕ) (B : Set (HSpace b)) (A : HSpace b → HSpace N) (J : HSpace N → HSpace b),
    SmoothProj b d B ∧ MapsTo A B X ∧ ContDiff ℝ ω A ∧
    (∀ z : Fin (b+1) → ℂ, z ≠ 0 → projPt z ∈ B → ∃ σ : Fin (N+1) → Fin (b+1),
      z ∘ σ ≠ 0 ∧ ∀ w, w ≠ 0 → projPt w ∈ B → w ∘ σ ≠ 0 → projPt (w ∘ σ) = A (projPt w)) ∧
    ∀ x ∈ S, ∃ L : HSpace N → HSpace b, ContDiffAt ℝ ω L x ∧
      ∀ᶠ z in 𝓝[X] x, L z = J z ∧ J z ∈ B ∧ A (J z) = z
def H4 : Prop :=
  ∀ (s n d : ℕ) (t a : ℂ) (L : Type) [CommRing L] [Algebra L ℂ],
  let H k := HSpace k
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  let B := H s × H n
  ∀ (Q : MvPolynomial Bool L) (T : Set (MvPolynomial D L)),
  let q := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q
  let Z := {x : D → ℂ | ∀ P ∈ T, eval₂Hom (algebraMap L ℂ) x P = 0}
  let C := fun u b => {x : B | ∃ z w, z ≠ 0 ∧ w ≠ 0 ∧ (projPt z, projPt w) = x ∧
    (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) ∈ Z}
  q t a = 0 → (∀ P ∈ T, ∃ e, P.IsHomogeneous e) →
  (∀ x ∈ Z, ∃ (r : Fin 3 → ℂ) (z : Fin (s+1) → ℂ) (w : Fin (n+1) → ℂ), ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) →
  IsConnected (C t a) →
  ∃ (N : ℕ) (e : Fin (N+1) ≃ D) (X S : Set (H N)),
  ProjAlg N X ∧ S ⊆ X ∧ IsConnected S ∧
  (∀ y ∈ S, ∃ i, ∃ x ∈ Z, x (0,i) = 1 ∧ x (1,i) = t ∧ x (2,i) = a ∧ projPt (x ∘ e) = y ∧
    {z : D → ℂ | z (0,i) = 1 ∧ projPt (z ∘ e) ∈ X} = {z : D → ℂ | z (0,i) = 1 ∧ q (z (1,i)) (z (2,i)) = 0 ∧ z ∈ Z}) ∧
  ((∃ (b : ℕ) (B : Set (H b)) (A : H b → H N) (J : H N → H b),
    SmoothProj b d B ∧ MapsTo A B X ∧ ContDiff ℝ ω A ∧
    (∀ z, z ≠ 0 → projPt z ∈ B → ∃ σ : Fin (N+1) → Fin (b+1),
      z ∘ σ ≠ 0 ∧ ∀ w, w ≠ 0 → projPt w ∈ B → w ∘ σ ≠ 0 → projPt (w ∘ σ) = A (projPt w)) ∧
    ∀ x ∈ S, ∃ L : H N → H b, ContDiffAt ℝ ω L x ∧
      ∀ᶠ z in 𝓝[X] x, L z = J z ∧ J z ∈ B ∧ A (J z) = z) →
  ∀ U ∈ 𝓝 t, ∀ W ∈ 𝓝 a,
  ∃ (m : ℕ) (M : Set (H m)) (F : H m → H n),
  SmoothProj m d M ∧
  (∀ z, z ≠ 0 → projPt z ∈ M →
    ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)) ∧
  ∃ (i : B → H m) (p : H m → ℂ), ∀ x ∈ C t a,
  ContDiffAt ℝ ω p (i x) ∧
  (∀ᶠ y in 𝓝[M] (i x), ∃ b z, p y ∈ U ∧ b ∈ W ∧ q (p y) b = 0 ∧ (z,F y) ∈ C (p y) b) ∧
  ∃ r : ℂ × ℂ × B → H m, ContDiffAt ℝ ω r (t,a,x) ∧
  (∀ᶠ y in 𝓝[C t a] x, r (t,a,y) = i y) ∧
  ∀ᶠ y in 𝓝 (t,a,x), q y.1 y.2.1 = 0 → y.2.2 ∈ C y.1 y.2.1 →
    r y ∈ M ∧ p (r y) = y.1 ∧ F (r y) = y.2.2.2)
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro germ resolve regular segre s n j t a K L ht D B Q T q C hq hd hom pure conn charts
  obtain ⟨N,e,X,S,alg,sx,sc,cover,applyModel⟩ :=
    segre s n (j+1) t a L Q T hq hom pure conn
  apply applyModel
  have smooth := germ s n j t a K L ht Q T hq hd hom pure conn charts
  have patches := resolve N (j+1) D e X S alg sx sc
  suffices h : ∀ y ∈ S, ∃ (i : D) (x : D → ℂ), x i = 1 ∧ projPt (x ∘ e) = y ∧
      let I := vanishingIdeal ℂ {z : D → ℂ | z i = 1 ∧ projPt (z ∘ e) ∈ X}
      let m := (RingHom.ker (eval x)).map (Ideal.Quotient.mk I)
      ∃ _ : m.IsPrime, IsRegularLocalRing (Localization.AtPrime m) ∧
        ringKrullDim (Localization.AtPrime m) = (j+1) by
    obtain ⟨m,M,F,I,hM,hp,into,hF,hI⟩ := patches h
    exact regular N (j+1) X S sx sc m M F I hM hp into hF hI
  intro y hy
  obtain ⟨i,x,hx,h0,h1,h2,proj,eq⟩ := cover y hy
  refine ⟨(0,i),x,h0,proj,?_⟩
  rw [eq]
  exact smooth x i h0 h1 h2 hx
end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
