import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H3.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1.H3
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1

/-!
## One supported period at a time

In the descent problem of #420975 there must be a *single* source
retaining at least d rationally independent periods. The first question
asks for just one homology class detected by a cochain with two
independent values and supported in codimension at least two. Its
representative there need not be smooth. The second is geometric:
put finitely many such supports in the image of one smooth divisor
model. The last asks for a rational Hodge lift of a single class
supported on the image.

The distinction between support and smooth sources is motivated by
Benoist and Ottem, Two coniveau filtrations, §2.2 (arXiv:2003.02199).
We do not assume their comparison result supplies the Hodge lift here.
The chain conventions follow @William7743 in #400093.

The key is to project the VALUES over ℚ away from the periods already
obtained. The cochain may change at each stage, while the supports
found in earlier stages can all be retained. No continuity of this
auxiliary rational projection is needed.
-/
open OMA.S_wp_hodge_conjecture Module Submodule Set
open scoped Classical

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k, k+2 ≤ d →
    let W := fun m j (Y : Set (HSpace m)) =>
      span ℚ {c : Chain (2*k) (HSpace m) |
        ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
        ⨅ ω : {ω // OffDiagonalTest Y j k ω},
          LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
    ∀ f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ,
    (∀ b, ChainIn X b → f (boundary (2*k) b) = 0) →
    ∀ u v : Chain (2*k) (HSpace n), u ∈ W n d X → v ∈ W n d X →
    f u ≠ 0 → (∀ r : ℚ, f v ≠ r • f u) →
    ∃ c ∈ W n d X, f c ≠ 0 ∧ ∃ Z ⊆ X, SmallSupport n (d-2) Z ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Z a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a

def H2 : Prop :=
  ∀ n d X, SmoothProj n d X → 2 ≤ d → ∀ Z : Fin d → Set (HSpace n),
    (∀ i, Z i ⊆ X ∧ SmallSupport n (d-2) (Z i)) →
    ∃ m Y, SmoothProj m (d-1) Y ∧ ∃ h : C(HSpace m,HSpace n),
      MapsTo h Y X ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Y →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = h (projPt w)) ∧
      ∀ i, Z i ⊆ h '' Y

def H3 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k, k+2 ≤ d →
    let W := fun m j (Y : Set (HSpace m)) =>
      span ℚ {c : Chain (2*k) (HSpace m) |
        ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
        ⨅ ω : {ω // OffDiagonalTest Y j k ω},
          LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
    ∀ m Y, SmoothProj m (d-1) Y → ∀ h : C(HSpace m,HSpace n),
      MapsTo h Y X →
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Y →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = h (projPt w)) →
      ∀ c ∈ W n d X, (∃ a : Chain (2*k) (HSpace n), ChainIn (h '' Y) a ∧
        IsCycle a ∧ ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a) →
      ∃ a ∈ W m (d-1) Y, ∃ b, ChainIn X b ∧ boundary (2*k) b =
        c - Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => h.comp s) a

lemma extra {d j : ℕ} (v : Fin (d+1) → ℝ) (hv : LinearIndependent ℚ v)
    (s : Fin j → ℝ) (hj : j ≤ d) :
    ∃ i, v i ∉ span ℚ (range s) := by
  by_contra! h
  have hsub : span ℚ (range v) ≤ span ℚ (range s) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have := Module.Finite.span_of_finite ℚ (Set.finite_range s)
  have hle := (Submodule.finrank_mono hsub).trans (finrank_range_le_card s)
  rw [finrank_span_eq_card hv, Fintype.card_fin, Fintype.card_fin] at hle
  omega

/-- From detection in every two-dimensional rational quotient image,
choose d supported periods without assuming that the detector can
prescribe any of the original cycles. -/
lemma selectPeriods {d : ℕ} {V : Type} (f : V → ℝ)
    (P : V → Prop) (v : Fin (d+1) → V) (hv : LinearIndependent ℚ (f ∘ v))
    (detect : ∀ (p : ℝ →ₗ[ℚ] ℝ) (i l : Fin (d+1)),
      p (f (v i)) ≠ 0 → (∀ r : ℚ, p (f (v l)) ≠ r • p (f (v i))) →
      ∃ x, P x ∧ p (f x) ≠ 0) (j : ℕ) (hj : j ≤ d) :
    ∃ w : Fin j → V, (∀ i, P (w i)) ∧ LinearIndependent ℚ (f ∘ w) := by
  induction j with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, linearIndependent_empty_type⟩
  | succ j ih =>
    obtain ⟨s, hs, li⟩ := ih (by omega)
    let E := span ℚ (range (f ∘ s))
    obtain ⟨F,hF⟩ := E.exists_isCompl
    let p := F.projection E hF.symm
    have hker : ∀ x, p x = 0 ↔ x ∈ E := by
      intro x
      rw [← LinearMap.mem_ker, show LinearMap.ker p = E from
        Submodule.ker_projection hF.symm]
    obtain ⟨i,hi⟩ := extra _ hv (f ∘ s) (by omega)
    let t : Fin (j+1) → ℝ := Fin.cons (f (v i)) (f ∘ s)
    obtain ⟨l,hl⟩ := extra _ hv t hj
    have hq : ∀ r : ℚ, p (f (v l)) ≠ r • p (f (v i)) := by
      intro r he
      have he' : f (v l) - r • f (v i) ∈ E :=
        (hker _).mp (by rw [map_sub,map_smul,he,sub_self])
      have hsub : E ≤ span ℚ (range t) := by
        apply span_mono
        rintro _ ⟨a,rfl⟩
        exact ⟨a.succ, by simp [t]⟩
      have hm : f (v i) ∈ span ℚ (range t) := subset_span ⟨0, by simp [t]⟩
      apply hl
      simpa using (span ℚ (range t)).add_mem (hsub he') ((span ℚ (range t)).smul_mem r hm)
    obtain ⟨x,hx,hne⟩ := detect p i l (mt (hker _).mp hi) hq
    refine ⟨Fin.cons x s, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ k => simpa using hs k
    · rw [Fin.comp_cons, linearIndependent_finCons]
      exact ⟨li, mt (hker _).mpr hne⟩

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro detect model lift n d X sx k hk W f hf rich
  obtain ⟨v,hv,li⟩ := rich
  let P := fun c : Chain (2*k) (HSpace n) =>
    c ∈ W n d X ∧ ∃ Z ⊆ X, SmallSupport n (d-2) Z ∧
      ∃ a : Chain (2*k) (HSpace n), ChainIn Z a ∧ IsCycle a ∧
        ∃ b, ChainIn X b ∧ boundary (2*k) b = c - a
  have pick : ∀ (p : ℝ →ₗ[ℚ] ℝ) (i l : Fin (d+1)),
      p (f (v i)) ≠ 0 → (∀ r : ℚ, p (f (v l)) ≠ r • p (f (v i))) →
      ∃ x, P x ∧ p (f x) ≠ 0 := by
    intro p i l hi hl
    have closed : ∀ b, ChainIn X b → (p.comp f) (boundary (2*k) b) = 0 := by
      intro b hb
      rw [LinearMap.comp_apply, hf b hb, map_zero]
    obtain ⟨x,hx,ne,z⟩ := detect n d X sx k hk (p.comp f) closed
      (v i) (v l) (hv i) (hv l) hi hl
    exact ⟨x,⟨hx,z⟩,ne⟩
  obtain ⟨c,hc,ind⟩ := selectPeriods f P v li pick d le_rfl
  choose Z sub small rep using fun i => (hc i).2
  obtain ⟨m,Y,sy,h,hy,alg,hZ⟩ := model n d X sx (by omega) Z (fun i => ⟨sub i,small i⟩)
  let push := Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => h.comp s)
  have transfer : ∀ i, ∃ a ∈ W m (d-1) Y, (f.comp push) a = f (c i) := by
    intro i
    obtain ⟨u,hu,cyc,bd⟩ := rep i
    obtain ⟨a,ha,b,hb,eq⟩ := lift n d X sx k hk m Y sy h hy alg (c i) (hc i).1
      ⟨u, fun s hs t => hZ i (hu s hs t), cyc, bd⟩
    have test := hf b hb
    rw [eq,map_sub,sub_eq_zero] at test
    exact ⟨a,ha,test.symm⟩
  choose a ha eq using transfer
  refine ⟨m,Y,sy,h,hy,alg,?_⟩
  intro g
  rw [show d-1+1 = d by omega]
  refine ⟨a,ha,?_⟩
  have same : g ∘ a = f ∘ c := funext eq
  exact same.symm ▸ ind

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1
