import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3_H1_R2
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H3.R3.H1.R2.H2.R1 of step
-- wp-hodge-conjecture.R2.H3.R3.H1.R2.H2

/-!
Smooth-Variety Hypersurface Cutting and Deligne Lift Reduction

Splits OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2 into two independent
obligations while eliminating codimensions k = 0, 1 unconditionally inline:
1. H1: Codimension-1 homogeneous hypersurface cutting on a single smooth
   connected projective (j + 1)-fold W.
2. H2: Deligne simultaneous smooth (j + 1)-fold lifting and proper image
   SmallSupport preservation for a (j + 1)-supported cycle homologous to c.

Proves SmallSupport m j of homogeneous cuts W intersect V(P) inline via
Hermitian projector scaling invariance, pulls back rational detection L
along the winning pushforward F i0, and pushes the cut cycle forward into X.
-/

namespace OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1

open OMA.S_wp_hodge_conjecture Set
open scoped Classical BigOperators

private theorem exists_smul_of_projPt_eq {m : ℕ} {q q₀ : Fin (m + 1) → ℂ}
    (hq : q ≠ 0) (hq₀ : q₀ ≠ 0) (heq : projPt q = projPt q₀) :
    ∃ s : ℂ, s ≠ 0 ∧ q = s • q₀ := by
  have hex : ∃ i₀ : Fin (m + 1), q₀ i₀ ≠ 0 := by
    by_contra h
    exact hq₀ (funext fun i => Classical.not_not.mp fun hi => h ⟨i, hi⟩)
  obtain ⟨i₀, hi₀⟩ := hex
  have hns : (∑ i : Fin (m + 1), q i * star (q i)) ≠ 0 :=
    OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hq
  have hns₀ : (∑ i : Fin (m + 1), q₀ i * star (q₀ i)) ≠ 0 :=
    OMA.R_wp_hodge_conjecture_R2.normSum_ne_zero' hq₀
  have hdiag := congrFun heq (i₀, i₀)
  simp only [projPt] at hdiag
  have hqi₀ : q i₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_div] at hdiag
    exact mul_ne_zero hi₀ (star_ne_zero.mpr hi₀)
      ((div_eq_zero_iff.mp hdiag.symm).resolve_right hns₀)
  let s : ℂ := q i₀ / q₀ i₀
  have hs_ne : s ≠ 0 := div_ne_zero hqi₀ hi₀
  refine ⟨s, hs_ne, funext fun i => ?_⟩
  have hij := congrFun heq (i, i₀)
  simp only [projPt] at hij
  have hdiag' : q i₀ * star (q i₀) * (∑ j, q₀ j * star (q₀ j)) =
      q₀ i₀ * star (q₀ i₀) * (∑ j, q j * star (q j)) :=
    (div_eq_div_iff hns hns₀).mp hdiag
  have hij' : q i * star (q i₀) * (∑ j, q₀ j * star (q₀ j)) =
      q₀ i * star (q₀ i₀) * (∑ j, q j * star (q j)) :=
    (div_eq_div_iff hns hns₀).mp hij
  have hcross : (q i * q₀ i₀ - q₀ i * q i₀) *
      (star (q i₀) * (∑ j, q₀ j * star (q₀ j))) = 0 := by
    linear_combination q₀ i₀ * hij' - q₀ i * hdiag'
  have hsub : q i * q₀ i₀ - q₀ i * q i₀ = 0 :=
    (mul_eq_zero.mp hcross).resolve_right (mul_ne_zero (star_ne_zero.mpr hqi₀) hns₀)
  have hmul_eq : q i * q₀ i₀ = q i₀ * q₀ i := by linear_combination hsub
  simp only [Pi.smul_apply, smul_eq_mul, s, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact hmul_eq

private theorem eval_smul_eq_pow_mul {σ : Type*} {e : ℕ}
    {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous e) (s : ℂ) (z : σ → ℂ) :
    MvPolynomial.eval (s • z) P = s ^ e * MvPolynomial.eval z P := by
  have hprod : ∀ m : σ →₀ ℕ,
      (m.prod fun i k => (s * z i) ^ k) =
        s ^ (m.sum fun _ k => k) * (m.prod fun i k => z i ^ k) := by
    intro m
    induction m using Finsupp.induction with
    | zero => simp
    | single_add a b f ha hb ih =>
      have hs1 : (Finsupp.single a b).sum (fun _ k => k) = b := Finsupp.sum_single_index rfl
      have hp1 : (Finsupp.single a b).prod (fun i k => (s * z i) ^ k) = (s * z a) ^ b :=
        Finsupp.prod_single_index (pow_zero _)
      have hp2 : (Finsupp.single a b).prod (fun i k => z i ^ k) = z a ^ b :=
        Finsupp.prod_single_index (pow_zero _)
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          hs1, hp1, hp2, mul_pow, pow_add, ih]
      ring
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : (m.sum fun _ k => k) = e := by
    have h := hP (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul]
  rw [hprod m, hdeg]
  ring

private theorem smallSupport_homog_cut_smooth {m j e : ℕ}
    {W : Set (HSpace m)} (hW : ProjAlg m W)
    {P : MvPolynomial (Fin (m + 1)) ℂ} (hP : P.IsHomogeneous e)
    (LZ : Fin (j + 1) → Fin (m + 1) → ℂ)
    (hLZ : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ W → MvPolynomial.eval z P = 0 →
      ∃ r : Fin (j + 1), (∑ i : Fin (m + 1), LZ r i * z i) ≠ 0) :
    SmallSupport m j
      {x ∈ W | ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z = x → MvPolynomial.eval z P = 0} := by
  obtain ⟨EW, hEW_hom, hEW_iff⟩ := hW
  refine ⟨⟨insert P EW, ?_, ?_⟩, LZ, ?_⟩
  · intro f hf
    rcases hf with rfl | hfW
    · exact ⟨e, hP⟩
    · exact hEW_hom f hfW
  · intro x
    constructor
    · rintro ⟨hxW, hxP⟩
      obtain ⟨z, hz_ne, hpx, hzEW⟩ := (hEW_iff x).mp hxW
      refine ⟨z, hz_ne, hpx, ?_⟩
      intro f hf
      rcases hf with rfl | hfW
      · exact hxP z hz_ne hpx
      · exact hzEW f hfW
    · rintro ⟨z, hz_ne, hpx, hz_all⟩
      have hzP : MvPolynomial.eval z P = 0 := hz_all P (Set.mem_insert P EW)
      have hxW : x ∈ W := (hEW_iff x).mpr
        ⟨z, hz_ne, hpx, fun f hf => hz_all f (Set.mem_insert_of_mem P hf)⟩
      refine ⟨hxW, ?_⟩
      intro z' hz'_ne hpx'
      obtain ⟨s, _, hz'_eq⟩ := exists_smul_of_projPt_eq hz'_ne hz_ne (hpx'.trans hpx.symm)
      rw [hz'_eq, eval_smul_eq_pow_mul hP s z, hzP, mul_zero]
  · intro z hz_ne hzA
    exact hLZ z hz_ne hzA.1 (hzA.2 z hz_ne rfl)

private theorem chainIn_mapDomain {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {q : ℕ} {G : C(E₁, E₂)} {A : Set E₁} {B : Set E₂} (hAB : MapsTo G A B)
    {u : Chain q E₁} (hu : ChainIn A u) :
    ChainIn B (Finsupp.mapDomain (fun s : Simplex q E₁ => G.comp s) u) := by
  intro s hs t
  obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact hAB (hu u₀ (Finsupp.mem_support_iff.mp hu₀) t)

private theorem boundary_mapDomain {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {q : ℕ} {G : C(E₁, E₂)} (u : Chain (q + 1) E₁) :
    boundary q (Finsupp.mapDomain (fun s : Simplex (q + 1) E₁ => G.comp s) u) =
      Finsupp.mapDomain (fun s : Simplex q E₁ => G.comp s) (boundary q u) := by
  have hexp : u = ∑ s ∈ u.support, u s • Finsupp.single s (1 : ℚ) := by
    have h := (Finsupp.sum_single u).symm
    rw [Finsupp.sum] at h
    conv_lhs => rw [h]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hexp]
  conv_rhs => rw [hexp]
  simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, Finsupp.mapDomain_single,
    map_sum, map_smul, boundary, Finsupp.linearCombination_single, one_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1

private theorem isCycle_mapDomain {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {q : ℕ} {G : C(E₁, E₂)} {u : Chain q E₁} (hu : IsCycle u) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex q E₁ => G.comp s) u) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j (Finsupp.mapDomain (fun s : Simplex (j + 1) E₁ => G.comp s) u) = 0
    rw [boundary_mapDomain, hu, Finsupp.mapDomain_zero]

/-- Codimension-1 homogeneous hypersurface cutting on a single smooth connected (j + 1)-fold. -/
def H1 : Prop :=
  ∀ (m k j : ℕ) (W : Set (HSpace m)), SmoothProj m (j + 1) W →
    2 ≤ k → k + 1 ≤ j → j + 1 ≤ 2 * k →
    ∀ u : Chain (2 * k) (HSpace m), ChainIn W u → IsSmoothChain u → IsCycle u →
    (∀ ω, OffDiagonalTest W (j + 1) k ω → period ω u = 0) →
    ∀ L : Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ,
      (∀ b, ChainIn W b → L (boundary (2 * k) b) = 0) → L u ≠ 0 →
    ∃ (e : ℕ) (P : MvPolynomial (Fin (m + 1)) ℂ) (LZ : Fin (j + 1) → Fin (m + 1) → ℂ),
      P.IsHomogeneous e ∧
      (∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ W → MvPolynomial.eval z P = 0 →
        ∃ r : Fin (j + 1), (∑ i : Fin (m + 1), LZ r i * z i) ≠ 0) ∧
      ∃ v : Chain (2 * k) (HSpace m),
        ChainIn {x ∈ W | ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z = x →
          MvPolynomial.eval z P = 0} v ∧
        IsCycle v ∧ L v ≠ 0

/-- Deligne simultaneous smooth (j + 1)-fold lifting and proper image SmallSupport preservation. -/
def H2 : Prop :=
  ∀ (n d k j : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    2 ≤ k → k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X d k ω → period ω c = 0) →
    ∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n (j + 1) Y →
    ∀ a : Chain (2 * k) (HSpace n), ChainIn Y a → IsCycle a →
    (∃ b, ChainIn X b ∧ boundary (2 * k) b = c - a) →
    ∃ (r m : ℕ) (W : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m, HSpace n))
      (u : Fin r → Chain (2 * k) (HSpace m)),
      (∀ i, SmoothProj m (j + 1) (W i) ∧ MapsTo (F i) (W i) X ∧
        ChainIn (W i) (u i) ∧ IsSmoothChain (u i) ∧ IsCycle (u i) ∧
        ∀ ω, OffDiagonalTest (W i) (j + 1) k ω → period ω (u i) = 0) ∧
      (∀ i A, A ⊆ W i → SmallSupport m j A → SmallSupport n j ((F i) '' A)) ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧
        boundary (2 * k) b = c -
          ∑ i, Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s) (u i)

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2.H2 := by
  intro hCut hLift n d X hX k j hkj hjd hj2k c hc hcs hcy hper hYa L hLb hLc
  have hk2 : 2 ≤ k := by omega
  obtain ⟨Y, hYX, hYsup, a, haY, hacy, b, hbX, hbdry⟩ := hYa
  obtain ⟨r, m, W, F, u, hW, hImg, b₁, hb₁X, hbd₁⟩ :=
    hLift n d k j X hX hk2 hkj hjd hj2k c hc hcs hcy hper Y hYX hYsup a haY hacy ⟨b, hbX, hbdry⟩
  have hsum_ne : (∑ i : Fin r,
      L (Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s) (u i))) ≠ 0 := by
    have h0 : L (boundary (2 * k) b₁) = 0 := hLb b₁ hb₁X
    rw [hbd₁, map_sub, map_sum] at h0
    intro hz
    rw [hz, sub_zero] at h0
    exact hLc h0
  have hex_i : ∃ i : Fin r,
      L (Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i).comp s) (u i)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum_ne (Finset.sum_eq_zero fun i _ => hall i)
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨hWsm, hMap, huW, huSm, huCy, huPer⟩ := hW i₀
  let L_W : Chain (2 * k) (HSpace m) →ₗ[ℚ] ℚ :=
    L.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2 * k) (HSpace m) => (F i₀).comp s))
  have hLW_bd : ∀ b' : Chain (2 * k + 1) (HSpace m), ChainIn (W i₀) b' →
      L_W (boundary (2 * k) b') = 0 := by
    intro b' hb'
    change L (Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i₀).comp s)
      (boundary (2 * k) b')) = 0
    rw [← boundary_mapDomain]
    exact hLb _ (chainIn_mapDomain hMap hb')
  obtain ⟨e, P, LZ, hP, hLZ, v, hvA, hvCy, hLv⟩ :=
    hCut m k j (W i₀) hWsm hk2 hkj hj2k (u i₀) huW huSm huCy huPer L_W hLW_bd hi₀
  let A : Set (HSpace m) :=
    {x ∈ W i₀ | ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z = x → MvPolynomial.eval z P = 0}
  have hAsup : SmallSupport m j A := smallSupport_homog_cut_smooth hWsm.1 hP LZ hLZ
  let Z : Set (HSpace n) := (F i₀) '' A
  have hZX : Z ⊆ X := by
    rintro _ ⟨x, hxA, rfl⟩
    exact hMap hxA.1
  have hZsup : SmallSupport n j Z := hImg i₀ A (fun _ hx => hx.1) hAsup
  let a₀ : Chain (2 * k) (HSpace n) :=
    Finsupp.mapDomain (fun s : Simplex (2 * k) (HSpace m) => (F i₀).comp s) v
  exact ⟨Z, hZX, hZsup, a₀,
    chainIn_mapDomain (fun x hx => (⟨x, hx, rfl⟩ : (F i₀) x ∈ Z)) hvA,
    isCycle_mapDomain hvCy, hLv⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R3_H1_R2_H2_R1
