import OMAStatements.S_arxiv_2312_07985_c2
import Mathlib

/-!
Proof of arxiv-2312.07985-c2. Source of the argument: the gauge invariance explained by Sahoo and Salo, The linearized
Calderón problem for polyharmonic operators, Section 2, https://arxiv.org/abs/2207.05803, to which the first remark after
Theorem 1.1 of https://arxiv.org/abs/2312.07985 refers.

Idea. Take a smooth function ψ with values in [1, 2], equal to 1 outside a compact subset of Ω and not constant on Ω.
By the Leibniz rule ψ⁻¹ L ψ is again (-Δ)² plus a third-order perturbation, with explicit admissible coefficients, which
agree with those of L where ψ is 1. Multiplication by ψ maps the solutions of the new equation onto those of the old one
and does not change them near the boundary, so the boundary data are the same. The (i, i, i) component of the
third-order coefficient changes by a nonzero multiple of ψ⁻¹ ∂_i ψ, which is not zero somewhere in Ω.
-/

open scoped ContDiff NNReal Topology InnerProductSpace
open Laplacian
open OMA.S_arxiv_2312_07985_c2

/-- pointwise criterion -/
lemma hol_iff {n : ℕ} {α : ℝ≥0} {s : Set (E n)} {f : E n → ℂ} {C : ℝ≥0} :
    HolderOnWith C α f s ↔ ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ C * dist x y ^ (α : ℝ) := by
  constructor
  · intro h x hx y hy
    exact h.dist_le hx hy
  · intro h x hx y hy
    have h1 := h x hx y hy
    have h2 : nndist (f x) (f y) ≤ C * nndist x y ^ (α : ℝ) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      exact h1
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg]
    exact_mod_cast h2

lemma hol_mono {n : ℕ} {α : ℝ≥0} {s t : Set (E n)} {f : E n → ℂ} (h : Hol α s f) (hts : t ⊆ s) :
    Hol α t f := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono hts⟩

lemma hol_congr {n : ℕ} {α : ℝ≥0} {s : Set (E n)} {f g : E n → ℂ} (h : Hol α s f) (hfg : Set.EqOn g f s) :
    Hol α s g := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro x hx y hy
  rw [hfg hx, hfg hy]
  exact hC x hx y hy

lemma hol_const {n : ℕ} {α : ℝ≥0} {s : Set (E n)} (c : ℂ) : Hol α s (fun _ => c) := by
  refine ⟨0, hol_iff.2 ?_⟩
  intro x _ y _
  simp

lemma hol_add {n : ℕ} {α : ℝ≥0} {s : Set (E n)} {f g : E n → ℂ} (hf : Hol α s f) (hg : Hol α s g) :
    Hol α s (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, hol_iff.2 ?_⟩
  intro x hx y hy
  have h1 := hol_iff.1 hC x hx y hy
  have h2 := hol_iff.1 hD x hx y hy
  have h3 := dist_add_add_le (f x) (g x) (f y) (g y)
  push_cast
  nlinarith

lemma hol_bdd {n : ℕ} {α : ℝ≥0} {s : Set (E n)} (hs : Bornology.IsBounded s) {f : E n → ℂ} (hf : Hol α s f) :
    ∃ M : ℝ≥0, ∀ x ∈ s, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, by simp⟩
  · refine ⟨‖f a‖₊ + C * (Metric.diam s).toNNReal ^ (α : ℝ), ?_⟩
    intro x hx
    have h1 := hol_iff.1 hC x hx a ha
    have h2 : dist x a ^ (α : ℝ) ≤ Metric.diam s ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg (Metric.dist_le_diam_of_mem hs hx ha) α.coe_nonneg
    have h3 : ‖f x‖ ≤ ‖f a‖ + dist (f x) (f a) := by
      rw [dist_eq_norm]
      calc ‖f x‖ = ‖f a + (f x - f a)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    push_cast
    rw [Real.coe_toNNReal _ Metric.diam_nonneg]
    have h4 : (C : ℝ) * dist x a ^ (α : ℝ) ≤ C * Metric.diam s ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left h2 C.coe_nonneg
    linarith

lemma hol_mul {n : ℕ} {α : ℝ≥0} {s : Set (E n)} (hs : Bornology.IsBounded s) {f g : E n → ℂ}
    (hf : Hol α s f) (hg : Hol α s g) : Hol α s (fun x => f x * g x) := by
  obtain ⟨M, hM⟩ := hol_bdd hs hf
  obtain ⟨N, hN⟩ := hol_bdd hs hg
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨M * D + N * C, hol_iff.2 ?_⟩
  intro x hx y hy
  have h1 := hol_iff.1 hC x hx y hy
  have h2 := hol_iff.1 hD x hx y hy
  rw [dist_eq_norm] at h1 h2 ⊢
  have h3 : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  have hd : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  rw [h3]
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖ ≤ ‖f x * (g x - g y)‖ + ‖(f x - f y) * g y‖ := norm_add_le _ _
    _ = ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by rw [norm_mul, norm_mul]
    _ ≤ M * (D * dist x y ^ (α : ℝ)) + (C * dist x y ^ (α : ℝ)) * N := by
        gcongr
        · exact hM x hx
        · exact hN y hy
    _ = _ := by push_cast; ring

lemma hol_sum {n : ℕ} {α : ℝ≥0} {s : Set (E n)} {ι : Type} (t : Finset ι) {f : ι → E n → ℂ}
    (hf : ∀ i, Hol α s (f i)) : Hol α s (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hol_const (α := α) (s := s) 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact hol_add (hf a) ih

lemma hol_of_contDiff {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {s : Set (E n)} (hs : Bornology.IsBounded s)
    {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) : Hol α s f := by
  obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : E n)
  have h1 : LocallyLipschitz f := (hf.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 f).locallyLipschitz
  obtain ⟨K, hK⟩ := h1.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : E n) R)
  have h2 : HolderOnWith K 1 f s := (holderOnWith_one.2 (hK.mono hR))
  have h3 := hol_iff.1 h2
  refine ⟨K * (Metric.diam s).toNNReal ^ (1 - (α : ℝ)), hol_iff.2 ?_⟩
  intro x hx y hy
  have h4 := h3 x hx y hy
  have hα' : (0 : ℝ) ≤ 1 - α := by
    have : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    linarith
  have h5 : dist x y ≤ Metric.diam s ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (Real.rpow_nonneg Metric.diam_nonneg _) (Real.rpow_nonneg le_rfl _)
    · calc dist x y = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
            rw [← Real.rpow_add h0]; simp
        _ ≤ _ := by
            gcongr
            exact Metric.dist_le_diam_of_mem hs hx hy
  push_cast
  rw [Real.coe_toNNReal _ Metric.diam_nonneg]
  simp only [NNReal.coe_one, Real.rpow_one] at h4
  calc dist (f x) (f y) ≤ K * dist x y := h4
    _ ≤ K * (Metric.diam s ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
    _ = _ := by ring

/-! Derivatives on an open set. -/

section calculus
variable {n : ℕ} {Ω : Set (E n)}

lemma pd_congr (hΩ : IsOpen Ω) {f g : E n → ℂ} (h : Set.EqOn f g Ω) (i : Fin n) :
    Set.EqOn (pd i f) (pd i g) Ω := by
  intro x hx
  have h1 : f =ᶠ[𝓝 x] g := h.eventuallyEq_of_mem (hΩ.mem_nhds hx)
  simp only [pd, h1.fderiv_eq]

lemma pd_cd (hΩ : IsOpen Ω) {f : E n → ℂ} (k l : ℕ) (hkl : k + 1 ≤ l) (hf : ContDiffOn ℝ l f Ω) (i : Fin n) :
    ContDiffOn ℝ k (pd i f) Ω := by
  have h1 : ContDiffOn ℝ k (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by exact_mod_cast hkl)
  exact h1.clm_apply contDiffOn_const

lemma cd_diff (hΩ : IsOpen Ω) {f : E n → ℂ} (l : ℕ) (hl : 1 ≤ l) (hf : ContDiffOn ℝ l f Ω) {x : E n}
    (hx : x ∈ Ω) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by exact_mod_cast (by omega : l ≠ 0))

lemma pd_mul (hΩ : IsOpen Ω) {f g : E n → ℂ} (hf : ContDiffOn ℝ (1 : ℕ) f Ω) (hg : ContDiffOn ℝ (1 : ℕ) g Ω)
    (i : Fin n) :
    Set.EqOn (pd i (fun x => f x * g x)) (fun x => pd i f x * g x + f x * pd i g x) Ω := by
  intro x hx
  have h1 := (cd_diff hΩ 1 le_rfl hf hx).hasFDerivAt.mul (cd_diff hΩ 1 le_rfl hg hx).hasFDerivAt
  have h2 : fderiv ℝ (fun x => f x * g x) x = _ := h1.fderiv
  simp only [pd, h2]
  simp
  ring

lemma pd_add (hΩ : IsOpen Ω) {f g : E n → ℂ} (hf : ContDiffOn ℝ (1 : ℕ) f Ω) (hg : ContDiffOn ℝ (1 : ℕ) g Ω)
    (i : Fin n) :
    Set.EqOn (pd i (fun x => f x + g x)) (fun x => pd i f x + pd i g x) Ω := by
  intro x hx
  have h1 := (cd_diff hΩ 1 le_rfl hf hx).hasFDerivAt.add (cd_diff hΩ 1 le_rfl hg hx).hasFDerivAt
  have h2 : fderiv ℝ (fun x => f x + g x) x = _ := h1.fderiv
  simp only [pd, h2]
  simp

lemma pd_pd_eq (hΩ : IsOpen Ω) {f : E n → ℂ} (hf : ContDiffOn ℝ (2 : ℕ) f Ω) (i j : Fin n) {x : E n}
    (hx : x ∈ Ω) :
    pd i (pd j f) x = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h1 : ContDiffOn ℝ (1 : ℕ) (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (h1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have h3 := h2.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single j (1 : ℝ)) x)
  have h4 : fderiv ℝ (pd j f) x = _ := h3.fderiv
  rw [pd, h4]
  simp

lemma pd_symm (hΩ : IsOpen Ω) {f : E n → ℂ} (hf : ContDiffOn ℝ (2 : ℕ) f Ω) (i j : Fin n) :
    Set.EqOn (pd i (pd j f)) (pd j (pd i f)) Ω := by
  intro x hx
  rw [pd_pd_eq hΩ hf i j hx, pd_pd_eq hΩ hf j i hx]
  have h1 : IsSymmSndFDerivAt ℝ f x :=
    (hf.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  exact h1 _ _

lemma lap_eq (hΩ : IsOpen Ω) {f : E n → ℂ} (hf : ContDiffOn ℝ (2 : ℕ) f Ω) :
    Set.EqOn (Δ f) (fun x => ∑ i, pd i (pd i f) x) Ω := by
  intro x hx
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp only [iteratedFDeriv_two_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_pd_eq hΩ hf i i hx]
  simp

lemma pd_sum (hΩ : IsOpen Ω) {f : Fin n → E n → ℂ} (hf : ∀ j, ContDiffOn ℝ (1 : ℕ) (f j) Ω) (i : Fin n) :
    Set.EqOn (pd i (fun x => ∑ j, f j x)) (fun x => ∑ j, pd i (f j) x) Ω := by
  intro x hx
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => (cd_diff hΩ 1 le_rfl (hf j) hx).hasFDerivAt)
  have h2 : fderiv ℝ (fun x => ∑ j, f j x) x = _ := h1.fderiv
  simp only [pd, h2]
  simp

lemma bilap_eq (hΩ : IsOpen Ω) {f : E n → ℂ} (hf : ContDiffOn ℝ (4 : ℕ) f Ω) :
    Set.EqOn (Δ (Δ f)) (fun x => ∑ i, ∑ j, pd i (pd i (pd j (pd j f))) x) Ω := by
  have h1 : ∀ j, ContDiffOn ℝ (2 : ℕ) (pd j (pd j f)) Ω := fun j =>
    pd_cd hΩ 2 3 le_rfl (pd_cd hΩ 3 4 le_rfl hf j) j
  have h2 : Set.EqOn (Δ f) (fun x => ∑ i, pd i (pd i f) x) Ω :=
    lap_eq hΩ (hf.of_le (by norm_num))
  intro x hx
  have h3 : Δ f =ᶠ[𝓝 x] (fun x => ∑ i, pd i (pd i f) x) := h2.eventuallyEq_of_mem (hΩ.mem_nhds hx)
  rw [(InnerProductSpace.laplacian_congr_nhds h3).self_of_nhds]
  rw [lap_eq hΩ (ContDiffOn.sum fun j _ => h1 j) hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 := pd_sum hΩ (fun j => (h1 j).of_le (by norm_num)) i
  rw [pd_congr hΩ h4 i hx]
  exact pd_sum hΩ (fun j => pd_cd hΩ 1 2 le_rfl (h1 j) i) i hx

lemma pd2_mul (hΩ : IsOpen Ω) {f g : E n → ℂ} (hf : ContDiffOn ℝ (2 : ℕ) f Ω) (hg : ContDiffOn ℝ (2 : ℕ) g Ω)
    (i j : Fin n) :
    Set.EqOn (pd i (pd j (fun x => f x * g x)))
      (fun x => pd i (pd j f) x * g x + pd j f x * pd i g x + pd i f x * pd j g x + f x * pd i (pd j g) x) Ω := by
  have f1 : ContDiffOn ℝ (1 : ℕ) f Ω := hf.of_le (by norm_num)
  have g1 : ContDiffOn ℝ (1 : ℕ) g Ω := hg.of_le (by norm_num)
  have f2 := pd_cd hΩ 1 2 le_rfl hf j
  have g2 := pd_cd hΩ 1 2 le_rfl hg j
  intro x hx
  rw [pd_congr hΩ (pd_mul hΩ f1 g1 j) i hx, pd_add hΩ (f2.mul g1) (f1.mul g2) i hx]
  simp only
  rw [pd_mul hΩ f2 g1 i hx, pd_mul hΩ f1 g2 i hx]
  ring

lemma pd3_mul (hΩ : IsOpen Ω) {f g : E n → ℂ} (hf : ContDiffOn ℝ (3 : ℕ) f Ω) (hg : ContDiffOn ℝ (3 : ℕ) g Ω)
    (i j k : Fin n) :
    Set.EqOn (pd i (pd j (pd k (fun x => f x * g x))))
      (fun x => pd i (pd j (pd k f)) x * g x + pd j (pd k f) x * pd i g x + pd i (pd k f) x * pd j g x
        + pd k f x * pd i (pd j g) x + pd i (pd j f) x * pd k g x + pd j f x * pd i (pd k g) x
        + pd i f x * pd j (pd k g) x + f x * pd i (pd j (pd k g)) x) Ω := by
  have f1 : ContDiffOn ℝ (2 : ℕ) f Ω := hf.of_le (by norm_num)
  have g1 : ContDiffOn ℝ (2 : ℕ) g Ω := hg.of_le (by norm_num)
  have f0 : ContDiffOn ℝ (1 : ℕ) f Ω := hf.of_le (by norm_num)
  have g0 : ContDiffOn ℝ (1 : ℕ) g Ω := hg.of_le (by norm_num)
  have f2 := pd_cd hΩ 2 3 le_rfl hf k
  have g2 := pd_cd hΩ 2 3 le_rfl hg k
  have a1 := f2.mul g1
  have a2 := f1.mul g2
  intro x hx
  rw [pd_congr hΩ (pd_congr hΩ (pd_mul hΩ f0 g0 k) j) i hx,
    pd_congr hΩ (pd_add hΩ (a1.of_le (by norm_num)) (a2.of_le (by norm_num)) j) i hx,
    pd_add hΩ (pd_cd hΩ 1 2 le_rfl a1 j) (pd_cd hΩ 1 2 le_rfl a2 j) i hx]
  simp only
  rw [pd2_mul hΩ f2 g1 i j hx, pd2_mul hΩ f1 g2 i j hx]
  ring

lemma pd4_mul (hΩ : IsOpen Ω) {f g : E n → ℂ} (hf : ContDiffOn ℝ (4 : ℕ) f Ω) (hg : ContDiffOn ℝ (4 : ℕ) g Ω)
    (i j k l : Fin n) :
    Set.EqOn (pd i (pd j (pd k (pd l (fun x => f x * g x)))))
      (fun x => 
        (pd i (pd j (pd k (pd l f))) x * g x + pd j (pd k (pd l f)) x * pd i g x
          + pd i (pd k (pd l f)) x * pd j g x + pd k (pd l f) x * pd i (pd j g) x)
        + (pd i (pd j (pd l f)) x * pd k g x + pd j (pd l f) x * pd i (pd k g) x
          + pd i (pd l f) x * pd j (pd k g) x + pd l f x * pd i (pd j (pd k g)) x)
        + (pd i (pd j (pd k f)) x * pd l g x + pd j (pd k f) x * pd i (pd l g) x
          + pd i (pd k f) x * pd j (pd l g) x + pd k f x * pd i (pd j (pd l g)) x)
        + (pd i (pd j f) x * pd k (pd l g) x + pd j f x * pd i (pd k (pd l g)) x
          + pd i f x * pd j (pd k (pd l g)) x + f x * pd i (pd j (pd k (pd l g))) x)) Ω := by
  have f0 : ContDiffOn ℝ (2 : ℕ) f Ω := hf.of_le (by norm_num)
  have g0 : ContDiffOn ℝ (2 : ℕ) g Ω := hg.of_le (by norm_num)
  have f1 : ∀ k, ContDiffOn ℝ (2 : ℕ) (pd k f) Ω := fun k => pd_cd hΩ 2 4 (by norm_num) hf k
  have g1 : ∀ k, ContDiffOn ℝ (2 : ℕ) (pd k g) Ω := fun k => pd_cd hΩ 2 4 (by norm_num) hg k
  have f2 : ∀ k l, ContDiffOn ℝ (2 : ℕ) (pd k (pd l f)) Ω := fun k l =>
    pd_cd hΩ 2 3 le_rfl (pd_cd hΩ 3 4 le_rfl hf l) k
  have g2 : ∀ k l, ContDiffOn ℝ (2 : ℕ) (pd k (pd l g)) Ω := fun k l =>
    pd_cd hΩ 2 3 le_rfl (pd_cd hΩ 3 4 le_rfl hg l) k
  have a1 := (f2 k l).mul g0
  have a2 := (f1 l).mul (g1 k)
  have a3 := (f1 k).mul (g1 l)
  have a4 := f0.mul (g2 k l)
  have o : ∀ {h : E n → ℂ}, ContDiffOn ℝ (2 : ℕ) h Ω → ContDiffOn ℝ (1 : ℕ) h Ω := fun h =>
    h.of_le (by norm_num)
  have p : ∀ {h : E n → ℂ}, ContDiffOn ℝ (2 : ℕ) h Ω → ContDiffOn ℝ (1 : ℕ) (pd j h) Ω := fun h =>
    pd_cd hΩ 1 2 le_rfl h j
  have s1 := pd_add hΩ (o ((a1.add a2).add a3)) (o a4) j
  have s2 := pd_add hΩ (o (a1.add a2)) (o a3) j
  have s3 := pd_add hΩ (o a1) (o a2) j
  have t1 := pd_add hΩ (p ((a1.add a2).add a3)) (p a4) i
  have t2 := pd_add hΩ (p (a1.add a2)) (p a3) i
  have t3 := pd_add hΩ (p a1) (p a2) i
  intro x hx
  rw [pd_congr hΩ (pd_congr hΩ (pd2_mul hΩ f0 g0 k l) j) i hx]
  have e1 := (pd_congr hΩ s1 i hx).trans (t1 hx)
  have e2 := (pd_congr hΩ s2 i hx).trans (t2 hx)
  have e3 := (pd_congr hΩ s3 i hx).trans (t3 hx)
  refine e1.trans ?_
  refine (congrArg (· + _) (e2.trans (congrArg (· + _) e3))).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact pd2_mul hΩ (f2 k l) g0 i j hx
  · exact pd2_mul hΩ (f1 l) (g1 k) i j hx
  · exact pd2_mul hΩ (f1 k) (g1 l) i j hx
  · exact pd2_mul hΩ f0 (g2 k l) i j hx

end calculus

/-! Pure algebra of the coefficients. -/

section algebra
variable {n : ℕ}

lemma alg4 (p0 v0 : ℂ) (p1 v1 : Fin n → ℂ) (p2 v2 : Fin n → Fin n → ℂ) (p3 v3 : Fin n → Fin n → Fin n → ℂ)
    (p4 v4 : Fin n → Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ((p4 i i j j * v0 + p3 i j j * v1 i + p3 i j j * v1 i + p2 j j * v2 i i)
        + (p3 i i j * v1 j + p2 i j * v2 i j + p2 i j * v2 i j + p1 j * v3 i i j)
        + (p3 i i j * v1 j + p2 i j * v2 i j + p2 i j * v2 i j + p1 j * v3 i i j)
        + (p2 i i * v2 j j + p1 i * v3 i j j + p1 i * v3 i j j + p0 * v4 i i j j))) =
      p0 * (∑ i, ∑ j, v4 i i j j)
        + ∑ i, ∑ j, ∑ k, (2 * p1 i * (if j = k then 1 else 0) + 2 * p1 k * (if i = j then 1 else 0)) * v3 i j k
        + ∑ i, ∑ j, ((if i = j then 1 else 0) * (2 * ∑ k, p2 k k) + 4 * p2 i j) * v2 i j
        + ∑ i, (∑ k, (2 * p3 k k i + 2 * p3 i k k)) * v1 i
        + (∑ i, ∑ j, p4 i i j j) * v0 := by
  have h1 : ∑ i, ∑ j, ∑ k, (2 * p1 i * (if j = k then 1 else 0) + 2 * p1 k * (if i = j then 1 else 0)) * v3 i j k
      = ∑ i, ∑ j, (2 * p1 i * v3 i j j + 2 * p1 j * v3 i i j) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      simp
  have h2 : ∑ i, ∑ j, ((if i = j then 1 else 0) * (2 * ∑ k, p2 k k) + 4 * p2 i j) * v2 i j
      = ∑ i, ∑ j, (p2 i i * v2 j j + p2 j j * v2 i i + 4 * p2 i j * v2 i j) := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have e1 : ∑ i, ∑ j, p2 i i * v2 j j = (∑ k, p2 k k) * ∑ i, v2 i i := by
      rw [Finset.sum_mul_sum]
    have e2 : ∑ i, ∑ j, p2 j j * v2 i i = (∑ k, p2 k k) * ∑ i, v2 i i := by
      rw [Finset.sum_comm, Finset.sum_mul_sum]
    rw [e1, e2, ← Finset.mul_sum]
    ring
  have h3 : ∑ i, (∑ k, (2 * p3 k k i + 2 * p3 i k k)) * v1 i
      = ∑ i, ∑ j, (2 * p3 i i j * v1 j + 2 * p3 i j j * v1 i) := by
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
  rw [h1, h2, h3]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma sum_rot (f : Fin n → Fin n → Fin n → ℂ) : ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ j, ∑ k, f k i j := by
  have h : ∑ i, ∑ j, ∑ k, f k i j = ∑ i, ∑ k, ∑ j, f k i j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h, Finset.sum_comm]

lemma alg3 (a : Fin n → Fin n → Fin n → ℂ) (p0 v0 : ℂ) (p1 v1 : Fin n → ℂ) (p2 v2 : Fin n → Fin n → ℂ)
    (p3 v3 : Fin n → Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, ∑ k, a i j k * (p3 i j k * v0 + p2 j k * v1 i + p2 i k * v1 j
        + p1 k * v2 i j + p2 i j * v1 k + p1 j * v2 i k + p1 i * v2 j k + p0 * v3 i j k)) =
      p0 * (∑ i, ∑ j, ∑ k, a i j k * v3 i j k)
        + ∑ i, ∑ j, (∑ k, p1 k * (a k i j + a i k j + a i j k)) * v2 i j
        + ∑ i, (∑ j, ∑ k, p2 j k * (a i j k + a j i k + a j k i)) * v1 i
        + (∑ i, ∑ j, ∑ k, a i j k * p3 i j k) * v0 := by
  have h1 : ∑ i, ∑ j, (∑ k, p1 k * (a k i j + a i k j + a i j k)) * v2 i j
      = ∑ i, ∑ j, ∑ k, a i j k * (p1 k * v2 i j + p1 j * v2 i k + p1 i * v2 j k) := by
    simp only [Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, ∑ k, p1 k * a k i j * v2 i j = ∑ i, ∑ j, ∑ k, a i j k * (p1 i * v2 j k) := by
      rw [sum_rot (fun i j k => a i j k * (p1 i * v2 j k))]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have e2 : ∑ i, ∑ j, ∑ k, p1 k * a i k j * v2 i j = ∑ i, ∑ j, ∑ k, a i j k * (p1 j * v2 i k) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have e3 : ∑ i, ∑ j, ∑ k, p1 k * a i j k * v2 i j = ∑ i, ∑ j, ∑ k, a i j k * (p1 k * v2 i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1, e2, e3]
    abel
  have h2 : ∑ i, (∑ j, ∑ k, p2 j k * (a i j k + a j i k + a j k i)) * v1 i
      = ∑ i, ∑ j, ∑ k, a i j k * (p2 j k * v1 i + p2 i k * v1 j + p2 i j * v1 k) := by
    simp only [Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, ∑ k, p2 j k * a i j k * v1 i = ∑ i, ∑ j, ∑ k, a i j k * (p2 j k * v1 i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have e2 : ∑ i, ∑ j, ∑ k, p2 j k * a j i k * v1 i = ∑ i, ∑ j, ∑ k, a i j k * (p2 i k * v1 j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    have e3 : ∑ i, ∑ j, ∑ k, p2 j k * a j k i * v1 i = ∑ i, ∑ j, ∑ k, a i j k * (p2 i j * v1 k) := by
      rw [sum_rot (fun i j k => p2 j k * a j k i * v1 i)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [e1, e2, e3]
  rw [h1, h2]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma alg2 (a : Fin n → Fin n → ℂ) (p0 v0 : ℂ) (p1 v1 : Fin n → ℂ) (p2 v2 : Fin n → Fin n → ℂ) :
    (∑ i, ∑ j, a i j * (p2 i j * v0 + p1 j * v1 i + p1 i * v1 j + p0 * v2 i j)) =
      p0 * (∑ i, ∑ j, a i j * v2 i j)
        + ∑ i, (∑ j, p1 j * (a i j + a j i)) * v1 i
        + (∑ i, ∑ j, a i j * p2 i j) * v0 := by
  have h1 : ∑ i, (∑ j, p1 j * (a i j + a j i)) * v1 i = ∑ i, ∑ j, a i j * (p1 j * v1 i + p1 i * v1 j) := by
    simp only [Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
    have e1 : ∑ i, ∑ j, p1 j * a i j * v1 i = ∑ i, ∑ j, a i j * (p1 j * v1 i) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have e2 : ∑ i, ∑ j, p1 j * a j i * v1 i = ∑ i, ∑ j, a i j * (p1 i * v1 j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, e2]
  rw [h1]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma alg1 (a : Fin n → ℂ) (p0 v0 : ℂ) (p1 v1 : Fin n → ℂ) :
    (∑ i, a i * (p1 i * v0 + p0 * v1 i)) = p0 * (∑ i, a i * v1 i) + (∑ i, a i * p1 i) * v0 := by
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- symmetrization of a 3-tensor -/
noncomputable def sym3 (a : Fin n → Fin n → Fin n → ℂ) (i j k : Fin n) : ℂ :=
  (a i j k + a i k j + a j i k + a j k i + a k i j + a k j i) / 6

/-- symmetrization of a 2-tensor -/
noncomputable def sym2 (a : Fin n → Fin n → ℂ) (i j : Fin n) : ℂ := (a i j + a j i) / 2

lemma sum_sym3 (a v : Fin n → Fin n → Fin n → ℂ) (h1 : ∀ i j k, v i j k = v j i k)
    (h2 : ∀ i j k, v i j k = v i k j) :
    ∑ i, ∑ j, ∑ k, sym3 a i j k * v i j k = ∑ i, ∑ j, ∑ k, a i j k * v i j k := by
  have s1 : ∀ b : Fin n → Fin n → Fin n → ℂ,
      ∑ i, ∑ j, ∑ k, b j i k * v i j k = ∑ i, ∑ j, ∑ k, b i j k * v i j k := by
    intro b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h1]
  have s2 : ∀ b : Fin n → Fin n → Fin n → ℂ,
      ∑ i, ∑ j, ∑ k, b i k j * v i j k = ∑ i, ∑ j, ∑ k, b i j k * v i j k := by
    intro b
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h2]
  have e : ∀ i j k, sym3 a i j k * v i j k = (1 / 6) * (a i j k * v i j k) + (1 / 6) * (a i k j * v i j k)
      + (1 / 6) * (a j i k * v i j k) + (1 / 6) * (a j k i * v i j k) + (1 / 6) * (a k i j * v i j k)
      + (1 / 6) * (a k j i * v i j k) := by
    intro i j k
    rw [sym3]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [s2 a, s1 a, s1 (fun i j k => a i k j), s2 (fun i j k => a j i k), s1 (fun i j k => a k i j),
    s2 (fun i j k => a j i k), s1 a]
  have e5 : ∑ i, ∑ j, ∑ k, a i k j * v i j k = ∑ i, ∑ j, ∑ k, a i j k * v i j k := s2 a
  rw [e5]
  ring

lemma sum_sym2 (a v : Fin n → Fin n → ℂ) (h1 : ∀ i j, v i j = v j i) :
    ∑ i, ∑ j, sym2 a i j * v i j = ∑ i, ∑ j, a i j * v i j := by
  have s1 : ∑ i, ∑ j, a j i * v i j = ∑ i, ∑ j, a i j * v i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h1]
  have e : ∀ i j, sym2 a i j * v i j = (1 / 2) * (a i j * v i j) + (1 / 2) * (a j i * v i j) := by
    intro i j
    rw [sym2]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [s1]
  ring

end algebra

/-! The gauge transformed coefficients. -/

section gauge
variable {n : ℕ} {Ω : Set (E n)}

/-- the coefficients of `ψ⁻¹ L ψ`; `s` is `ψ⁻¹` -/
noncomputable def gaugeT (A : Perturbation n) (ψ s : E n → ℂ) : Perturbation n where
  A3 x := sym3 (fun i j k => A.A3 x i j k + s x * Complex.I ^ 3 *
    (2 * pd i ψ x * (if j = k then 1 else 0) + 2 * pd k ψ x * (if i = j then 1 else 0)))
  A2 x := sym2 (fun i j => A.A2 x i j + s x * Complex.I ^ 2 *
    (((if i = j then 1 else 0) * (2 * ∑ k, pd k (pd k ψ) x) + 4 * pd i (pd j ψ) x)
      + (1 / Complex.I) ^ 3 * ∑ k, pd k ψ x * (A.A3 x k i j + A.A3 x i k j + A.A3 x i j k)))
  A1 x i := A.A1 x i + s x * Complex.I *
    ((∑ k, (2 * pd k (pd k (pd i ψ)) x + 2 * pd i (pd k (pd k ψ)) x))
      + (1 / Complex.I) ^ 3 * (∑ j, ∑ k, pd j (pd k ψ) x * (A.A3 x i j k + A.A3 x j i k + A.A3 x j k i))
      + (1 / Complex.I) ^ 2 * (∑ j, pd j ψ x * (A.A2 x i j + A.A2 x j i)))
  q x := A.q x + s x *
    ((∑ i, ∑ j, pd i (pd i (pd j (pd j ψ))) x)
      + (1 / Complex.I) ^ 3 * (∑ i, ∑ j, ∑ k, A.A3 x i j k * pd i (pd j (pd k ψ)) x)
      + (1 / Complex.I) ^ 2 * (∑ i, ∑ j, A.A2 x i j * pd i (pd j ψ) x)
      + (1 / Complex.I) * (∑ i, A.A1 x i * pd i ψ x))

lemma Iinv (m : ℕ) : Complex.I ^ m * (1 / Complex.I) ^ m = 1 := by
  rw [← mul_pow]; simp

lemma Iinv' (_ : ℕ) : Complex.I * (1 / Complex.I) = 1 := by simp

lemma final_alg (p v s c1 c2 c3 d1 d2 d3 V4 V3 V2 V1 T43 T42 T41 T40 T32 T31 T30 T21 T20 T10 q : ℂ)
    (hs : s * p = 1) (h1 : d1 * c1 = 1) (h2 : d2 * c2 = 1) (h3 : d3 * c3 = 1) :
    (p * V4 + T43 + T42 + T41 + T40 * v) + c3 * (p * V3 + T32 + T31 + T30 * v) + c2 * (p * V2 + T21 + T20 * v)
      + c1 * (p * V1 + T10 * v) + q * (p * v) =
    p * (V4 + c3 * (V3 + s * d3 * T43) + c2 * (V2 + s * d2 * (T42 + c3 * T32))
      + c1 * (V1 + s * d1 * (T41 + c3 * T31 + c2 * T21)) + (q + s * (T40 + c3 * T30 + c2 * T20 + c1 * T10)) * v) := by
  linear_combination (-(T43 * (d3 * c3)) - (T42 + c3 * T32) * (d2 * c2) - (T41 + c3 * T31 + c2 * T21) * (d1 * c1)
      - (T40 + c3 * T30 + c2 * T20 + c1 * T10) * v) * hs - T43 * h3 - (T42 + c3 * T32) * h2
      - (T41 + c3 * T31 + c2 * T21) * h1

lemma conj_eq (hΩ : IsOpen Ω) (A : Perturbation n) {ψ s : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hs : ∀ x, s x * ψ x = 1) {v : E n → ℂ} (hv : ContDiffOn ℝ (4 : ℕ) v Ω) {x : E n} (hx : x ∈ Ω) :
    L A (fun y => ψ y * v y) x = ψ x * L (gaugeT A ψ s) v x := by
  have hψ' : ∀ m : ℕ, ContDiffOn ℝ m ψ Ω := fun m => (hψ.of_le (by exact_mod_cast le_top)).contDiffOn
  have v1 : ContDiffOn ℝ (1 : ℕ) v Ω := hv.of_le (by norm_num)
  have v2 : ContDiffOn ℝ (2 : ℕ) v Ω := hv.of_le (by norm_num)
  have v3 : ContDiffOn ℝ (3 : ℕ) v Ω := hv.of_le (by norm_num)
  have hpv : ContDiffOn ℝ (4 : ℕ) (fun y => ψ y * v y) Ω := (hψ' 4).mul hv
  have y2 : ∀ i j, pd i (pd j v) x = pd j (pd i v) x := fun i j => pd_symm hΩ v2 i j hx
  have y3a : ∀ i j k, pd i (pd j (pd k v)) x = pd j (pd i (pd k v)) x := fun i j k =>
    pd_symm hΩ (pd_cd hΩ 2 3 le_rfl v3 k) i j hx
  have y3b : ∀ i j k, pd i (pd j (pd k v)) x = pd i (pd k (pd j v)) x := fun i j k =>
    pd_congr hΩ (pd_symm hΩ v2 j k) i hx
  have B1 : Δ (Δ (fun y => ψ y * v y)) x = _ :=
    (bilap_eq hΩ hpv hx).trans ((Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      pd4_mul hΩ (hψ' 4) hv i i j j hx).trans
      (alg4 (ψ x) (v x) (fun i => pd i ψ x) (fun i => pd i v x) (fun i j => pd i (pd j ψ) x)
        (fun i j => pd i (pd j v) x) (fun i j k => pd i (pd j (pd k ψ)) x) (fun i j k => pd i (pd j (pd k v)) x)
        (fun i j k l => pd i (pd j (pd k (pd l ψ))) x) (fun i j k l => pd i (pd j (pd k (pd l v))) x)))
  have B2 : ∑ i, ∑ j, ∑ k, A.A3 x i j k * pd i (pd j (pd k (fun y => ψ y * v y))) x = _ :=
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      congrArg (A.A3 x i j k * ·) (pd3_mul hΩ (hψ' 3) v3 i j k hx)).trans
      (alg3 (A.A3 x) (ψ x) (v x) (fun i => pd i ψ x) (fun i => pd i v x) (fun i j => pd i (pd j ψ) x)
        (fun i j => pd i (pd j v) x) (fun i j k => pd i (pd j (pd k ψ)) x) (fun i j k => pd i (pd j (pd k v)) x))
  have B3 : ∑ i, ∑ j, A.A2 x i j * pd i (pd j (fun y => ψ y * v y)) x = _ :=
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (A.A2 x i j * ·) (pd2_mul hΩ (hψ' 2) v2 i j hx)).trans
      (alg2 (A.A2 x) (ψ x) (v x) (fun i => pd i ψ x) (fun i => pd i v x) (fun i j => pd i (pd j ψ) x)
        (fun i j => pd i (pd j v) x))
  have B4 : ∑ i, A.A1 x i * pd i (fun y => ψ y * v y) x = _ :=
    (Finset.sum_congr rfl fun i _ => congrArg (A.A1 x i * ·) (pd_mul hΩ (hψ' 1) v1 i hx)).trans
      (alg1 (A.A1 x) (ψ x) (v x) (fun i => pd i ψ x) (fun i => pd i v x))
  have C3 : ∑ i, ∑ j, ∑ k, (gaugeT A ψ s).A3 x i j k * pd i (pd j (pd k v)) x = _ :=
    sum_sym3 _ (fun i j k => pd i (pd j (pd k v)) x) y3a y3b
  have C2 : ∑ i, ∑ j, (gaugeT A ψ s).A2 x i j * pd i (pd j v) x = _ :=
    sum_sym2 _ (fun i j => pd i (pd j v) x) y2
  have F3 : ∀ (a b : Fin n → Fin n → Fin n → ℂ) (c : ℂ), ∑ i, ∑ j, ∑ k, a i j k * (c * b i j k)
      = c * ∑ i, ∑ j, ∑ k, a i j k * b i j k := by
    intro a b c
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have F2 : ∀ (a b : Fin n → Fin n → ℂ) (c : ℂ), ∑ i, ∑ j, a i j * (c * b i j)
      = c * ∑ i, ∑ j, a i j * b i j := by
    intro a b c
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have F1 : ∀ (a b : Fin n → ℂ) (c : ℂ), ∑ i, a i * (c * b i) = c * ∑ i, a i * b i := by
    intro a b c
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have G3 : ∀ (a b w : Fin n → Fin n → Fin n → ℂ) (c : ℂ), ∑ i, ∑ j, ∑ k, (a i j k + c * b i j k) * w i j k
      = ∑ i, ∑ j, ∑ k, a i j k * w i j k + c * ∑ i, ∑ j, ∑ k, b i j k * w i j k := by
    intro a b w c
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have G2 : ∀ (a b d w : Fin n → Fin n → ℂ) (c e : ℂ), ∑ i, ∑ j, (a i j + c * (b i j + e * d i j)) * w i j
      = ∑ i, ∑ j, a i j * w i j + c * ((∑ i, ∑ j, b i j * w i j) + e * ∑ i, ∑ j, d i j * w i j) := by
    intro a b d w c e
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have G1 : ∀ (a b d f w : Fin n → ℂ) (c e g : ℂ), ∑ i, (a i + c * (b i + e * d i + g * f i)) * w i
      = ∑ i, a i * w i + c * ((∑ i, b i * w i) + e * (∑ i, d i * w i) + g * ∑ i, f i * w i) := by
    intro a b d f w c e g
    simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [G3] at C3
  rw [G2] at C2
  have C1 : ∑ i, (gaugeT A ψ s).A1 x i * pd i v x = _ := G1 (A.A1 x) _ _ _ (fun i => pd i v x) _ _ _
  rw [L, L, F3, F2, F1, F3, F2, F1, B1, B2, B3, B4, C3, C2, C1, bilap_eq hΩ hv hx]
  exact final_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hs x) (Iinv' 1) (Iinv 2) (Iinv 3)

end gauge

/-! Function classes, boundary data and the coefficients of the transformed operator. -/

section classes
variable {n : ℕ} {Ω : Set (E n)}

/-- all iterated derivatives up to order `k` are Hölder on `Ω` -/
def Hk (α : ℝ≥0) (Ω : Set (E n)) : ℕ → (E n → ℂ) → Prop
  | 0, f => Hol α Ω f
  | k + 1, f => Hol α Ω f ∧ ∀ i, Hk α Ω k (pd i f)

lemma Hk_hol {α : ℝ≥0} : ∀ (k : ℕ) {f : E n → ℂ}, Hk α Ω k f → Hol α Ω f
  | 0, _, h => h
  | _ + 1, _, h => h.1

lemma Hk_pred {α : ℝ≥0} : ∀ (k : ℕ) {f : E n → ℂ}, Hk α Ω (k + 1) f → Hk α Ω k f
  | 0, _, h => h.1
  | k + 1, _, h => ⟨h.1, fun i => Hk_pred k (h.2 i)⟩

lemma Hk_congr (hΩ : IsOpen Ω) {α : ℝ≥0} : ∀ (k : ℕ) {f g : E n → ℂ}, Hk α Ω k f → Set.EqOn g f Ω → Hk α Ω k g
  | 0, _, _, h, e => hol_congr h e
  | k + 1, _, _, h, e => ⟨hol_congr h.1 e, fun i => Hk_congr hΩ k (h.2 i) (pd_congr hΩ e i)⟩

lemma Hk_add (hΩ : IsOpen Ω) {α : ℝ≥0} : ∀ (k : ℕ) {f g : E n → ℂ}, ContDiffOn ℝ (k : ℕ) f Ω →
    ContDiffOn ℝ (k : ℕ) g Ω → Hk α Ω k f → Hk α Ω k g → Hk α Ω k (fun x => f x + g x)
  | 0, _, _, _, _, hf, hg => hol_add hf hg
  | k + 1, _, _, cf, cg, hf, hg => ⟨hol_add hf.1 hg.1, fun i =>
      Hk_congr hΩ k (Hk_add hΩ k (pd_cd hΩ k (k + 1) le_rfl cf i) (pd_cd hΩ k (k + 1) le_rfl cg i) (hf.2 i) (hg.2 i))
        (pd_add hΩ (cf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
          (cg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))) i)⟩

lemma Hk_mul (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {α : ℝ≥0} : ∀ (k : ℕ) {f g : E n → ℂ},
    ContDiffOn ℝ (k : ℕ) f Ω → ContDiffOn ℝ (k : ℕ) g Ω → Hk α Ω k f → Hk α Ω k g → Hk α Ω k (fun x => f x * g x)
  | 0, _, _, _, _, hf, hg => hol_mul hb hf hg
  | k + 1, f, g, cf, cg, hf, hg => ⟨hol_mul hb hf.1 hg.1, fun i => by
      have cf' : ContDiffOn ℝ (k : ℕ) f Ω := cf.of_le (by exact_mod_cast Nat.le_succ k)
      have cg' : ContDiffOn ℝ (k : ℕ) g Ω := cg.of_le (by exact_mod_cast Nat.le_succ k)
      have df := pd_cd hΩ k (k + 1) le_rfl cf i
      have dg := pd_cd hΩ k (k + 1) le_rfl cg i
      exact Hk_congr hΩ k (Hk_add hΩ k (df.mul cg') (cf'.mul dg)
        (Hk_mul hΩ hb k df cg' (hf.2 i) (Hk_pred k hg)) (Hk_mul hΩ hb k cf' dg (Hk_pred k hf) (hg.2 i)))
        (pd_mul hΩ (cf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)))
          (cg.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))) i)⟩

lemma pd_smooth {f : E n → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (pd i f) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

lemma Hk_smooth (hb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα : α ≤ 1) : ∀ (k : ℕ) {f : E n → ℂ},
    ContDiff ℝ ∞ f → Hk α Ω k f
  | 0, _, hf => hol_of_contDiff hα hb hf
  | k + 1, _, hf => ⟨hol_of_contDiff hα hb hf, fun i => Hk_smooth hb hα k (pd_smooth hf i)⟩

lemma c4_iff {α : ℝ≥0} {u : E n → ℂ} : IsC4Holder Ω α u ↔ ContDiffOn ℝ 4 u (closure Ω) ∧ Hk α Ω 4 u := by
  constructor
  · rintro ⟨h, h0, h1, h2, h3, h4⟩
    exact ⟨h, h0, fun i => ⟨h1 i, fun j => ⟨h2 j i, fun k => ⟨h3 k j i, fun l => h4 l k j i⟩⟩⟩⟩
  · rintro ⟨h, h0⟩
    exact ⟨h, h0.1, fun i => (h0.2 i).1, fun i j => ((h0.2 j).2 i).1, fun i j k => (((h0.2 k).2 j).2 i).1,
      fun i j k l => (((h0.2 l).2 k).2 j).2 i⟩

lemma c4_mul (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα : α ≤ 1) {ψ u : E n → ℂ}
    (hψ : ContDiff ℝ ∞ ψ) (hu : IsC4Holder Ω α u) : IsC4Holder Ω α (fun x => ψ x * u x) := by
  rw [c4_iff] at hu ⊢
  have h4' : ∀ m : ℕ, ContDiff ℝ m ψ := fun m => hψ.of_le (by exact_mod_cast le_top)
  have h4 : ContDiff ℝ (4 : ℕ) ψ := h4' 4
  exact ⟨(ContDiff.contDiffOn h4).mul hu.1,
    Hk_mul hΩ hb 4 h4.contDiffOn (hu.1.mono subset_closure) (Hk_smooth hb hα 4 hψ) hu.2⟩

lemma nd_mul (ν : E n → E n) (k : ℕ) {χ u : E n → ℂ} {x : E n} (h : ∀ᶠ y in 𝓝 x, χ y = 1) :
    normalDeriv Ω ν k (fun y => χ y * u y) x = normalDeriv Ω ν k u x := by
  have h1 : (fun y => χ y * u y) =ᶠ[𝓝 x] u := by
    filter_upwards [h] with y hy
    rw [hy, one_mul]
  have h2 := (h1.filter_mono (nhdsWithin_le_nhds (s := closure Ω))).iteratedFDerivWithin_eq (𝕜 := ℝ) h1.self_of_nhds k
  rw [normalDeriv, normalDeriv, h2]

/-- symmetry of the symmetrization -/
lemma sym3_symm (a : Fin n → Fin n → Fin n → ℂ) (i j k : Fin n) :
    sym3 a i j k = sym3 a j i k ∧ sym3 a i j k = sym3 a i k j := by
  constructor <;> · simp only [sym3]; ring

lemma sym2_symm (a : Fin n → Fin n → ℂ) (i j : Fin n) : sym2 a i j = sym2 a j i := by
  simp only [sym2]; ring

lemma sym3_self {a : Fin n → Fin n → Fin n → ℂ} (h : ∀ i j k, a i j k = a j i k ∧ a i j k = a i k j) :
    sym3 a = a := by
  funext i j k
  have h1 := (h i j k).1
  have h2 := (h i j k).2
  have h3 : a j k i = a j i k := ((h j i k).2).symm
  have h4 : a k i j = a i k j := ((h i k j).1).symm
  have h5 : a k j i = a k i j := ((h k i j).2).symm
  simp only [sym3]
  rw [h5, h4, h3, ← h1, ← h2]
  ring

lemma sym2_self {a : Fin n → Fin n → ℂ} (h : ∀ i j, a i j = a j i) : sym2 a = a := by
  funext i j
  simp only [sym2]
  rw [← h i j]
  ring

lemma hol_sym3 {α : ℝ≥0} {s : Set (E n)} (hs : Bornology.IsBounded s) {a : E n → Fin n → Fin n → Fin n → ℂ}
    (h : ∀ i j k, Hol α s (fun x => a x i j k)) (i j k : Fin n) : Hol α s (fun x => sym3 (a x) i j k) := by
  have h1 := hol_mul hs (hol_add (hol_add (hol_add (hol_add (hol_add (h i j k) (h i k j)) (h j i k)) (h j k i))
    (h k i j)) (h k j i)) (hol_const (α := α) (s := s) (1 / 6))
  refine hol_congr h1 fun x _ => ?_
  simp only [sym3]
  ring

lemma hol_sym2 {α : ℝ≥0} {s : Set (E n)} (hs : Bornology.IsBounded s) {a : E n → Fin n → Fin n → ℂ}
    (h : ∀ i j, Hol α s (fun x => a x i j)) (i j : Fin n) : Hol α s (fun x => sym2 (a x) i j) := by
  have h1 := hol_mul hs (hol_add (h i j) (h j i)) (hol_const (α := α) (s := s) (1 / 2))
  refine hol_congr h1 fun x _ => ?_
  simp only [sym2]
  ring

lemma gauge_adm (hb : Bornology.IsBounded Ω) {α : ℝ≥0} (hα : α ≤ 1) {A : Perturbation n} (hA : Admissible Ω α A)
    {ψ s : E n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hs : ContDiff ℝ ∞ s) : Admissible Ω α (gaugeT A ψ s) := by
  obtain ⟨_, _, h3, h2, h1, h0⟩ := hA
  have hb' : Bornology.IsBounded (closure Ω) := hb.closure
  have S : ∀ {f : E n → ℂ}, ContDiff ℝ ∞ f → Hol α (closure Ω) f := fun hf => hol_of_contDiff hα hb' hf
  have M : ∀ {f g : E n → ℂ}, Hol α (closure Ω) f → Hol α (closure Ω) g → Hol α (closure Ω) (fun x => f x * g x) :=
    fun hf hg => hol_mul hb' hf hg
  have K : ∀ c : ℂ, Hol α (closure Ω) (fun _ => c) := fun c => hol_const c
  have p1 : ∀ i, Hol α (closure Ω) (pd i ψ) := fun i => S (pd_smooth hψ i)
  have p2 : ∀ i j, Hol α (closure Ω) (pd i (pd j ψ)) := fun i j => S (pd_smooth (pd_smooth hψ j) i)
  have p3 : ∀ i j k, Hol α (closure Ω) (pd i (pd j (pd k ψ))) := fun i j k =>
    S (pd_smooth (pd_smooth (pd_smooth hψ k) j) i)
  have p4 : ∀ i j k l, Hol α (closure Ω) (pd i (pd j (pd k (pd l ψ)))) := fun i j k l =>
    S (pd_smooth (pd_smooth (pd_smooth (pd_smooth hψ l) k) j) i)
  have e3 : ∀ x, ∃ a, (gaugeT A ψ s).A3 x = sym3 a := fun x => ⟨_, rfl⟩
  have e2 : ∀ x, ∃ a, (gaugeT A ψ s).A2 x = sym2 a := fun x => ⟨_, rfl⟩
  refine ⟨fun x i j k => ?_, fun x i j => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := e3 x
    rw [ha]
    exact sym3_symm a i j k
  · obtain ⟨a, ha⟩ := e2 x
    rw [ha]
    exact sym2_symm a i j
  · intro i j k
    simp only [gaugeT]
    refine hol_sym3 hb' (a := fun x i j k => A.A3 x i j k + s x * Complex.I ^ 3 *
      (2 * pd i ψ x * (if j = k then 1 else 0) + 2 * pd k ψ x * (if i = j then 1 else 0))) (fun i j k => ?_) i j k
    refine hol_add (h3 i j k) ?_
    refine M (M (S hs) (K _)) ?_
    refine hol_add ?_ ?_
    · exact M (M (K _) (p1 i)) (K _)
    · exact M (M (K _) (p1 k)) (K _)
  · intro i j
    simp only [gaugeT]
    refine hol_sym2 hb' (a := fun x i j => A.A2 x i j + s x * Complex.I ^ 2 *
      (((if i = j then 1 else 0) * (2 * ∑ k, pd k (pd k ψ) x) + 4 * pd i (pd j ψ) x)
      + (1 / Complex.I) ^ 3 * ∑ k, pd k ψ x * (A.A3 x k i j + A.A3 x i k j + A.A3 x i j k))) (fun i j => ?_) i j
    refine hol_add (h2 i j) ?_
    refine M (M (S hs) (K _)) ?_
    refine hol_add (hol_add ?_ ?_) ?_
    · refine M (K _) (M (K _) ?_)
      exact hol_sum _ fun k => p2 k k
    · exact M (K _) (p2 i j)
    · refine M (K _) ?_
      refine hol_sum _ fun k => ?_
      refine M (p1 k) ?_
      exact hol_add (hol_add (h3 k i j) (h3 i k j)) (h3 i j k)
  · intro i
    simp only [gaugeT]
    refine hol_add (h1 i) ?_
    refine M (M (S hs) (K _)) ?_
    refine hol_add (hol_add ?_ ?_) ?_
    · refine hol_sum _ fun k => ?_
      refine hol_add ?_ ?_
      · exact M (K _) (p3 k k i)
      · exact M (K _) (p3 i k k)
    · refine M (K _) ?_
      refine hol_sum _ fun j => ?_
      refine hol_sum _ fun k => ?_
      refine M (p2 j k) ?_
      exact hol_add (hol_add (h3 i j k) (h3 j i k)) (h3 j k i)
    · refine M (K _) ?_
      refine hol_sum _ fun j => ?_
      refine M (p1 j) ?_
      exact hol_add (h2 i j) (h2 j i)
  · simp only [gaugeT]
    refine hol_add h0 ?_
    refine M (S hs) ?_
    refine hol_add (hol_add (hol_add ?_ ?_) ?_) ?_
    · refine hol_sum _ fun i => ?_
      refine hol_sum _ fun j => ?_
      exact p4 i i j j
    · refine M (K _) ?_
      refine hol_sum _ fun i => ?_
      refine hol_sum _ fun j => ?_
      refine hol_sum _ fun k => ?_
      exact M (h3 i j k) (p3 i j k)
    · refine M (K _) ?_
      refine hol_sum _ fun i => ?_
      refine hol_sum _ fun j => ?_
      exact M (h2 i j) (p2 i j)
    · refine M (K _) ?_
      refine hol_sum _ fun i => ?_
      exact M (h1 i) (p1 i)

lemma pd_ev {f : E n → ℂ} {c : ℂ} {x : E n} (h : ∀ᶠ y in 𝓝 x, f y = c) (i : Fin n) :
    ∀ᶠ y in 𝓝 x, pd i f y = 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  have h1 : f =ᶠ[𝓝 y] fun _ => c := hy
  simp [pd, h1.fderiv_eq]

lemma gauge_bdry {α : ℝ≥0} {A : Perturbation n} (hA : Admissible Ω α A) {ψ s : E n → ℂ} {x : E n}
    (h : ∀ᶠ y in 𝓝 x, ψ y = 1) :
    (gaugeT A ψ s).A3 x = A.A3 x ∧ (gaugeT A ψ s).A2 x = A.A2 x ∧ (gaugeT A ψ s).A1 x = A.A1 x ∧
      (gaugeT A ψ s).q x = A.q x := by
  have p1 : ∀ i, pd i ψ x = 0 := fun i => (pd_ev h i).self_of_nhds
  have p2 : ∀ i j, pd i (pd j ψ) x = 0 := fun i j => (pd_ev (pd_ev h j) i).self_of_nhds
  have p3 : ∀ i j k, pd i (pd j (pd k ψ)) x = 0 := fun i j k => (pd_ev (pd_ev (pd_ev h k) j) i).self_of_nhds
  have p4 : ∀ i j k l, pd i (pd j (pd k (pd l ψ))) x = 0 := fun i j k l =>
    (pd_ev (pd_ev (pd_ev (pd_ev h l) k) j) i).self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gaugeT, p1, mul_zero, zero_mul, add_zero]
    exact sym3_self (hA.1 x)
  · simp only [gaugeT, p1, p2, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    exact sym2_self (hA.2.1 x)
  · funext i
    simp [gaugeT, p1, p2, p3]
  · simp [gaugeT, p1, p2, p3, p4]

lemma dn_sub {ν : E n → E n} {α : ℝ≥0} {A B : Perturbation n} {χ : E n → ℂ}
    (hχ : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, χ y = 1)
    (h : ∀ u, IsSolution Ω α A u → IsSolution Ω α B (fun y => χ y * u y)) :
    dirichletToNeumann Ω ν α A ⊆ dirichletToNeumann Ω ν α B := by
  rintro d ⟨u, hu, rfl⟩
  refine ⟨_, h u hu, ?_⟩
  have e0 : ∀ x : frontier Ω, χ x * u x = u x := fun x => by rw [(hχ x x.2).self_of_nhds, one_mul]
  have e : ∀ (k : ℕ) (x : frontier Ω), normalDeriv Ω ν k (fun y => χ y * u y) x = normalDeriv Ω ν k u x :=
    fun k x => nd_mul ν k (hχ x x.2)
  simp only [e0, e]

lemma uniq_of {ν : E n → E n} {α : ℝ≥0} {A B : Perturbation n} {χ : E n → ℂ} (hne : ∀ x, χ x ≠ 0)
    (hχ : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, χ y = 1)
    (h : ∀ u, IsSolution Ω α A u → IsSolution Ω α B (fun y => χ y * u y)) (hB : DirichletUnique Ω ν α B) :
    DirichletUnique Ω ν α A := by
  intro u hu h0 h1 x hx
  have h2 := hB _ (h u hu) (fun y hy => by simp [h0 y hy])
    (fun y hy => by rw [nd_mul ν 1 (hχ y hy)]; exact h1 y hy) x hx
  exact (mul_eq_zero.1 h2).resolve_left (hne x)

end classes

lemma exists_gauge {n : ℕ} (hn : 3 ≤ n) {Ω : Set (E n)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ ψ s : E n → ℂ, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ s ∧ (∀ x, s x * ψ x = 1) ∧
      (∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, ψ y = 1) ∧ ∃ x ∈ Ω, ∃ i, pd i ψ x ≠ 0 := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x0 hx0
  let b : ContDiffBump x0 := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub : Metric.closedBall x0 (r / 2) ⊆ Ω := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hbc : ContDiff ℝ ∞ (fun x => 1 + b x) := contDiff_const.add b.contDiff
  have hpos : ∀ x, 0 < 1 + b x := fun x => by have := b.nonneg (x := x); linarith
  have hev : ∀ x, x ∉ Ω → ∀ᶠ y in 𝓝 x, ((1 + b y : ℝ) : ℂ) = 1 := by
    intro x hx
    have h1 : x ∈ (Metric.closedBall x0 (r / 2))ᶜ := fun h => hx (hsub h)
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with y hy
    have h2 : b y = 0 := b.zero_of_le_dist (by
      have : ¬ dist y x0 ≤ r / 2 := hy
      exact (not_le.1 this).le)
    simp [h2]
  refine ⟨fun x => ((1 + b x : ℝ) : ℂ), fun x => (((1 + b x)⁻¹ : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp hbc,
    Complex.ofRealCLM.contDiff.comp (hbc.inv fun x => (hpos x).ne'), ?_, ?_, ?_⟩
  · intro x
    have := (hpos x).ne'
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ this, Complex.ofReal_one]
  · intro x hx
    refine hev x fun h => ?_
    rw [hΩ.frontier_eq] at hx
    exact hx.2 h
  · by_contra hcon
    push Not at hcon
    set ψ : E n → ℂ := fun x => ((1 + b x : ℝ) : ℂ) with hψ
    have hd : Differentiable ℝ ψ :=
      (Complex.ofRealCLM.contDiff.comp hbc : ContDiff ℝ ∞ ψ).differentiable (by simp)
    have hz : ∀ x, fderiv ℝ ψ x = 0 := by
      intro x
      by_cases hx : x ∈ Ω
      · refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => ?_)
        simpa [pd] using hcon x hx i
      · have h1 : ψ =ᶠ[𝓝 x] fun _ => (1 : ℂ) := hev x hx
        rw [h1.fderiv_eq]
        simp
    have h1 := is_const_of_fderiv_eq_zero hd hz x0 (x0 + EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (r / 2))
    have h2 : b x0 = 1 := b.one_of_mem_closedBall (by simp [b.rIn_pos.le])
    have h3 : b (x0 + EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (r / 2)) = 0 := b.zero_of_le_dist (by
      simp [b, abs_of_pos hr])
    simp only [hψ, h2, h3] at h1
    norm_num at h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_07985_c2.main := by
  intro n hn Ω hΩ hb hne _ ν _ α _ hα A hA
  obtain ⟨ψ, s, hψ, hs, hsψ, hbd, x1, hx1, i, hi⟩ := exists_gauge hn hΩ hne
  have hbs : ∀ x ∈ frontier Ω, ∀ᶠ y in 𝓝 x, s y = 1 := by
    intro x hx
    filter_upwards [hbd x hx] with y hy
    have := hsψ y
    rwa [hy, mul_one] at this
  have hψ0 : ∀ x, ψ x ≠ 0 := fun x h => by have := hsψ x; simp [h] at this
  have hs0 : ∀ x, s x ≠ 0 := fun x h => by have := hsψ x; simp [h] at this
  have cv : ∀ {u : E n → ℂ}, IsC4Holder Ω α u → ContDiffOn ℝ (4 : ℕ) u Ω := fun h => h.1.mono subset_closure
  have S1 : ∀ u, IsSolution Ω α (gaugeT A ψ s) u → IsSolution Ω α A (fun y => ψ y * u y) := by
    intro u hu
    refine ⟨c4_mul hΩ hb hα.le hψ hu.1, fun x hx => ?_⟩
    rw [conj_eq hΩ A hψ hsψ (cv hu.1) hx, hu.2 x hx, mul_zero]
  have S2 : ∀ u, IsSolution Ω α A u → IsSolution Ω α (gaugeT A ψ s) (fun y => s y * u y) := by
    intro u hu
    have h1 := c4_mul hΩ hb hα.le hs hu.1
    refine ⟨h1, fun x hx => ?_⟩
    have h2 := conj_eq hΩ A hψ hsψ (cv h1) hx
    have h3 : (fun y => ψ y * (s y * u y)) = u := by
      funext y
      linear_combination u y * hsψ y
    rw [h3, hu.2 x hx] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (hψ0 x)
  refine ⟨gaugeT A ψ s, gauge_adm hb hα.le hA hψ hs, fun x hx => gauge_bdry hA (hbd x hx), ⟨x1, hx1, ?_⟩,
    ⟨uniq_of hs0 hbs S2, uniq_of hψ0 hbd S1⟩, (dn_sub hbd S1).antisymm (dn_sub hbs S2)⟩
  intro h
  have h1 := congrFun (congrFun (congrFun h i) i) i
  have h2 : s x1 * Complex.I ^ 3 * (4 * pd i ψ x1) = 0 := by
    simp only [gaugeT, sym3, if_true] at h1
    linear_combination h1
  have h3 : s x1 * Complex.I ^ 3 * (4 * pd i ψ x1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hs0 x1) (pow_ne_zero _ Complex.I_ne_zero)) (mul_ne_zero (by norm_num) hi)
  exact h3 h2
