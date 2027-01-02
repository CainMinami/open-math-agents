import OMAStatements.S_arxiv_2608_24702_c2
import Mathlib

/-!
Proof of arxiv-2608.24702-c2.

The theorem is the Malliavin--Sobolev norm equivalence of Zhouzhe Wang, https://arxiv.org/abs/2608.24702 (version 1).
The global strategy is that of the paper: subtract a polynomial that matches the means of the derivatives, control the
remainder by the dimension-free `L^p` Gaussian Poincare inequality (Maurey--Pisier rotation argument), and compare the
derivatives of the polynomial with the polynomial itself. Two steps are done differently here. The derivative of a
polynomial `P` of degree at most `r` is bounded, without hypercontractivity, through the identity
`DP(x) y = ∑ c_t P(cos t x + sin t y)` with finitely many nodes `t` and weights `c_t` that depend only on `r`, and the
rotation invariance of the Gaussian measure. All estimates are proved directly for functions with values in a Hilbert
space, so no randomization is needed.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

namespace MSob

lemma hasDerivAt_cos_sin (a b : ℕ) :
    HasDerivAt (fun t : ℝ => Real.cos t ^ a * Real.sin t ^ b) (if b = 1 then 1 else 0) 0 := by
  have h := ((Real.hasDerivAt_cos 0).pow a).mul ((Real.hasDerivAt_sin 0).pow b)
  refine (h.congr_deriv ?_)
  rcases b with _ | _ | b
  · simp
  · simp
  · simp

lemma exists_quadrature (R : ℕ) : ∃ c : ℝ →₀ ℝ, ∀ a b : ℕ, a ≤ R → b ≤ R →
    ∑ t ∈ c.support, c t * (Real.cos t ^ a * Real.sin t ^ b) = if b = 1 then 1 else 0 := by
  classical
  let v : ℝ → (Fin (R+1) × Fin (R+1) → ℝ) := fun t i => Real.cos t ^ (i.1:ℕ) * Real.sin t ^ (i.2:ℕ)
  let d : Fin (R+1) × Fin (R+1) → ℝ := fun i => if (i.2:ℕ) = 1 then 1 else 0
  have hd : d ∈ Submodule.span ℝ (Set.range v) := by
    by_contra hd
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_le_ker_of_notMem hd
    have hf : ∀ w : Fin (R+1) × Fin (R+1) → ℝ, f w = ∑ i, w i * f (Pi.single i 1) := by
      intro w
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      ext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    have h0 : ∀ t : ℝ, ∑ i, v t i * f (Pi.single i 1) = 0 := by
      intro t
      rw [← hf]
      exact hf2 (Submodule.subset_span ⟨t, rfl⟩)
    have h1 : HasDerivAt (fun t : ℝ => ∑ i, v t i * f (Pi.single i 1))
        (∑ i, d i * f (Pi.single i 1)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      exact (hasDerivAt_cos_sin i.1 i.2).mul_const _
    have h2 : HasDerivAt (fun t : ℝ => ∑ i, v t i * f (Pi.single i 1)) 0 0 := by
      simp_rw [h0]; exact hasDerivAt_const _ _
    apply hf1
    rw [hf]
    exact h1.unique h2
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hd
  refine ⟨c, fun a b ha hb => ?_⟩
  have := congrFun hc (⟨a, by omega⟩, ⟨b, by omega⟩)
  simpa [Finsupp.sum, v, d] using this

section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma differentiable_iter {f : E → V} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    Differentiable ℝ (iteratedFDeriv ℝ n f) :=
  hf.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)

lemma symm_iter {f : E → V} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∀ (x : E) (σ : Equiv.Perm (Fin n)) (v : Fin n → E),
      iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction n with
  | zero => intro x σ v; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    intro x σ
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hσ using Submonoid.closure_induction with
    | one => intro v; rfl
    | mul σ τ _ _ h1 h2 =>
      intro v
      have : v ∘ ⇑(σ * τ) = (v ∘ σ) ∘ τ := rfl
      rw [this, h2, h1]
    | mem σ hσ =>
      obtain ⟨i, rfl⟩ := hσ
      intro v
      rcases n with _ | n
      · exact i.elim0
      refine Fin.cases ?_ (fun j => ?_) i
      · -- second derivative
        have key : ∀ v : Fin (n+2) → E, iteratedFDeriv ℝ (n+2) f x v =
            (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x (v 0) (v 1)) (fun k => v k.succ.succ) := by
          intro v
          rw [iteratedFDeriv_succ_apply_left]
          rw [← fderiv_continuousMultilinear_apply_const_apply (differentiable_iter hf (n+1) x)]
          have h1 : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.tail v)) =
              fun y => (fderiv ℝ (iteratedFDeriv ℝ n f) y (v 1)) (fun k => v k.succ.succ) := by
            funext y
            rw [iteratedFDeriv_succ_apply_left]
            rfl
          rw [h1]
          have hd : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x := by
            have h3 : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) :=
              hf.iteratedFDeriv_right (by exact_mod_cast le_top)
            exact (h3.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
          rw [fderiv_continuousMultilinear_apply_const_apply (by fun_prop)]
          rw [fderiv_clm_apply hd (by fun_prop)]
          simp
        rw [key, key]
        have hs : IsSymmSndFDerivAt ℝ (iteratedFDeriv ℝ n f) x := by
          have h3 : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (by exact_mod_cast le_top)
          have h4 : ContDiff ℝ ((2:ℕ):ℕ∞ω) (iteratedFDeriv ℝ n f) := contDiff_infty.mp h3 2
          exact h4.contDiffAt.isSymmSndFDerivAt (by simp)
        have e0 : (Equiv.swap (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).succ) 0 = 1 := by
          simp
        have e1 : (Equiv.swap (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).succ) 1 = 0 := by
          simp
        have e2 : ∀ k : Fin n, (Equiv.swap (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).succ)
            k.succ.succ = k.succ.succ := by
          intro k
          apply Equiv.swap_apply_of_ne_of_ne
          · simp [Fin.ext_iff]
          · simp [Fin.ext_iff]
        simp only [Function.comp, e0, e1, e2]
        rw [hs.eq]
      · rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
        have e0 : (Equiv.swap (j.succ).castSucc (j.succ).succ) (0 : Fin (n+2)) = 0 := by
          apply Equiv.swap_apply_of_ne_of_ne
          · simp [Fin.ext_iff]
          · simp [Fin.ext_iff]
        have e1 : Fin.tail (v ∘ (Equiv.swap (j.succ).castSucc (j.succ).succ)) =
            Fin.tail v ∘ (Equiv.swap j.castSucc j.succ) := by
          funext k
          simp only [Fin.tail, Function.comp]
          congr 1
          rw [Fin.castSucc_succ, Equiv.swap_apply_def, Equiv.swap_apply_def]
          simp only [Fin.succ_inj]
          split_ifs <;> rfl
        rw [e1]
        simp only [Function.comp, e0]
        rw [← fderiv_continuousMultilinear_apply_const_apply (differentiable_iter hf (n+1) x),
          ← fderiv_continuousMultilinear_apply_const_apply (differentiable_iter hf (n+1) x)]
        congr 2
        funext y
        exact ih y _ _

lemma homog_expand {m : ℕ} (T : E [×m]→L[ℝ] V) (x y : E) (s t : ℝ) :
    T (fun _ => s • x + t • y) = ∑ S : Finset (Fin m),
      (s ^ S.card * t ^ (m - S.card)) • T (S.piecewise (fun _ => x) (fun _ => y)) := by
  classical
  have h := T.map_add_univ (fun _ => s • x) (fun _ => t • y)
  have h2 : (fun _ : Fin m => s • x + t • y) = (fun _ => s • x) + (fun _ => t • y) := rfl
  rw [h2, h]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h3 : S.piecewise (fun _ : Fin m => s • x) (fun _ => t • y) =
      fun i => (if i ∈ S then s else t) • (S.piecewise (fun _ => x) (fun _ => y) i) := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h3, T.map_smul_univ]
  congr 1
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not]
    simp [Finset.card_sdiff]

lemma contDiff_homog {m : ℕ} (T : E [×m]→L[ℝ] V) : ContDiff ℝ ∞ (fun z : E => T (fun _ => z)) :=
  T.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

lemma homog_identity {R : ℕ} {c : ℝ →₀ ℝ} (hc : ∀ a b : ℕ, a ≤ R → b ≤ R →
    ∑ t ∈ c.support, c t * (Real.cos t ^ a * Real.sin t ^ b) = if b = 1 then 1 else 0)
    {m : ℕ} (hm : m ≤ R) (T : E [×m]→L[ℝ] V) (x y : E) :
    fderiv ℝ (fun z => T (fun _ => z)) x y =
      ∑ t ∈ c.support, c t • T (fun _ => Real.cos t • x + Real.sin t • y) := by
  have h1 : HasDerivAt (fun θ : ℝ => T (fun _ => Real.cos θ • x + Real.sin θ • y))
      (fderiv ℝ (fun z => T (fun _ => z)) x y) 0 := by
    have hcurve : HasDerivAt (fun θ : ℝ => Real.cos θ • x + Real.sin θ • y) y 0 := by
      have := ((Real.hasDerivAt_cos 0).smul_const x).fun_add ((Real.hasDerivAt_sin 0).smul_const y)
      simpa using this
    have hd : HasFDerivAt (fun z : E => T (fun _ => z)) (fderiv ℝ (fun z => T (fun _ => z)) x)
        (Real.cos 0 • x + Real.sin 0 • y) := by
      have : Real.cos 0 • x + Real.sin 0 • y = x := by simp
      rw [this]
      exact ((contDiff_homog T).differentiable (by simp) x).hasFDerivAt
    exact hd.comp_hasDerivAt 0 hcurve
  have h2 : HasDerivAt (fun θ : ℝ => T (fun _ => Real.cos θ • x + Real.sin θ • y))
      (∑ S : Finset (Fin m), (if m - S.card = 1 then (1:ℝ) else 0) •
        T (S.piecewise (fun _ => x) (fun _ => y))) 0 := by
    simp_rw [homog_expand]
    refine HasDerivAt.fun_sum fun S _ => ?_
    exact (hasDerivAt_cos_sin _ _).smul_const _
  rw [h1.unique h2]
  simp_rw [homog_expand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_smul, hc _ _ ((Finset.card_le_univ S).trans (by simpa using hm)) (by omega)]

lemma const_of_iter_succ {f : E → V} (hf : ContDiff ℝ ∞ f) {r : ℕ}
    (h : ∀ x, iteratedFDeriv ℝ (r+1) f x = 0) (x y : E) :
    iteratedFDeriv ℝ r f x = iteratedFDeriv ℝ r f y := by
  apply is_const_of_fderiv_eq_zero (𝕜 := ℝ) (differentiable_iter hf r)
  intro x
  ext v w
  have := congrArg (fun T => T (Fin.cons v w)) (h x)
  simp only [iteratedFDeriv_succ_apply_left] at this
  simpa using this

lemma iter_homog {m : ℕ} (T : E [×m]→L[ℝ] V) (hT : ∀ (σ : Equiv.Perm (Fin m)) v, T (v ∘ σ) = T v)
    (x : E) : iteratedFDeriv ℝ m (fun z : E => ((m.factorial : ℝ)⁻¹) • T (fun _ => z)) x = T := by
  have h1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := ((m.factorial : ℝ)⁻¹)) (i := m)
    (f := fun z : E => T (fun _ => z)) (x := x) ((contDiff_homog T).contDiffAt.of_le (by exact_mod_cast le_top))
  ext v
  have h2 := T.iteratedFDeriv_comp_diagonal x v
  have h3 : iteratedFDeriv ℝ m (fun z : E => ((m.factorial : ℝ)⁻¹) • T (fun _ => z)) x =
    ((m.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ m (fun z : E => T (fun _ => z)) x := h1
  rw [h3, smul_apply, h2]
  have h4 : ∀ σ : Equiv.Perm (Fin m), T (fun i => v (σ i)) = T v := fun σ => hT σ v
  simp only [h4, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

lemma poly_identity {R : ℕ} {c : ℝ →₀ ℝ} (hc : ∀ a b : ℕ, a ≤ R → b ≤ R →
    ∑ t ∈ c.support, c t * (Real.cos t ^ a * Real.sin t ^ b) = if b = 1 then 1 else 0)
    (r : ℕ) : r ≤ R → ∀ P : E → V, ContDiff ℝ ∞ P → (∀ x, iteratedFDeriv ℝ (r+1) P x = 0) →
    ∀ x y, fderiv ℝ P x y = ∑ t ∈ c.support, c t • P (Real.cos t • x + Real.sin t • y) := by
  induction r with
  | zero =>
    intro _ P hP h x y
    have h1 : ∀ z, P z = P 0 := by
      intro z
      have := congrArg (fun T => T (fun _ => (0:E))) (const_of_iter_succ hP h z 0)
      simpa using this
    have h2 : P = fun _ => P 0 := funext h1
    have h3 := hc 0 0 (by omega) (by omega)
    simp only [pow_zero, mul_one] at h3
    rw [h2]
    simp [← Finset.sum_smul, h3]
  | succ r ih =>
    intro hr P hP h x y
    let T := iteratedFDeriv ℝ (r+1) P 0
    have hT : ∀ z, iteratedFDeriv ℝ (r+1) P z = T := fun z => const_of_iter_succ hP h z 0
    have hh : ContDiff ℝ ∞ (fun z : E => (((r+1).factorial : ℝ)⁻¹) • T (fun _ => z)) :=
      contDiff_const.smul (contDiff_homog T)
    have hQ := ih (by omega) (P - fun z : E => (((r+1).factorial : ℝ)⁻¹) • T (fun _ => z))
      (hP.sub hh) (by
        intro z
        rw [iteratedFDeriv_sub_apply (hP.contDiffAt.of_le (by exact_mod_cast le_top))
          (hh.contDiffAt.of_le (by exact_mod_cast le_top)), hT, iter_homog T (symm_iter hP (r+1) 0), sub_self])
      x y
    have hH := homog_identity hc hr T x y
    have hd : fderiv ℝ (P - fun z : E => (((r+1).factorial : ℝ)⁻¹) • T (fun _ => z)) x =
        fderiv ℝ P x - (((r+1).factorial : ℝ)⁻¹) • fderiv ℝ (fun z => T (fun _ => z)) x := by
      rw [fderiv_sub (hP.differentiable (by simp) x) (hh.differentiable (by simp) x)]
      congr 1
      exact fderiv_const_smul ((contDiff_homog T).differentiable (by simp) x) _
    rw [hd] at hQ
    simp only [sub_apply, smul_apply, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib] at hQ
    rw [hH, Finset.smul_sum] at hQ
    have hz : ∀ t, c t • (((r+1).factorial : ℝ)⁻¹) • T (fun _ => Real.cos t • x + Real.sin t • y) =
      (((r+1).factorial : ℝ)⁻¹) • c t • T (fun _ => Real.cos t • x + Real.sin t • y) :=
      fun t => smul_comm _ _ _
    simp only [hz] at hQ
    exact sub_left_inj.mp hQ
end
end MSob

namespace MSob
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def e {n : ℕ} (a : Fin n) : E n := EuclideanSpace.single a (1 : ℝ)
noncomputable abbrev μ (n : ℕ) : Measure (E n) := stdGaussian (E n)

section
variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def grad (A : E n →L[ℝ] V) : PiLp 2 (fun _ : Fin n => V) :=
  WithLp.toLp 2 (fun a => A (e a))

lemma grad_sq (A : E n →L[ℝ] V) : ‖grad A‖ ^ 2 = ∑ a, ‖A (e a)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

lemma dual_sq (L : StrongDual ℝ (E n)) : ‖L‖ ^ 2 = ∑ a, (L (e a)) ^ 2 := by
  let z := (InnerProductSpace.toDual ℝ (E n)).symm L
  have h1 : ‖z‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  have h2 : ∀ a, L (e a) = z a := by
    intro a
    have : ⟪z, e a⟫ = L (e a) := InnerProductSpace.toDual_symm_apply
    rw [← this, e, EuclideanSpace.inner_single_right]
    simp
  rw [← h1, EuclideanSpace.norm_sq_eq]
  simp [h2]

lemma eLpNorm_dual (L : StrongDual ℝ (E n)) (q : ℝ≥0∞) :
    eLpNorm L q (μ n) = ‖L‖ₑ * eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1) := by
  have h1 : (μ n).map L = (gaussianReal 0 1).map (fun x => ‖L‖ * x) := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.toNNReal_of_nonneg (sq_nonneg ‖L‖)]
  have h2 : eLpNorm L q (μ n) = eLpNorm (id : ℝ → ℝ) q ((μ n).map L) := by
    rw [eLpNorm_map_measure aestronglyMeasurable_id L.continuous.aemeasurable]; rfl
  rw [h2, h1, eLpNorm_map_measure aestronglyMeasurable_id (by fun_prop)]
  have h3 : (id : ℝ → ℝ) ∘ (fun x => ‖L‖ * x) = ‖L‖ • (id : ℝ → ℝ) := by ext; simp
  rw [h3, eLpNorm_const_smul, enorm_norm]

/-- decomposition of the norm of `A y` along an orthonormal basis of the range -/
lemma exists_duals (A : E n →L[ℝ] V) : ∃ (N : ℕ) (L : Fin N → StrongDual ℝ (E n)),
    (∀ y, ‖A y‖ ^ 2 = ∑ v, (L v y) ^ 2) ∧ ∑ v, ‖L v‖ ^ 2 = ‖grad A‖ ^ 2 := by
  let R := LinearMap.range (A : E n →ₗ[ℝ] V)
  let b := stdOrthonormalBasis ℝ R
  refine ⟨_, fun v => (innerSL ℝ ((b v : R) : V)).comp A, ?_, ?_⟩
  · intro y
    let z : R := ⟨A y, ⟨y, rfl⟩⟩
    have h := b.sum_sq_inner_right z
    have hz : ‖z‖ = ‖A y‖ := rfl
    rw [← hz, ← h]
    rfl
  · rw [grad_sq]
    simp_rw [dual_sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    let z : R := ⟨A (e a), ⟨e a, rfl⟩⟩
    have h := b.sum_sq_inner_right z
    have hz : ‖z‖ = ‖A (e a)‖ := rfl
    rw [← hz, ← h]
    rfl

noncomputable def Kq (q : ℝ≥0∞) : ℝ≥0∞ := eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1)

lemma Kq_lt_top {q : ℝ≥0∞} (hq : q ≠ ⊤) : Kq q < ⊤ :=
  (IsGaussian.memLp_id (gaussianReal 0 1) q hq).2

lemma kk_upper_two (q : ℝ≥0∞) (hq : 1 ≤ q) (A : E n →L[ℝ] V) :
    eLpNorm A (q * 2) (μ n) ≤ Kq (q * 2) * ‖grad A‖ₑ := by
  obtain ⟨N, L, h1, h2⟩ := exists_duals A
  have h3 : eLpNorm (fun y => ‖A y‖ ^ (2:ℝ)) q (μ n) = eLpNorm A (q * 2) (μ n) ^ (2:ℝ) := by
    rw [eLpNorm_norm_rpow _ (by norm_num)]; norm_num
  have h4 : ∀ v, eLpNorm (fun y => ‖L v y‖ ^ (2:ℝ)) q (μ n) = eLpNorm (L v) (q * 2) (μ n) ^ (2:ℝ) := by
    intro v
    rw [eLpNorm_norm_rpow _ (by norm_num)]; norm_num
  have h5 : (fun y => ‖A y‖ ^ (2:ℝ)) = ∑ v, fun y => ‖L v y‖ ^ (2:ℝ) := by
    funext y
    simp [h1]
  have h6 : eLpNorm A (q * 2) (μ n) ^ (2:ℝ) ≤ (Kq (q * 2) * ‖grad A‖ₑ) ^ (2:ℝ) := by
    rw [← h3, h5]
    refine (eLpNorm_sum_le (fun v _ => ?_) hq).trans ?_
    · exact Continuous.aestronglyMeasurable (by
        have := (L v).continuous
        simp only [Real.rpow_two]
        fun_prop)
    · simp_rw [h4, eLpNorm_dual]
      have : ∀ v, (‖L v‖ₑ * eLpNorm (id : ℝ → ℝ) (q * 2) (gaussianReal 0 1)) ^ (2:ℝ) =
          Kq (q*2) ^ (2:ℝ) * ‖L v‖ₑ ^ (2:ℝ) := by
        intro v
        rw [mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; rfl
      simp_rw [this]
      rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      gcongr
      have h8 : ∑ v, ‖L v‖ₑ ^ (2:ℝ) = ENNReal.ofReal (∑ v, ‖L v‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
        simp
      rw [h8, h2]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      simp
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).mp h6

lemma kk_upper (p : ℝ≥0∞) (hp : 1 ≤ p) (A : E n →L[ℝ] V) :
    eLpNorm A p (μ n) ≤ Kq (p * 2) * ‖grad A‖ₑ := by
  refine le_trans (eLpNorm_le_eLpNorm_of_exponent_le ?_ A.continuous.aestronglyMeasurable) (kk_upper_two p hp A)
  calc p = p * 1 := (mul_one p).symm
    _ ≤ p * 2 := by gcongr; norm_num

lemma second_moment (A : E n →L[ℝ] V) : ∫ y, ‖A y‖ ^ 2 ∂(μ n) = ‖grad A‖ ^ 2 := by
  obtain ⟨N, L, h1, h2⟩ := exists_duals A
  simp_rw [h1]
  rw [integral_finsetSum, ← h2]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← variance_dual_stdGaussian, variance_of_integral_eq_zero]
    · exact L v |>.continuous.aemeasurable
    · exact integral_strongDual_stdGaussian _
  · intro v _
    exact (IsGaussian.memLp_dual (μ n) (L v) 2 (by norm_num)).integrable_sq

lemma kk_lower : ∃ C : ℝ≥0, ∀ (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : E n →L[ℝ] V) (p : ℝ≥0∞), 1 ≤ p → ‖grad A‖ₑ ≤ C * eLpNorm A p (μ n) := by
  let K : ℝ := max 1 (Kq (2 * 2)).toReal
  have hK : 1 ≤ K := le_max_left _ _
  have hKq : Kq (2*2) ≤ ENNReal.ofReal K := by
    have hne : Kq (2*2) ≠ ⊤ := (Kq_lt_top (ENNReal.mul_ne_top (by simp) (by simp))).ne
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  refine ⟨Real.toNNReal (3 * K ^ 2), fun n V _ _ A p hp => ?_⟩
  have hmA : AEStronglyMeasurable A (μ n) := A.continuous.aestronglyMeasurable
  have hM4 : MemLp A (2 * 2) (μ n) := ⟨hmA, (kk_upper_two 2 (by norm_num) A).trans_lt
    (ENNReal.mul_lt_top (Kq_lt_top (ENNReal.mul_ne_top (by simp) (by simp))) (by simp))⟩
  have hM2 : MemLp A 2 (μ n) := hM4.mono_exponent (by norm_num)
  have hM1 : MemLp A 1 (μ n) := hM4.mono_exponent (by norm_num)
  have hI4 : ∫ y, ‖A y‖ ^ 4 ∂(μ n) ≤ (K * ‖grad A‖) ^ 4 := by
    have h1 := kk_upper_two 2 (by norm_num) A
    have h2 : eLpNorm A (2*2) (μ n) ≤ ENNReal.ofReal (K * ‖grad A‖) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      gcongr
    rw [hM4.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    have h4 : ((2 * 2 : ℝ≥0∞)).toReal = 4 := by norm_num
    rw [h4] at h3
    have h5 : (∫ y, ‖A y‖ ^ (4:ℝ) ∂(μ n)) = ∫ y, ‖A y‖ ^ 4 ∂(μ n) := by
      congr 1; funext y; exact_mod_cast Real.rpow_natCast _ 4
    rw [h5] at h3
    have h6 : 0 ≤ ∫ y, ‖A y‖ ^ 4 ∂(μ n) := integral_nonneg fun _ => by positivity
    have h7 := pow_le_pow_left₀ (by positivity) h3 4
    rwa [← Real.rpow_natCast, ← Real.rpow_mul h6, show ((4:ℝ)⁻¹ * ((4:ℕ):ℝ)) = 1 by norm_num, Real.rpow_one] at h7
  have hint4 : Integrable (fun y => ‖A y‖ ^ 4) (μ n) := by
    have := hM4.integrable_norm_rpow (by norm_num) (by norm_num)
    have h4 : ((2 * 2 : ℝ≥0∞)).toReal = 4 := by norm_num
    rw [h4] at this
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    exact_mod_cast Real.rpow_natCast _ 4
  have hI2 := second_moment A
  set S := ‖grad A‖ with hS
  have hmain : S ≤ 3 * K ^ 2 * ∫ y, ‖A y‖ ∂(μ n) := by
    have hI1 : 0 ≤ ∫ y, ‖A y‖ ∂(μ n) := integral_nonneg fun _ => norm_nonneg _
    rcases (norm_nonneg (grad A)).eq_or_lt with h0 | h0
    · rw [hS, ← h0]; positivity
    have hpt : ∀ y, ‖A y‖ ^ 2 * (2 * K^2 * S) ^ 2 ≤ ‖A y‖ * (2 * K^2 * S) ^ 3 + ‖A y‖ ^ 4 := by
      intro y
      have ht : 0 ≤ ‖A y‖ := norm_nonneg _
      have hM : 0 ≤ 2 * K^2 * S := by positivity
      generalize ‖A y‖ = t at *
      generalize 2 * K^2 * S = M at *
      rcases le_total t M with h | h
      · have : t ^ 2 * M ^ 2 ≤ t * M ^ 3 := by
          have := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t * M ^ 2)
          nlinarith
        have : 0 ≤ t ^ 4 := by positivity
        linarith
      · have : t ^ 2 * M ^ 2 ≤ t ^ 4 := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM h 2) (by positivity : 0 ≤ t ^ 2)
          nlinarith
        have : 0 ≤ t * M ^ 3 := by positivity
        linarith
    have hint := integral_mono (f := fun y => ‖A y‖ ^ 2 * (2 * K^2 * S) ^ 2)
      (g := fun y => ‖A y‖ * (2 * K^2 * S) ^ 3 + ‖A y‖ ^ 4) ((hM2.integrable_norm_pow (by norm_num)).mul_const _)
      (((hM1.integrable le_rfl).norm.mul_const _).add hint4) hpt
    rw [integral_add ((hM1.integrable le_rfl).norm.mul_const _) hint4, integral_mul_const,
      integral_mul_const, hI2] at hint
    have h8 : 3 * K ^ 4 * S ^ 4 ≤ (∫ y, ‖A y‖ ∂(μ n)) * (8 * K ^ 6 * S ^ 3) := by nlinarith
    have hS3 : 0 < K ^ 4 * S ^ 3 := by positivity
    have h9 : 3 * S ≤ 8 * K ^ 2 * ∫ y, ‖A y‖ ∂(μ n) := by
      refine le_of_mul_le_mul_left ?_ hS3
      nlinarith
    have : 0 ≤ K ^ 2 * ∫ y, ‖A y‖ ∂(μ n) := by positivity
    nlinarith
  calc ‖grad A‖ₑ = ENNReal.ofReal S := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (3 * K ^ 2 * ∫ y, ‖A y‖ ∂(μ n)) := ENNReal.ofReal_le_ofReal hmain
    _ = ENNReal.ofReal (3 * K^2) * eLpNorm A 1 (μ n) := by
        rw [ENNReal.ofReal_mul (by positivity), eLpNorm_one_eq_lintegral_enorm,
          ofReal_integral_norm_eq_lintegral_enorm (hM1.integrable le_rfl)]
    _ ≤ _ := by
        gcongr
        · exact le_rfl
        · exact eLpNorm_le_eLpNorm_of_exponent_le hp hmA
end
end MSob

namespace MSob
universe u
section
variable {n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def gradL : (E n →L[ℝ] V) →L[ℝ] PiLp 2 (fun _ : Fin n => V) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => V)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.apply ℝ V (e a))

lemma gradL_apply (A : E n →L[ℝ] V) : gradL A = grad A := rfl

noncomputable def D1 (f : E n → V) : E n → PiLp 2 (fun _ : Fin n => V) := fun x => grad (fderiv ℝ f x)

lemma D1_eq (f : E n → V) : D1 f = gradL ∘ fderiv ℝ f := rfl

lemma memLp_of_growth {W : Type*} [NormedAddCommGroup W] {g : E n → W} (hg : Continuous g)
    {C : ℝ} {k : ℕ} (h : ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖) ^ k) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp g p (μ n) := by
  have h0 : MemLp (fun x : E n => ‖x‖) (p * ENNReal.ofReal ((k+1 : ℕ):ℝ)) (μ n) :=
    (IsGaussian.memLp_id (μ n) _ (ENNReal.mul_ne_top hp ENNReal.ofReal_ne_top)).norm
  have hc1 : MemLp (fun _ : E n => (1:ℝ)) (p * ENNReal.ofReal ((k+1 : ℕ):ℝ)) (μ n) := memLp_const 1
  have h1 : MemLp (fun x : E n => 1 + ‖x‖) (p * ENNReal.ofReal ((k+1 : ℕ):ℝ)) (μ n) := hc1.add h0
  have h2 : MemLp (fun x : E n => ‖(1 + ‖x‖)‖ ^ ((k+1 : ℕ):ℝ)) p (μ n) := by
    refine ⟨Continuous.aestronglyMeasurable ?_, ?_⟩
    · simp only [Real.rpow_natCast]; fun_prop
    · rw [eLpNorm_norm_rpow _ (by positivity)]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h1.2.ne
  refine (h2.const_mul |C|).mono hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  refine (h x).trans ?_
  have hx : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hx0 : 0 ≤ 1 + ‖x‖ := by linarith
  rw [Real.rpow_natCast, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    abs_of_nonneg hx0]
  calc C * (1 + ‖x‖) ^ k ≤ |C| * (1 + ‖x‖) ^ k := by gcongr; exact le_abs_self C
    _ ≤ |C| * (1 + ‖x‖) ^ (k+1) := by gcongr <;> omega

lemma TG.cont_iter {f : E n → V} (hf : f.HasTemperateGrowth) (j : ℕ) :
    Continuous (iteratedFDeriv ℝ j f) :=
  hf.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)

lemma TG.memLp_iter {f : E n → V} (hf : f.HasTemperateGrowth) (j : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (iteratedFDeriv ℝ j f) p (μ n) := by
  obtain ⟨k, C, h⟩ := hf.2 j
  exact memLp_of_growth (TG.cont_iter hf j) h p hp

lemma TG.integrable_iter {f : E n → V} (hf : f.HasTemperateGrowth) (j : ℕ) :
    Integrable (iteratedFDeriv ℝ j f) (μ n) :=
  (TG.memLp_iter hf j 1 (by simp)).integrable le_rfl

lemma TG.integrable {f : E n → V} (hf : f.HasTemperateGrowth) : Integrable f (μ n) := by
  obtain ⟨k, C, h⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at h
  exact (memLp_of_growth hf.1.continuous h 1 (by simp)).integrable le_rfl

lemma tg_clm_comp {X W Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (L : W →L[ℝ] Z) {f : X → W}
    (hf : f.HasTemperateGrowth) : (L ∘ f).HasTemperateGrowth := by
  refine ⟨L.contDiff.comp hf.1, fun j => ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 j
  refine ⟨k, ‖L‖ * C, fun x => ?_⟩
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left L (hf.1.contDiffAt (x := x))
    (n := j) (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc]
  gcongr
  exact h x

lemma tg_fderiv {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : X → W} (hf : f.HasTemperateGrowth) : (fderiv ℝ f).HasTemperateGrowth := by
  refine ⟨hf.1.fderiv_right (by exact_mod_cast le_top), fun j => ?_⟩
  obtain ⟨k, C, h⟩ := hf.2 (j+1)
  refine ⟨k, C, fun x => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h x

lemma tgD1 {f : E n → V} (hf : f.HasTemperateGrowth) : (D1 f).HasTemperateGrowth :=
  tg_clm_comp (gradL (n := n) (V := V)) (tg_fderiv hf)

lemma iter_D1 {f : E n → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E n) (w : Fin j → E n) :
    iteratedFDeriv ℝ j (D1 f) x w = grad (iteratedFDeriv ℝ j (fderiv ℝ f) x w) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast le_top)
  rw [D1_eq, ContinuousLinearMap.iteratedFDeriv_comp_left gradL (h1.contDiffAt (x := x))
    (i := j) (by exact_mod_cast le_top)]
  rfl

lemma iter_D1_apply {f : E n → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E n) (w : Fin j → E n) (a : Fin n) :
    iteratedFDeriv ℝ j (D1 f) x w a = iteratedFDeriv ℝ (j+1) f x (Fin.snoc (α := fun _ => E n) w (e a)) := by
  rw [iter_D1 hf, iteratedFDeriv_succ_apply_right]
  simp [grad]

lemma iter_D1_zero {f : E n → V} (hf : ContDiff ℝ ∞ f) {r : ℕ}
    (h : ∀ x, iteratedFDeriv ℝ (r+1) f x = 0) (x : E n) : iteratedFDeriv ℝ (r+1) (D1 f) x = 0 := by
  ext w a
  rw [iter_D1_apply hf, iteratedFDeriv_succ_apply_left]
  have h2 : iteratedFDeriv ℝ (r+1) f = fun _ => 0 := funext h
  rw [h2]; simp

noncomputable def hsn (j : ℕ) (f : E n → V) (x : E n) : ℝ :=
  Real.sqrt (∑ α : Fin j → Fin n, ‖iteratedFDeriv ℝ j f x (fun i => e (α i))‖ ^ 2)

lemma hsn_zero (f : E n → V) (x : E n) : hsn 0 f x = ‖f x‖ := by
  simp [hsn, Real.sqrt_sq]

lemma hsn_succ {f : E n → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : E n) :
    hsn (j+1) f x = hsn j (D1 f) x := by
  unfold hsn
  congr 1
  have h1 : ∀ α : Fin j → Fin n, ‖iteratedFDeriv ℝ j (D1 f) x (fun i => e (α i))‖ ^ 2 =
      ∑ a, ‖iteratedFDeriv ℝ (j+1) f x (Fin.snoc (α := fun _ => E n) (fun i => e (α i)) (e a))‖ ^ 2 := by
    intro α
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iter_D1_apply hf]
  simp_rw [h1]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin n) _ _ ?_).symm
  rintro ⟨a, α⟩
  congr 3
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.snocEquiv]

lemma hsn_cont {f : E n → V} (hf : ContDiff ℝ ∞ f) (j : ℕ) : Continuous (hsn j f) := by
  have : Continuous (iteratedFDeriv ℝ j f) := hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  unfold hsn
  have h2 : ∀ v, Continuous fun x => iteratedFDeriv ℝ j f x v := fun v =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E n) V v).continuous.comp this
  fun_prop

lemma hsn_sub_le {f g : E n → V} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : E n) :
    hsn j (f + g) x ≤ hsn j f x + hsn j g x := by
  let G : (E n → V) → PiLp 2 (fun _ : Fin j → Fin n => V) := fun f =>
    WithLp.toLp 2 (fun α => iteratedFDeriv ℝ j f x (fun i => e (α i)))
  have h : ∀ f, hsn j f x = ‖G f‖ := by
    intro f
    rw [PiLp.norm_eq_of_L2]; rfl
  rw [h, h, h]
  have : G (f + g) = G f + G g := by
    ext α
    simp only [G, PiLp.add_apply]
    rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
      (hg.contDiffAt.of_le (by exact_mod_cast le_top))]
    rfl
  rw [this]
  exact norm_add_le _ _

lemma hsn_congr {f g : E n → V} {j : ℕ} {x : E n} (h : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x) :
    hsn j f x = hsn j g x := by unfold hsn; rw [h]
end

section Lp

lemma eLpNorm_rpow' {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W] (ν : Measure α) (f : α → W)
    {p : ℝ} (hp : 1 ≤ p) : eLpNorm f (ENNReal.ofReal p) ν ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) (by simp), ENNReal.toReal_ofReal hp0.le,
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]

lemma jensen {α W : Type*} [MeasurableSpace α] [NormedAddCommGroup W] (ν : Measure α)
    [IsProbabilityMeasure ν] {f : α → W} (hf : AEStronglyMeasurable f ν)
    {p : ℝ} (hp : 1 ≤ p) : (∫⁻ x, ‖f x‖ₑ ∂ν) ^ p ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂ν := by
  rw [← eLpNorm_rpow' ν f hp, ← eLpNorm_one_eq_lintegral_enorm]
  gcongr
  exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using hp) hf

variable {n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma prod_rpow {Φ : E n → (E n →L[ℝ] V)} (hΦ : Continuous Φ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun z : E n × E n => Φ z.1 z.2) (ENNReal.ofReal p) ((μ n).prod (μ n)) ^ p =
      ∫⁻ x, eLpNorm (Φ x) (ENNReal.ofReal p) (μ n) ^ p ∂(μ n) := by
  rw [eLpNorm_rpow' _ _ hp, lintegral_prod]
  · refine lintegral_congr fun x => ?_
    rw [eLpNorm_rpow' _ _ hp]
  · have : Continuous (fun z : E n × E n => Φ z.1 z.2) := by fun_prop
    exact (this.enorm.measurable.pow_const p).aemeasurable

lemma grad_cont {Φ : E n → (E n →L[ℝ] V)} (hΦ : Continuous Φ) : Continuous fun x => grad (Φ x) :=
  (gradL (n := n) (V := V)).continuous.comp hΦ

lemma prod_upper {Φ : E n → (E n →L[ℝ] V)} (hΦ : Continuous Φ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun z : E n × E n => Φ z.1 z.2) (ENNReal.ofReal p) ((μ n).prod (μ n)) ≤
      Kq (ENNReal.ofReal p * 2) * eLpNorm (fun x => grad (Φ x)) (ENNReal.ofReal p) (μ n) := by
  have hp0 : 0 < p := by linarith
  rw [← ENNReal.rpow_le_rpow_iff hp0, prod_rpow hΦ hp, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_rpow' _ _ hp, ← lintegral_const_mul]
  · refine lintegral_mono fun x => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    gcongr
    exact kk_upper _ (by simpa using hp) _
  · exact (grad_cont hΦ).enorm.measurable.pow_const p

lemma prod_lower {C : ℝ≥0} (hC : ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : E n →L[ℝ] V) (p : ℝ≥0∞), 1 ≤ p → ‖grad A‖ₑ ≤ C * eLpNorm A p (μ n))
    {Φ : E n → (E n →L[ℝ] V)} (hΦ : Continuous Φ) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => grad (Φ x)) (ENNReal.ofReal p) (μ n) ≤
      C * eLpNorm (fun z : E n × E n => Φ z.1 z.2) (ENNReal.ofReal p) ((μ n).prod (μ n)) := by
  have hp0 : 0 < p := by linarith
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, prod_rpow hΦ hp,
    eLpNorm_rpow' _ _ hp, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by simp))]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  gcongr
  exact hC _ _ _ _ (by simpa using hp)

lemma mp_rot (n : ℕ) (θ : ℝ) : MeasurePreserving (ContinuousLinearMap.rotation θ : E n × E n → E n × E n)
    ((μ n).prod (μ n)) ((μ n).prod (μ n)) :=
  ⟨(ContinuousLinearMap.rotation θ).continuous.measurable,
    IsGaussian.map_rotation_eq_self (by simp) θ⟩

lemma bernstein (p : ℝ) (hp : 1 ≤ p) (r : ℕ) : ∃ B : ℝ≥0, ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (P : E n → V), ContDiff ℝ ∞ P → (∀ x, iteratedFDeriv ℝ (r+1) P x = 0) →
    eLpNorm (D1 P) (ENNReal.ofReal p) (μ n) ≤ B * eLpNorm P (ENNReal.ofReal p) (μ n) := by
  obtain ⟨C, hC⟩ := kk_lower.{u}
  obtain ⟨c, hc⟩ := exists_quadrature r
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using hp
  refine ⟨C * ∑ t ∈ c.support, ‖c t‖₊, fun n V _ _ P hP h => ?_⟩
  have hcont : Continuous (fderiv ℝ P) := hP.continuous_fderiv (by simp)
  refine (prod_lower hC hcont hp).trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  have h1 : (fun z : E n × E n => fderiv ℝ P z.1 z.2) =
      ∑ t ∈ c.support, c t • (fun z : E n × E n => P (ContinuousLinearMap.rotation t z).1) := by
    funext z
    rw [poly_identity hc r le_rfl P hP h]
    simp [ContinuousLinearMap.rotation_apply]
  rw [h1]
  refine (eLpNorm_sum_le (fun t _ => ?_) hp').trans ?_
  · refine AEStronglyMeasurable.const_smul (Continuous.aestronglyMeasurable ?_) _
    exact hP.continuous.comp (continuous_fst.comp (ContinuousLinearMap.rotation t).continuous)
  · rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [eLpNorm_const_smul]
    have h2 : eLpNorm (fun z : E n × E n => P (ContinuousLinearMap.rotation t z).1) (ENNReal.ofReal p)
        ((μ n).prod (μ n)) = eLpNorm P (ENNReal.ofReal p) (μ n) := by
      have hm : MeasurePreserving (fun z : E n × E n => (ContinuousLinearMap.rotation t z).1)
          ((μ n).prod (μ n)) (μ n) := measurePreserving_fst.comp (mp_rot n t)
      exact eLpNorm_comp_measurePreserving hP.continuous.aestronglyMeasurable hm
    rw [h2]; rfl

noncomputable def KP (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.pi / 2) * Kq (ENNReal.ofReal p * 2)

lemma KP_lt_top (p : ℝ) : KP p < ⊤ :=
  ENNReal.mul_lt_top (by simp) (Kq_lt_top (ENNReal.mul_ne_top (by simp) (by simp)))

variable [CompleteSpace V]

lemma ftc_rot {g : E n → V} (hg : ContDiff ℝ ∞ g) (z : E n × E n) :
    g z.2 - g z.1 = ∫ s in Set.Ioc (0:ℝ) 1, (Real.pi / 2) •
      (fderiv ℝ g (ContinuousLinearMap.rotation (Real.pi / 2 * s) z).1)
        (ContinuousLinearMap.rotation (Real.pi / 2 * s) z).2 := by
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  have hd : ∀ s ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun s : ℝ => g (Real.cos (Real.pi / 2 * s) • z.1 + Real.sin (Real.pi / 2 * s) • z.2))
      ((Real.pi / 2) • (fderiv ℝ g (ContinuousLinearMap.rotation (Real.pi / 2 * s) z).1)
        (ContinuousLinearMap.rotation (Real.pi / 2 * s) z).2) s := by
    intro s _
    have hl : HasDerivAt (fun s : ℝ => Real.pi / 2 * s) (Real.pi / 2) s := by
      simpa using (hasDerivAt_id s).const_mul (Real.pi / 2)
    have hcurve := (hl.cos.smul_const z.1).fun_add (hl.sin.smul_const z.2)
    have hfd := ((hg.differentiable (by simp))
      (Real.cos (Real.pi / 2 * s) • z.1 + Real.sin (Real.pi / 2 * s) • z.2)).hasFDerivAt
    have := hfd.comp_hasDerivAt s hcurve
    refine this.congr_deriv ?_
    rw [← ContinuousLinearMap.map_smul]
    simp only [ContinuousLinearMap.rotation_apply]
    congr 1
    rw [smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop)
  rw [intervalIntegral.integral_of_le zero_le_one] at hint
  rw [hint]
  simp

lemma poincare {g : E n → V} (hg : g.HasTemperateGrowth) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun x => g x - ∫ y, g y ∂(μ n)) (ENNReal.ofReal p) (μ n) ≤
      KP p * eLpNorm (D1 g) (ENNReal.ofReal p) (μ n) := by
  have hp0 : 0 < p := by linarith
  have hgc : Continuous g := hg.1.continuous
  have hcont : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have hi := TG.integrable hg
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  have hΨ : Continuous (fun z : E n × E n => (Real.pi / 2) • (fderiv ℝ g z.1) z.2) := by fun_prop
  obtain ⟨F, hF, hFint, hFrot⟩ : ∃ F : ℝ → E n × E n → V,
      Continuous (fun q : ℝ × (E n × E n) => F q.1 q.2) ∧
      (∀ z, g z.2 - g z.1 = ∫ s in Set.Ioc (0:ℝ) 1, F s z) ∧
      ∀ s, ∫⁻ z, ‖F s z‖ₑ ^ p ∂((μ n).prod (μ n)) =
        ∫⁻ z : E n × E n, ‖(Real.pi / 2) • (fderiv ℝ g z.1) z.2‖ₑ ^ p ∂((μ n).prod (μ n)) := by
    refine ⟨fun s z => (Real.pi / 2) •
      (fderiv ℝ g (ContinuousLinearMap.rotation (Real.pi / 2 * s) z).1)
        (ContinuousLinearMap.rotation (Real.pi / 2 * s) z).2, ?_, ftc_rot hg.1, ?_⟩
    · simp only [ContinuousLinearMap.rotation_apply]
      fun_prop
    · intro s
      exact (mp_rot n (Real.pi / 2 * s)).lintegral_comp (hΨ.enorm.measurable.pow_const p)
  -- step 1
  have s1 : ∫⁻ x, ‖g x - ∫ y, g y ∂(μ n)‖ₑ ^ p ∂(μ n) ≤
      ∫⁻ z : E n × E n, ‖g z.2 - g z.1‖ₑ ^ p ∂((μ n).prod (μ n)) := by
    have hm : AEMeasurable (fun z : E n × E n => ‖g z.2 - g z.1‖ₑ ^ p) ((μ n).prod (μ n)) := by
      have : Continuous (fun z : E n × E n => g z.2 - g z.1) := by fun_prop
      exact (this.enorm.measurable.pow_const p).aemeasurable
    rw [lintegral_prod _ hm]
    refine lintegral_mono fun x => ?_
    have h1 : g x - ∫ y, g y ∂(μ n) = ∫ y, (g x - g y) ∂(μ n) := by
      rw [integral_sub (integrable_const _) hi]; simp
    rw [h1]
    calc ‖∫ y, (g x - g y) ∂(μ n)‖ₑ ^ p ≤ (∫⁻ y, ‖g x - g y‖ₑ ∂(μ n)) ^ p := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ‖g x - g y‖ₑ ^ p ∂(μ n) := jensen _ (by
          exact Continuous.aestronglyMeasurable (by fun_prop)) hp
      _ = _ := by
          refine lintegral_congr fun y => ?_
          rw [← enorm_neg, neg_sub]
  have s2 : ∀ z : E n × E n, ‖g z.2 - g z.1‖ₑ ^ p ≤ ∫⁻ s, ‖F s z‖ₑ ^ p ∂ν := by
    intro z
    have hz : g z.2 - g z.1 = ∫ s, F s z ∂ν := hFint z
    have hFz : Continuous (fun s : ℝ => F s z) :=
      hF.comp (by fun_prop : Continuous fun s : ℝ => (s, z))
    have hj := jensen ν (f := fun s => F s z) hFz.aestronglyMeasurable hp
    have hn : ‖∫ s, F s z ∂ν‖ₑ ≤ ∫⁻ s, ‖F s z‖ₑ ∂ν := enorm_integral_le_lintegral_enorm _
    rw [hz]
    exact (ENNReal.rpow_le_rpow hn hp0.le).trans hj
  have s3 : ∫⁻ z, ∫⁻ s, ‖F s z‖ₑ ^ p ∂ν ∂((μ n).prod (μ n)) =
      ∫⁻ z : E n × E n, ‖(Real.pi / 2) • (fderiv ℝ g z.1) z.2‖ₑ ^ p ∂((μ n).prod (μ n)) := by
    rw [lintegral_lintegral_swap (by
      have : Continuous (fun q : (E n × E n) × ℝ => F q.2 q.1) := hF.comp continuous_swap
      exact (this.enorm.measurable.pow_const p).aemeasurable)]
    simp_rw [hFrot]
    simp
  have s4 : eLpNorm (fun x => g x - ∫ y, g y ∂(μ n)) (ENNReal.ofReal p) (μ n) ≤
      eLpNorm (fun z : E n × E n => (Real.pi / 2) • (fderiv ℝ g z.1) z.2) (ENNReal.ofReal p)
        ((μ n).prod (μ n)) := by
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpNorm_rpow' _ _ hp, eLpNorm_rpow' _ _ hp, ← s3]
    exact s1.trans (lintegral_mono s2)
  refine s4.trans ?_
  have h5 : (fun z : E n × E n => (Real.pi / 2) • (fderiv ℝ g z.1) z.2) =
      (Real.pi / 2) • (fun z : E n × E n => (fderiv ℝ g z.1) z.2) := rfl
  rw [h5, eLpNorm_const_smul, KP, mul_assoc]
  have h6 : ‖Real.pi / 2‖ₑ = ENNReal.ofReal (Real.pi / 2) := by
    rw [Real.enorm_eq_ofReal (by positivity)]
  rw [h6]
  gcongr
  exact prod_upper hcont hp
end Lp
end MSob

namespace MSob
section
variable {n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma iter_succ_zero_of_const {f : E n → V} {r : ℕ} {T : E n [×r]→L[ℝ] V}
    (h : ∀ x, iteratedFDeriv ℝ r f x = T) (x : E n) : iteratedFDeriv ℝ (r+1) f x = 0 := by
  have h2 : iteratedFDeriv ℝ r f = fun _ => T := funext h
  ext v
  rw [iteratedFDeriv_succ_apply_left, h2]
  simp

lemma tg_homog {m : ℕ} (T : E n [×m]→L[ℝ] V) (c : ℝ) :
    Function.HasTemperateGrowth (fun z : E n => c • T (fun _ => z)) := by
  have hT : Function.HasTemperateGrowth (fun w : Fin m → E n => T w) := by
    refine ⟨T.contDiff, fun j => ?_⟩
    refine ⟨m - j, m.descFactorial j * ‖T‖, fun x => ?_⟩
    have h := T.norm_iteratedFDeriv_le j x
    simp only [Fintype.card_fin] at h
    refine h.trans ?_
    gcongr
    linarith
  have hg : Function.HasTemperateGrowth (fun z : E n => (fun _ : Fin m => z)) :=
    (ContinuousLinearMap.pi (fun _ : Fin m => ContinuousLinearMap.id ℝ (E n))).hasTemperateGrowth
  have h1 : Function.HasTemperateGrowth (fun z : E n => T (fun _ => z)) := hT.comp hg
  exact tg_clm_comp (c • ContinuousLinearMap.id ℝ V) h1

variable [CompleteSpace V]

lemma poin_j {p : ℝ} (hp : 1 ≤ p) (j : ℕ) : ∀ (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (f : E n → V), f.HasTemperateGrowth →
    (∀ v, ∫ x, iteratedFDeriv ℝ j f x v ∂(μ n) = 0) →
    eLpNorm (hsn j f) (ENNReal.ofReal p) (μ n) ≤ KP p * eLpNorm (hsn (j+1) f) (ENNReal.ofReal p) (μ n) := by
  induction j with
  | zero =>
    intro V _ _ _ f hf h
    have h0 : ∫ x, f x ∂(μ n) = 0 := by simpa using h 0
    have h1 := poincare hf hp
    simp only [h0, sub_zero] at h1
    have h2 : hsn 0 f = fun x => ‖f x‖ := funext (hsn_zero f)
    have h3 : hsn 1 f = fun x => ‖D1 f x‖ := by
      funext x; rw [hsn_succ hf.1, hsn_zero]
    rw [h2, h3, eLpNorm_norm, eLpNorm_norm]
    exact h1
  | succ j ih =>
    intro V _ _ _ f hf h
    have h1 : ∀ j, hsn (j+1) f = hsn j (D1 f) := fun j => funext (hsn_succ hf.1 j)
    rw [h1, h1]
    refine ih _ (D1 f) (tgD1 hf) fun v => ?_
    have hint : Integrable (fun x => iteratedFDeriv ℝ j (D1 f) x v) (μ n) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E n) _ v).integrable_comp
        (TG.integrable_iter (tgD1 hf) j)
    ext a
    have h3 := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) a).integral_comp_comm hint
    have h4 : (∫ x, iteratedFDeriv ℝ j (D1 f) x v ∂(μ n)) a =
      ∫ x, (iteratedFDeriv ℝ j (D1 f) x v) a ∂(μ n) := h3.symm
    rw [h4]
    simp_rw [iter_D1_apply hf.1]
    exact h _

lemma approx {p : ℝ} (hp : 1 ≤ p) (r : ℕ) : ∀ (f : E n → V), f.HasTemperateGrowth →
    ∃ P : E n → V, P.HasTemperateGrowth ∧ (∀ x, iteratedFDeriv ℝ (r+1) P x = 0) ∧
      ∀ j ≤ r, eLpNorm (hsn j (f - P)) (ENNReal.ofReal p) (μ n) ≤
        KP p ^ (r+1-j) * eLpNorm (hsn (r+1) f) (ENNReal.ofReal p) (μ n) := by
  induction r with
  | zero =>
    intro f hf
    have hP : Function.HasTemperateGrowth (fun _ : E n => ∫ y, f y ∂(μ n)) := .const _
    have hz : ∀ x, iteratedFDeriv ℝ (0+1) (fun _ : E n => ∫ y, f y ∂(μ n)) x = 0 := by
      intro x; rw [iteratedFDeriv_succ_const]; rfl
    refine ⟨_, hP, hz, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    have h1 := poin_j hp 0 V (f - fun _ : E n => ∫ y, f y ∂(μ n)) (hf.sub hP) (fun v => by
      simp only [iteratedFDeriv_zero_apply, Pi.sub_apply]
      rw [integral_sub (TG.integrable hf) (integrable_const _)]; simp)
    have h2 : hsn (0+1) (f - fun _ : E n => ∫ y, f y ∂(μ n)) = hsn (0+1) f := by
      funext x
      apply hsn_congr
      rw [iteratedFDeriv_sub_apply (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
        (hP.1.contDiffAt.of_le (by exact_mod_cast le_top)), hz, sub_zero]
    rw [h2] at h1
    simpa using h1
  | succ r ih =>
    intro f hf
    let T : E n [×(r+1)]→L[ℝ] V := ∫ x, iteratedFDeriv ℝ (r+1) f x ∂(μ n)
    have hTa : ∀ v, T v = ∫ x, iteratedFDeriv ℝ (r+1) f x v ∂(μ n) := fun v =>
      ContinuousMultilinearMap.integral_apply (TG.integrable_iter hf (r+1)) v
    have hTs : ∀ (σ : Equiv.Perm (Fin (r+1))) v, T (v ∘ σ) = T v := by
      intro σ v
      rw [hTa, hTa]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      exact symm_iter hf.1 (r+1) x σ v
    let h : E n → V := fun z => (((r+1).factorial : ℝ)⁻¹) • T (fun _ => z)
    have hh : h.HasTemperateGrowth := tg_homog T _
    have hhT : ∀ x, iteratedFDeriv ℝ (r+1) h x = T := iter_homog T hTs
    have hf1 : (f - h).HasTemperateGrowth := hf.sub hh
    obtain ⟨P, hP, hPz, hPb⟩ := ih (f - h) hf1
    have hst : ∀ (g k : E n → V) (i : ℕ) (x : E n), ContDiff ℝ ∞ g → ContDiff ℝ ∞ k →
        iteratedFDeriv ℝ i (g - k) x = iteratedFDeriv ℝ i g x - iteratedFDeriv ℝ i k x := by
      intro g k i x hg hk
      exact iteratedFDeriv_sub_apply (hg.contDiffAt.of_le (by exact_mod_cast le_top))
        (hk.contDiffAt.of_le (by exact_mod_cast le_top))
    have hm := poin_j hp (r+1) V (f - h) hf1 (fun v => by
      have : ∀ x, iteratedFDeriv ℝ (r+1) (f - h) x v = iteratedFDeriv ℝ (r+1) f x v - T v := by
        intro x; rw [hst f h _ x hf.1 hh.1, hhT]; rfl
      simp_rw [this]
      have hint : Integrable (fun x => iteratedFDeriv ℝ (r+1) f x v) (μ n) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (r+1) => E n) _ v).integrable_comp
          (TG.integrable_iter hf (r+1))
      rw [integral_sub hint (integrable_const _), ← hTa]; simp)
    have h2 : hsn (r+1+1) (f - h) = hsn (r+1+1) f := by
      funext x
      apply hsn_congr
      rw [hst f h _ x hf.1 hh.1, iter_succ_zero_of_const hhT, sub_zero]
    rw [h2] at hm
    have h3 : f - (h + P) = (f - h) - P := by funext x; simp [sub_sub]
    refine ⟨h + P, hh.add hP, fun x => ?_, fun j hj => ?_⟩
    · rw [iteratedFDeriv_add_apply (hh.1.contDiffAt.of_le (by exact_mod_cast le_top))
        (hP.1.contDiffAt.of_le (by exact_mod_cast le_top)), iter_succ_zero_of_const hhT,
        iter_succ_zero_of_const hPz, add_zero]
    · rw [h3]
      rcases Nat.lt_or_ge j (r+1) with hj1 | hj1
      · refine (hPb j (by omega)).trans ?_
        rw [show r+1+1-j = (r+1-j) + 1 by omega, pow_succ, mul_assoc]
        gcongr
      · obtain rfl : j = r+1 := by omega
        have h4 : hsn (r+1) (f - h - P) = hsn (r+1) (f - h) := by
          funext x
          apply hsn_congr
          rw [hst _ P _ x hf1.1 hP.1, hPz, sub_zero]
        rw [h4]
        simpa using hm

lemma poly_j {p : ℝ} {r : ℕ} {B : ℝ≥0} (hB : ∀ (n : ℕ) (V : Type u) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (P : E n → V), ContDiff ℝ ∞ P → (∀ x, iteratedFDeriv ℝ (r+1) P x = 0) →
    eLpNorm (D1 P) (ENNReal.ofReal p) (μ n) ≤ B * eLpNorm P (ENNReal.ofReal p) (μ n)) (j : ℕ) :
    ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : E n → V),
    P.HasTemperateGrowth → (∀ x, iteratedFDeriv ℝ (r+1) P x = 0) →
    eLpNorm (hsn j P) (ENNReal.ofReal p) (μ n) ≤ (B:ℝ≥0∞) ^ j * eLpNorm P (ENNReal.ofReal p) (μ n) := by
  induction j with
  | zero =>
    intro V _ _ P hP h
    have h2 : hsn 0 P = fun x => ‖P x‖ := funext (hsn_zero P)
    rw [h2, eLpNorm_norm]; simp
  | succ j ih =>
    intro V _ _ P hP h
    have h1 : hsn (j+1) P = hsn j (D1 P) := funext (hsn_succ hP.1 j)
    rw [h1, pow_succ, mul_assoc]
    refine (ih _ (D1 P) (tgD1 hP) (iter_D1_zero hP.1 h)).trans ?_
    gcongr
    exact hB _ _ _ hP.1 h
end

/-- the dimension-free estimate in finite dimensions -/
lemma main_fin (p : ℝ) (hp : 1 ≤ p) (k : ℕ) (hk : 1 ≤ k) : ∃ K : ℝ≥0, ∀ (n : ℕ) (V : Type u)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (f : E n → V), f.HasTemperateGrowth →
    ∀ j < k, eLpNorm (hsn j f) (ENNReal.ofReal p) (μ n) ≤
      K * (eLpNorm f (ENNReal.ofReal p) (μ n) + eLpNorm (hsn k f) (ENNReal.ofReal p) (μ n)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  obtain ⟨B, hB⟩ := bernstein.{u} p hp r
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using hp
  let M : ℝ≥0 := 1 + (KP p).toNNReal
  have hM1 : (1 : ℝ≥0∞) ≤ M := by exact_mod_cast (le_self_add : (1:ℝ≥0) ≤ 1 + (KP p).toNNReal)
  have hKM : KP p ≤ M := by
    rw [← ENNReal.coe_toNNReal (KP_lt_top p).ne]
    exact_mod_cast (le_add_self : (KP p).toNNReal ≤ 1 + (KP p).toNNReal)
  have hpow : ∀ i ≤ r+1, KP p ^ i ≤ (M:ℝ≥0∞) ^ (r+1) := fun i hi =>
    (pow_le_pow_left' hKM i).trans (pow_le_pow_right' hM1 hi)
  have hB1 : (1:ℝ≥0∞) ≤ ((1 + B : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast (le_self_add : (1:ℝ≥0) ≤ 1 + B)
  refine ⟨M ^ (r+1) + (1 + B) ^ (r+1) * (1 + M ^ (r+1)), fun n V _ _ _ f hf j hj => ?_⟩
  obtain ⟨P, hP, hPz, hPb⟩ := approx hp r f hf
  have hfP : (f - P).HasTemperateGrowth := hf.sub hP
  set a := eLpNorm f (ENNReal.ofReal p) (μ n)
  set b := eLpNorm (hsn (r+1) f) (ENNReal.ofReal p) (μ n)
  have h1 : eLpNorm (hsn j f) (ENNReal.ofReal p) (μ n) ≤
      eLpNorm (hsn j (f - P)) (ENNReal.ofReal p) (μ n) + eLpNorm (hsn j P) (ENNReal.ofReal p) (μ n) := by
    refine le_trans (eLpNorm_mono_real (g := hsn j (f - P) + hsn j P) fun x => ?_)
      (eLpNorm_add_le (hsn_cont hfP.1 j).aestronglyMeasurable (hsn_cont hP.1 j).aestronglyMeasurable hp')
    have h := hsn_sub_le hfP.1 hP.1 j x
    rw [sub_add_cancel] at h
    have h0 : 0 ≤ hsn j f x := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg h0]
    exact h
  have h2 : eLpNorm (hsn j (f - P)) (ENNReal.ofReal p) (μ n) ≤ (M:ℝ≥0∞) ^ (r+1) * b :=
    (hPb j (by omega)).trans (mul_le_mul' (hpow _ (by omega)) le_rfl)
  have h3 : eLpNorm P (ENNReal.ofReal p) (μ n) ≤ a + (M:ℝ≥0∞) ^ (r+1) * b := by
    have h4 : P = f - (f - P) := by simp
    have h5 : eLpNorm (f - P) (ENNReal.ofReal p) (μ n) ≤ (M:ℝ≥0∞) ^ (r+1) * b := by
      have h6 := hPb 0 (by omega)
      have h7 : hsn 0 (f - P) = fun x => ‖(f - P) x‖ := funext (hsn_zero _)
      rw [h7, eLpNorm_norm] at h6
      exact h6.trans (mul_le_mul' (hpow _ (by omega)) le_rfl)
    calc eLpNorm P (ENNReal.ofReal p) (μ n) = eLpNorm (f - (f - P)) (ENNReal.ofReal p) (μ n) := by rw [← h4]
      _ ≤ a + eLpNorm (f - P) (ENNReal.ofReal p) (μ n) :=
        eLpNorm_sub_le hf.1.continuous.aestronglyMeasurable hfP.1.continuous.aestronglyMeasurable hp'
      _ ≤ _ := by gcongr
  have h8 : eLpNorm (hsn j P) (ENNReal.ofReal p) (μ n) ≤
      ((1 + B : ℝ≥0) : ℝ≥0∞) ^ (r+1) * (a + (M:ℝ≥0∞) ^ (r+1) * b) := by
    refine (poly_j hB j V P hP hPz).trans ?_
    have hBB : (B:ℝ≥0∞) ≤ ((1 + B : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast (le_add_self : B ≤ 1 + B)
    exact mul_le_mul' ((pow_le_pow_left' hBB j).trans (pow_le_pow_right' hB1 (by omega))) h3
  refine (h1.trans (add_le_add h2 h8)).trans ?_
  push_cast
  set m := (M:ℝ≥0∞) ^ (r+1)
  set c := ((1:ℝ≥0∞) + B) ^ (r+1)
  calc m * b + c * (a + m * b) ≤ m * (a + b) + c * ((a + b) + m * (a + b)) := by
        gcongr <;> first | exact le_add_self | exact le_self_add
    _ = (m + c * (1 + m)) * (a + b) := by ring
end MSob

namespace MSob
open OMA.S_arxiv_2608_24702_c2
universe v w
section
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma exists_ortho {m : ℕ} (h : Fin m → H) : ∃ (n : ℕ) (u : Fin n → H),
    ∀ i i', ∑ a, ⟪h i, u a⟫ * ⟪h i', u a⟫ = ⟪h i, h i'⟫ := by
  let R := Submodule.span ℝ (Set.range h)
  have : FiniteDimensional ℝ R := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
  let b := stdOrthonormalBasis ℝ R
  refine ⟨_, fun a => ((b a : R) : H), fun i i' => ?_⟩
  let x : R := ⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩
  let y : R := ⟨h i', Submodule.subset_span ⟨i', rfl⟩⟩
  have := b.sum_inner_mul_inner x y
  have hxy : ⟪x, y⟫ = ⟪h i, h i'⟫ := rfl
  rw [← hxy, ← this]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact real_inner_comm _ _

/-- the linear map `ℝ^n → ℝ^m` with matrix `⟪h i, u a⟫` -/
noncomputable def TT {m n : ℕ} (h : Fin m → H) (u : Fin n → H) : E n →L[ℝ] E m :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i => ∑ a, ⟪h i, u a⟫ • (EuclideanSpace.proj a : E n →L[ℝ] ℝ))

lemma TT_apply {m n : ℕ} (h : Fin m → H) (u : Fin n → H) (y : E n) (i : Fin m) :
    TT h u y i = ∑ a, ⟪h i, u a⟫ * y a := by
  simp [TT]

lemma TT_e {m n : ℕ} (h : Fin m → H) (u : Fin n → H) (a : Fin n) :
    TT h u (e a) = ∑ i, ⟪h i, u a⟫ • EuclideanSpace.single i (1:ℝ) := by
  ext i
  rw [TT_apply]
  simp [e, PiLp.single_apply, Pi.single_apply]

variable {Ξ : Type w} [MeasurableSpace Ξ]

lemma coords_law {W : H → Ξ → ℝ} {P : Measure Ξ} (hW : IsIsonormal W P) {m n : ℕ}
    (h : Fin m → H) (u : Fin n → H) (hu : ∀ i i', ∑ a, ⟪h i, u a⟫ * ⟪h i', u a⟫ = ⟪h i, h i'⟫) :
    HasGaussianLaw (fun o => (WithLp.toLp 2 (fun i => W (h i) o) : E m)) P ∧
    P.map (fun o => (WithLp.toLp 2 (fun i => W (h i) o) : E m)) = (μ n).map (TT h u) := by
  classical
  have hX : HasGaussianLaw (fun o => (WithLp.toLp 2 (fun i => W (h i) o) : E m)) P := by
    let I : Finset H := Finset.univ.image h
    let L : (I → ℝ) →L[ℝ] E m :=
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (⟨h i, by simp [I]⟩ : I))
    exact (hW.gaussian.hasGaussianLaw I).map L
  refine ⟨hX, ?_⟩
  have := hX.isProbabilityMeasure
  have hT : HasGaussianLaw (TT h u) (μ n) := IsGaussian.hasGaussianLaw_id.map (TT h u)
  have hG1 := hX.isGaussian_map
  have hG2 := hT.isGaussian_map
  apply Measure.ext_of_charFun
  funext t
  rw [hX.charFun_map_eq, hT.charFun_map_eq]
  have hm2 : ∀ i, MemLp (W (h i)) 2 P := fun i => (hW.gaussian.hasGaussianLaw_eval (h i)).memLp_two
  have hin : ∀ o, ⟪t, (WithLp.toLp 2 (fun i => W (h i) o) : E m)⟫ = ∑ i, t i * W (h i) o := by
    intro o
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have e1 : ∫ o, ⟪t, (WithLp.toLp 2 (fun i => W (h i) o) : E m)⟫ ∂P = 0 := by
    simp_rw [hin]
    rw [integral_finsetSum _ (fun i _ => ((hm2 i).integrable (by norm_num)).const_mul _)]
    simp [integral_const_mul, hW.mean_zero]
  let L : StrongDual ℝ (E n) := (innerSL ℝ t).comp (TT h u)
  have e2 : ∫ y, ⟪t, TT h u y⟫ ∂(μ n) = 0 := integral_strongDual_stdGaussian L
  have v2 : Var[fun y => ⟪t, TT h u y⟫; μ n] = ∑ i, ∑ i', t i * t i' * ⟪h i, h i'⟫ := by
    have h1 : Var[fun y => ⟪t, TT h u y⟫; μ n] = ‖L‖ ^ 2 := variance_dual_stdGaussian L
    rw [h1, dual_sq]
    have h2 : ∀ a, L (e a) = ∑ i, t i * ⟪h i, u a⟫ := by
      intro a
      have : L (e a) = ⟪t, TT h u (e a)⟫ := rfl
      rw [this, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TT_apply]
      simp [e, PiLp.single_apply, mul_comm]
    simp_rw [h2, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have v1 : Var[fun o => ⟪t, (WithLp.toLp 2 (fun i => W (h i) o) : E m)⟫; P] =
      ∑ i, ∑ i', t i * t i' * ⟪h i, h i'⟫ := by
    have hae : AEMeasurable (fun o => ⟪t, (WithLp.toLp 2 (fun i => W (h i) o) : E m)⟫) P := by
      have := hX.aemeasurable
      fun_prop
    rw [variance_of_integral_eq_zero hae e1]
    have h3 : ∀ o, ⟪t, (WithLp.toLp 2 (fun i => W (h i) o) : E m)⟫ ^ 2 =
        ∑ i, ∑ i', t i * t i' * (W (h i) o * W (h i') o) := by
      intro o
      rw [hin, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
      ring
    have hi : ∀ i i', Integrable (fun o => t i * t i' * (W (h i) o * W (h i') o)) P := fun i i' =>
      ((hm2 i).integrable_mul (hm2 i')).const_mul _
    have h4 : ∫ o, ∑ i, ∑ i', t i * t i' * (W (h i) o * W (h i') o) ∂P =
        ∑ i, ∑ i', t i * t i' * ⟪h i, h i'⟫ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun i' _ => hi i i')]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun i' _ => hi i i')]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [integral_const_mul, hW.covariance]
    rw [← h4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun o => ?_)
    exact h3 o
  rw [e1, e2, v1, v2]

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- the norm of the Malliavin derivative as a function on `ℝ^m` -/
noncomputable def NN (F : Cylindrical H V) (j : ℕ) (x : E F.m) : ℝ :=
  Real.sqrt (∑ i : Fin j → Fin F.m, ∑ i' : Fin j → Fin F.m,
    (∏ a : Fin j, ⟪F.h (i a), F.h (i' a)⟫) * ⟪F.partialDeriv i x, F.partialDeriv i' x⟫)

lemma NN_cont (F : Cylindrical H V) (j : ℕ) : Continuous (NN F j) := by
  have h : ∀ i : Fin j → Fin F.m, Continuous (fun x => F.partialDeriv i x) := by
    intro i
    have h1 : Continuous (iteratedFDeriv ℝ j F.f) :=
      F.smooth.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E F.m) V _).continuous.comp h1
  unfold NN
  refine Real.continuous_sqrt.comp ?_
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun i' _ => ?_
  exact continuous_const.mul ((h i).inner (h i'))

lemma NN_TT (F : Cylindrical H V) (j : ℕ) {n : ℕ} (u : Fin n → H)
    (hu : ∀ i i', ∑ a, ⟪F.h i, u a⟫ * ⟪F.h i', u a⟫ = ⟪F.h i, F.h i'⟫) (y : E n) :
    hsn j (F.f ∘ TT F.h u) y = NN F j (TT F.h u y) := by
  classical
  unfold hsn NN
  congr 1
  have h1 : ∀ α : Fin j → Fin n, iteratedFDeriv ℝ j (F.f ∘ TT F.h u) y (fun i => e (α i)) =
      ∑ r : Fin j → Fin F.m, (∏ b, ⟪F.h (r b), u (α b)⟫) • F.partialDeriv r (TT F.h u y) := by
    intro α
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right (TT F.h u) F.smooth.1 y (i := j)
      (by exact_mod_cast le_top)]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    simp_rw [TT_e]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ContinuousMultilinearMap.map_smul_univ]
    rfl
  simp_rw [h1]
  have h2 : ∀ α : Fin j → Fin n,
      ‖∑ r : Fin j → Fin F.m, (∏ b, ⟪F.h (r b), u (α b)⟫) • F.partialDeriv r (TT F.h u y)‖ ^ 2 =
      ∑ r : Fin j → Fin F.m, ∑ r' : Fin j → Fin F.m,
        (∏ b, ⟪F.h (r b), u (α b)⟫ * ⟪F.h (r' b), u (α b)⟫) *
          ⟪F.partialDeriv r (TT F.h u y), F.partialDeriv r' (TT F.h u y)⟫ := by
    intro α
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, Finset.prod_mul_distrib]
    ring
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [← hu]
  rw [Finset.prod_univ_sum]
  simp

lemma norms_eq {W : H → Ξ → ℝ} {P : Measure Ξ} (hW : IsIsonormal W P) (F : Cylindrical H V) :
    ∃ (n : ℕ) (g : E n → V), g.HasTemperateGrowth ∧ ∀ p : ℝ≥0∞,
      eLpNorm (F.eval W) p P = eLpNorm g p (μ n) ∧
      ∀ j, eLpNorm (F.normD W j) p P = eLpNorm (hsn j g) p (μ n) := by
  obtain ⟨n, u, hu⟩ := exists_ortho F.h
  obtain ⟨hX, hlaw⟩ := coords_law hW F.h u hu
  refine ⟨n, F.f ∘ TT F.h u, F.smooth.comp (TT F.h u).hasTemperateGrowth, fun p => ⟨?_, fun j => ?_⟩⟩
  · have h1 : F.eval W = F.f ∘ (fun o => (WithLp.toLp 2 (fun i => W (F.h i) o) : E F.m)) := rfl
    rw [h1, ← eLpNorm_map_measure F.smooth.1.continuous.aestronglyMeasurable hX.aemeasurable, hlaw,
      eLpNorm_map_measure F.smooth.1.continuous.aestronglyMeasurable (TT F.h u).continuous.aemeasurable]
  · have h1 : F.normD W j = NN F j ∘ (fun o => (WithLp.toLp 2 (fun i => W (F.h i) o) : E F.m)) := rfl
    have h2 : hsn j (F.f ∘ TT F.h u) = NN F j ∘ TT F.h u := funext (NN_TT F j u hu)
    rw [h1, h2, ← eLpNorm_map_measure (NN_cont F j).aestronglyMeasurable hX.aemeasurable, hlaw,
      eLpNorm_map_measure (NN_cont F j).aestronglyMeasurable (TT F.h u).continuous.aemeasurable]
end

theorem final : ∀ p : ℝ, 1 ≤ p → ∀ k : ℕ, 2 ≤ k → ∃ K : ℝ≥0,
    ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (Ξ : Type w) [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
      (W : H → Ξ → ℝ), IsIsonormal W P → ∀ F : Cylindrical H V,
        F.graphNorm W P k p ≤ F.fullNorm W P k p ∧
        F.fullNorm W P k p ≤ (K : ℝ≥0∞) * F.graphNorm W P k p := by
  intro p hp k hk
  obtain ⟨K, hK⟩ := main_fin.{u} p hp k (by omega)
  refine ⟨1 + k * (1 + K), ?_⟩
  intro H _ _ _ V _ _ _ Ξ _ P _ W hW F
  constructor
  · unfold Cylindrical.graphNorm Cylindrical.fullNorm
    gcongr
    exact Finset.single_le_sum (f := fun j => eLpNorm (F.normD W j) (ENNReal.ofReal p) P)
      (fun _ _ => by positivity) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  · obtain ⟨n, g, hg, hn⟩ := norms_eq hW F
    unfold Cylindrical.graphNorm Cylindrical.fullNorm
    rw [(hn _).1]
    simp_rw [(hn _).2]
    have hb := hK n V g hg
    set a := eLpNorm g (ENNReal.ofReal p) (μ n)
    set b := eLpNorm (hsn k g) (ENNReal.ofReal p) (μ n)
    have hj : ∀ j ∈ Finset.Icc 1 k, eLpNorm (hsn j g) (ENNReal.ofReal p) (μ n) ≤
        (1 + (K:ℝ≥0∞)) * (a + b) := by
      intro j hj
      rcases (Finset.mem_Icc.1 hj).2.lt_or_eq with h | h
      · exact (hb j h).trans (mul_le_mul' le_add_self le_rfl)
      · subst h
        calc b ≤ a + b := le_add_self
          _ = 1 * (a + b) := (one_mul _).symm
          _ ≤ _ := mul_le_mul' le_self_add le_rfl
    have hs := Finset.sum_le_card_nsmul _ _ _ hj
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hs
    calc a + _ ≤ (a + b) + (k:ℝ≥0∞) * ((1 + (K:ℝ≥0∞)) * (a + b)) := add_le_add le_self_add hs
      _ = _ := by push_cast; ring
end MSob

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702_c2.main := MSob.final
