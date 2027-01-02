import OMAStatements.S_arxiv_2403_04911_c2
import Mathlib

/-!
Proof of arxiv-2403.04911-c2. Source of the argument: Kotitsas, Romito, Yang, Zhu,
https://arxiv.org/abs/2512.04567 (Section 5: the effective diffusivity is at most the norm of the first
chaos expansion term, by the variational formula for the resolvent), for the conjecture of Jin and
Perkowski, https://arxiv.org/abs/2403.04911.

Plan. Let `phi = û(e, 2) + û(-e, 2)` with e the first unit wavevector, let L be the generator, S its heat part
and A its antisymmetric part. Let H solve (1 - S) H = A phi up to sign; it is an explicit quadratic
polynomial, and G = phi + H satisfies (1 - S) G = (1 - L*) phi. For real r the autocorrelation of
phi + r (1 - L) G has a nonnegative Laplace transform (stationarity); the forward and backward martingale
problems compute its coefficients, and the discriminant gives
  E[phi²]² ≤ (∫_0^∞ e^(-t) E[phi(u_t) phi(u_0)] dt) · E[G (1 - S) G].
The right factor is 2 (1 + 4π²) + 2 c² ∑_p (angular weight) / (1/(4π²) + |p|² + |e - p|²); a lattice symmetry
argument and a comparison with the integral of |x|^(-2) over the ball bound its limit by
2 (1 + 4π²) + λ² (1 - 1/d) ω_d / (d - 2). If the finite-dimensional laws converged to the stationary linear
equation with diffusivity ν, the Laplace transform would converge to 2 / (1 + 4π² ν), hence
ν ≤ 1 + (1 - 1/d) y / 2 with y = λ² ω_d / (4π² (d - 2)), which is false for ν = √(1 + y) when y < 4d/(d-1)².
-/

section PartPA
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}


/-- diffusion coefficient -/
noncomputable def gc (v w : Mode d) : ℂ := ((eig v.1 * noiseCov v w : ℝ) : ℂ)

/-- drift part -/
noncomputable def drift (d : ℕ) : Derivation ℂ (MvPolynomial (Mode d) ℂ) (MvPolynomial (Mode d) ℂ) :=
  MvPolynomial.mkDerivation ℂ
      (fun v : Mode d => (-(eig v.1 : ℂ)) • (MvPolynomial.X v : MvPolynomial (Mode d) ℂ))

/-- truncated heat generator -/
noncomputable def hT (T : Finset (Mode d)) (F : MvPolynomial (Mode d) ℂ) : MvPolynomial (Mode d) ℂ :=
  drift d F + ∑ v ∈ T, ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F)

/-- carre du champ -/
noncomputable def gam (T : Finset (Mode d)) (F G : MvPolynomial (Mode d) ℂ) : MvPolynomial (Mode d) ℂ :=
  ∑ v ∈ T, ∑ w ∈ T, gc v w • (MvPolynomial.pderiv v F * MvPolynomial.pderiv w G)

lemma heat_eq (T : Finset (Mode d)) (F : MvPolynomial (Mode d) ℂ) (h : F.vars ⊆ T) :
    heatGen F = hT T F := by
  unfold heatGen hT drift
  congr 1
  have h1 : ∀ v, ∑ w ∈ F.vars, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F)
      = ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F) := by
    intro v
    apply Finset.sum_subset h
    intro w _ hw
    rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hw]; simp
  have h2 : ∑ v ∈ F.vars, ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F)
      = ∑ v ∈ T, ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F) := by
    apply Finset.sum_subset h
    intro v _ hv
    apply Finset.sum_eq_zero
    intro w _
    have : MvPolynomial.pderiv v (MvPolynomial.pderiv w F) = 
        MvPolynomial.pderiv w (MvPolynomial.pderiv v F) := by
      have h0 : ⁅(MvPolynomial.pderiv v : Derivation ℂ (MvPolynomial (Mode d) ℂ) (MvPolynomial (Mode d) ℂ)), (MvPolynomial.pderiv w : Derivation ℂ (MvPolynomial (Mode d) ℂ) (MvPolynomial (Mode d) ℂ))⁆ = 0 := by
        apply MvPolynomial.derivation_ext
        intro i
        rw [Derivation.commutator_apply]
        simp only [MvPolynomial.pderiv_X, Pi.single_apply]
        split_ifs <;> simp
      have h1 := congrArg (fun D => D F) h0
      simp only [Derivation.commutator_apply, Derivation.zero_apply] at h1
      exact sub_eq_zero.mp h1
    rw [this, MvPolynomial.pderiv_eq_zero_of_notMem_vars hv]; simp
  rw [← h2]
  exact Finset.sum_congr rfl fun v _ => h1 v

lemma hT_add (T : Finset (Mode d)) (F G : MvPolynomial (Mode d) ℂ) : hT T (F + G) = hT T F + hT T G := by
  simp only [hT, map_add, smul_add, Finset.sum_add_distrib]; ring

lemma hT_smul (T : Finset (Mode d)) (a : ℂ) (F : MvPolynomial (Mode d) ℂ) : hT T (a • F) = a • hT T F := by
  unfold hT
  rw [(drift d).map_smul a F, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [(MvPolynomial.pderiv (R := ℂ) w).map_smul a F, (MvPolynomial.pderiv (R := ℂ) v).map_smul a _, smul_comm]

lemma heat_add (F G : MvPolynomial (Mode d) ℂ) : heatGen (F + G) = heatGen F + heatGen G := by
  classical
  rw [heat_eq (F.vars ∪ G.vars) (F + G) (MvPolynomial.vars_add_subset F G),
    heat_eq (F.vars ∪ G.vars) F Finset.subset_union_left,
    heat_eq (F.vars ∪ G.vars) G Finset.subset_union_right, hT_add]

lemma vars_smul (a : ℂ) (F : MvPolynomial (Mode d) ℂ) : (a • F).vars ⊆ F.vars := by
  classical
  rw [MvPolynomial.smul_eq_C_mul]
  refine (MvPolynomial.vars_mul _ _).trans ?_
  simp

lemma heat_smul (a : ℂ) (F : MvPolynomial (Mode d) ℂ) : heatGen (a • F) = a • heatGen F := by
  rw [heat_eq F.vars (a • F) (vars_smul a F), heat_eq F.vars F subset_rfl, hT_smul]

/-- heat generator as linear map -/
noncomputable def heatL (d : ℕ) : MvPolynomial (Mode d) ℂ →ₗ[ℂ] MvPolynomial (Mode d) ℂ where
  toFun := heatGen
  map_add' := heat_add
  map_smul' := heat_smul

lemma hT_mul (T : Finset (Mode d)) (F G : MvPolynomial (Mode d) ℂ) :
    hT T (F * G) = F * hT T G + G * hT T F + gam T F G + gam T G F := by
  have h0 : ∀ v w, MvPolynomial.pderiv v (MvPolynomial.pderiv w (F * G)) =
      MvPolynomial.pderiv v (MvPolynomial.pderiv w F) * G + 
      MvPolynomial.pderiv w F * MvPolynomial.pderiv v G + 
      (MvPolynomial.pderiv v F * MvPolynomial.pderiv w G +
        F * MvPolynomial.pderiv v (MvPolynomial.pderiv w G)) := by
    intro v w
    rw [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
  have : ∀ v w, gc v w • (MvPolynomial.pderiv v (MvPolynomial.pderiv w F) * G + 
      MvPolynomial.pderiv w F * MvPolynomial.pderiv v G + 
      (MvPolynomial.pderiv v F * MvPolynomial.pderiv w G +
        F * MvPolynomial.pderiv v (MvPolynomial.pderiv w G))) = 
      F * gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w G) + 
      G * gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F) + 
      gc v w • (MvPolynomial.pderiv v F * MvPolynomial.pderiv w G) + 
      gc v w • (MvPolynomial.pderiv v G * MvPolynomial.pderiv w F) := by
    intro v w
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  have h2 : ∑ v ∈ T, ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w (F * G)) =
      F * (∑ v ∈ T, ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w G)) + 
      G * (∑ v ∈ T, ∑ w ∈ T, gc v w • MvPolynomial.pderiv v (MvPolynomial.pderiv w F)) + 
      gam T F G + gam T G F := by
    simp only [gam, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    rw [h0]; exact this v w
  unfold hT
  rw [h2, Derivation.leibniz]
  simp only [smul_eq_mul]; ring

lemma heat_mul (T : Finset (Mode d)) (F G : MvPolynomial (Mode d) ℂ) (hF : F.vars ⊆ T) (hG : G.vars ⊆ T) :
    heatGen (F * G) = F * heatGen G + G * heatGen F + gam T F G + gam T G F := by
  classical
  rw [heat_eq T (F * G) ((MvPolynomial.vars_mul F G).trans (Finset.union_subset hF hG)),
    heat_eq T F hF, heat_eq T G hG, hT_mul]

lemma gam_X (T : Finset (Mode d)) (a b : Mode d) (ha : a ∈ T) (hb : b ∈ T) :
    gam T (MvPolynomial.X a) (MvPolynomial.X b) = MvPolynomial.C (gc a b) := by
  classical
  unfold gam
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [MvPolynomial.smul_eq_C_mul]
  · intro w _ hw
    rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hw)]; simp
  · intro h; exact absurd hb h
  · intro v _ hv
    apply Finset.sum_eq_zero; intro w _
    rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hv)]; simp
  · intro h; exact absurd ha h

lemma gam_mul_left (T : Finset (Mode d)) (F G H : MvPolynomial (Mode d) ℂ) :
    gam T (F * G) H = F * gam T G H + G * gam T F H := by
  simp only [gam, MvPolynomial.pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [MvPolynomial.smul_eq_C_mul]; ring

lemma gam_mul_right (T : Finset (Mode d)) (F G H : MvPolynomial (Mode d) ℂ) :
    gam T H (F * G) = F * gam T H G + G * gam T H F := by
  simp only [gam, MvPolynomial.pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  simp only [MvPolynomial.smul_eq_C_mul]; ring

lemma normSq_neg (k : Fin d → ℤ) : normSq (-k) = normSq k := by simp [normSq]
lemma eig_neg (k : Fin d → ℤ) : eig (-k) = eig k := by simp [eig, normSq_neg]
lemma normSq_nonneg (k : Fin d → ℤ) : 0 ≤ normSq k := Finset.sum_nonneg fun i _ => sq_nonneg _
lemma eig_nonneg (k : Fin d → ℤ) : 0 ≤ eig k := by
  unfold eig; have := normSq_nonneg k; positivity
lemma normSq_pos (k : Fin d → ℤ) (h : k ≠ 0) : 0 < normSq k := by
  rcases Function.ne_iff.mp h with ⟨i, hi⟩
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
  have : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  positivity
lemma eig_pos (k : Fin d → ℤ) (h : k ≠ 0) : 0 < eig k := by
  unfold eig; have := normSq_pos k h; positivity
lemma eig_zero : eig (0 : Fin d → ℤ) = 0 := by simp [eig, normSq]

lemma cov_symm (v w : Mode d) : noiseCov v w = noiseCov w v := by
  unfold noiseCov
  by_cases h : v.1 ≠ 0 ∧ w.1 = -v.1
  · have h' : w.1 ≠ 0 ∧ v.1 = -w.1 := ⟨by rw [h.2]; simpa using h.1, by rw [h.2]; simp⟩
    rw [if_pos h, if_pos h']
    unfold leray
    rw [h.2, normSq_neg]
    simp only [Pi.neg_apply, Int.cast_neg, eq_comm]
    ring_nf
  · have h' : ¬ (w.1 ≠ 0 ∧ v.1 = -w.1) := by
      rintro ⟨h1, h2⟩; apply h
      exact ⟨by rw [h2]; simpa using h1, by rw [h2]; simp⟩
    rw [if_neg h, if_neg h']

lemma cov_eig (v w : Mode d) (h : noiseCov v w ≠ 0) : eig w.1 = eig v.1 := by
  unfold noiseCov at h
  split_ifs at h with h1
  · rw [h1.2, eig_neg]
  · exact absurd rfl h

lemma gc_symm (v w : Mode d) : gc v w = gc w v := by
  unfold gc
  by_cases h : noiseCov v w = 0
  · rw [cov_symm w v, h]; simp
  · rw [cov_symm w v, cov_eig v w h]

lemma heat_X (v : Mode d) : heatGen (MvPolynomial.X v) = (-(eig v.1 : ℂ)) • (MvPolynomial.X v : MvPolynomial (Mode d) ℂ) := by
  classical
  rw [heat_eq {v} (MvPolynomial.X v) (by simp [MvPolynomial.vars_X])]
  unfold hT drift
  rw [MvPolynomial.mkDerivation_X]
  simp

lemma heat_X2 (v w : Mode d) : heatGen (MvPolynomial.X v * MvPolynomial.X w) =
    (-((eig v.1 : ℂ) + eig w.1)) • (MvPolynomial.X v * MvPolynomial.X w : MvPolynomial (Mode d) ℂ)
      + MvPolynomial.C (2 * gc v w) := by
  classical
  rw [heat_mul {v, w} _ _ (by simp [MvPolynomial.vars_X]) (by simp [MvPolynomial.vars_X]),
    heat_X, heat_X, gam_X _ _ _ (by simp) (by simp), gam_X _ _ _ (by simp) (by simp), gc_symm w v]
  simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_add, map_mul, two_mul]
  ring

/-- abstract white-noise expectation on cylinder functions -/
structure IsExp (E : MvPolynomial (Mode d) ℂ →ₗ[ℂ] ℂ) : Prop where
  one : E 1 = 1
  heat : ∀ F, E (heatGen F) = 0
  zero : ∀ (v : Mode d) F, v.1 = 0 → E (MvPolynomial.X v * F) = 0

variable {E : MvPolynomial (Mode d) ℂ →ₗ[ℂ] ℂ}

lemma IsExp.C (hE : IsExp E) (a : ℂ) : E (MvPolynomial.C a) = a := by
  have := E.map_smul a 1
  rw [hE.one, MvPolynomial.smul_eq_C_mul, mul_one] at this
  simpa using this

lemma IsExp.X1 (hE : IsExp E) (v : Mode d) : E (MvPolynomial.X v) = 0 := by
  by_cases h : v.1 = 0
  · simpa using hE.zero v 1 h
  · have := hE.heat (MvPolynomial.X v)
    rw [heat_X, E.map_smul, smul_eq_mul] at this
    have h2 : (eig v.1 : ℂ) ≠ 0 := by exact_mod_cast (eig_pos v.1 h).ne'
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd (neg_eq_zero.mp h3) h2
    · exact h3

lemma IsExp.X2 (hE : IsExp E) (v w : Mode d) :
    E (MvPolynomial.X v * MvPolynomial.X w) = (noiseCov v w : ℂ) := by
  by_cases h : v.1 = 0
  · rw [hE.zero v _ h]; simp [noiseCov, h]
  · have := hE.heat (MvPolynomial.X v * MvPolynomial.X w)
    rw [heat_X2, map_add, E.map_smul, smul_eq_mul, hE.C] at this
    have h1 := eig_pos v.1 h
    have h2 := eig_nonneg w.1
    have h3 : ((eig v.1 : ℂ) + eig w.1) ≠ 0 := by
      exact_mod_cast (by positivity : (0:ℝ) < eig v.1 + eig w.1).ne'
    have h4 : (eig v.1 + eig w.1) * (noiseCov v w : ℝ) = 2 * (eig v.1 * noiseCov v w) := by
      by_cases hc : noiseCov v w = 0
      · rw [hc]; simp
      · rw [cov_eig v w hc]; ring
    have h5 : ((eig v.1 : ℂ) + eig w.1) * (noiseCov v w : ℂ) = 2 * gc v w := by
      unfold gc; exact_mod_cast h4
    apply mul_left_cancel₀ h3
    rw [h5]; linear_combination (-1 : ℂ) * this

lemma IsExp.X3 (hE : IsExp E) (a b c : Mode d) :
    E (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c) = 0 := by
  classical
  by_cases h : a.1 = 0
  · rw [mul_assoc]; exact hE.zero a _ h
  · have := hE.heat (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c)
    have hv : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Mode d) ℂ).vars ⊆ {a, b, c} := by
      refine (MvPolynomial.vars_mul _ _).trans ?_
      simp [MvPolynomial.vars_X, Finset.insert_subset_iff]
    rw [heat_mul {a, b, c} _ _ hv (by simp [MvPolynomial.vars_X]), heat_X, heat_X2,
      gam_mul_left, gam_mul_right, gam_X _ _ _ (by simp) (by simp), gam_X _ _ _ (by simp) (by simp),
      gam_X _ _ _ (by simp) (by simp), gam_X _ _ _ (by simp) (by simp)] at this
    have e : (MvPolynomial.X a * MvPolynomial.X b * (-(eig c.1 : ℂ)) • (MvPolynomial.X c : MvPolynomial (Mode d) ℂ) + 
        MvPolynomial.X c * ((-((eig a.1 : ℂ) + eig b.1)) • (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Mode d) ℂ) + 
          MvPolynomial.C (2 * gc a b)) + 
        (MvPolynomial.X a * MvPolynomial.C (gc b c) + MvPolynomial.X b * MvPolynomial.C (gc a c)) + 
        (MvPolynomial.X a * MvPolynomial.C (gc c b) + MvPolynomial.X b * MvPolynomial.C (gc c a)))
        = (-((eig a.1 : ℂ) + eig b.1 + eig c.1)) • (MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c : MvPolynomial (Mode d) ℂ)
          + (2 * gc a b) • (MvPolynomial.X c : MvPolynomial (Mode d) ℂ) + (gc b c + gc c b) • (MvPolynomial.X a : MvPolynomial (Mode d) ℂ)
          + (gc a c + gc c a) • (MvPolynomial.X b : MvPolynomial (Mode d) ℂ) := by
      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_add]; ring
    rw [e] at this
    simp only [map_add, E.map_smul, hE.X1, smul_eq_mul, mul_zero, add_zero] at this
    have h1 := eig_pos a.1 h
    have h2 := eig_nonneg b.1
    have h2' := eig_nonneg c.1
    have h3 : ((eig a.1 : ℂ) + eig b.1 + eig c.1) ≠ 0 := by
      exact_mod_cast (by positivity : (0:ℝ) < eig a.1 + eig b.1 + eig c.1).ne'
    rcases mul_eq_zero.mp this with h4 | h4
    · exact absurd (neg_eq_zero.mp h4) h3
    · exact h4

lemma IsExp.X4 (hE : IsExp E) (a b c e : Mode d) :
    E ((MvPolynomial.X a * MvPolynomial.X b) * (MvPolynomial.X c * MvPolynomial.X e)) =
      noiseCov a b * noiseCov c e + noiseCov a c * noiseCov b e + noiseCov a e * noiseCov b c := by
  classical
  by_cases h : a.1 = 0
  · rw [mul_assoc, hE.zero a _ h]; simp [noiseCov, h]
  · have := hE.heat ((MvPolynomial.X a * MvPolynomial.X b) * (MvPolynomial.X c * MvPolynomial.X e))
    have hv : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Mode d) ℂ).vars ⊆ {a, b, c, e} := by
      refine (MvPolynomial.vars_mul _ _).trans ?_
      simp [MvPolynomial.vars_X, Finset.insert_subset_iff]
    have hv' : (MvPolynomial.X c * MvPolynomial.X e : MvPolynomial (Mode d) ℂ).vars ⊆ {a, b, c, e} := by
      refine (MvPolynomial.vars_mul _ _).trans ?_
      simp [MvPolynomial.vars_X, Finset.insert_subset_iff]
    rw [heat_mul {a, b, c, e} _ _ hv hv', heat_X2, heat_X2] at this
    simp only [gam_mul_left, gam_mul_right] at this
    rw [gam_X _ a c (by simp) (by simp), gam_X _ a e (by simp) (by simp),
      gam_X _ b c (by simp) (by simp), gam_X _ b e (by simp) (by simp),
      gam_X _ c a (by simp) (by simp), gam_X _ c b (by simp) (by simp),
      gam_X _ e a (by simp) (by simp), gam_X _ e b (by simp) (by simp),
      gc_symm c a, gc_symm c b, gc_symm e a, gc_symm e b] at this
    have e1 : ((MvPolynomial.X a * MvPolynomial.X b *
              (-((eig c.1 : ℂ) + (eig e.1)) • (MvPolynomial.X c * MvPolynomial.X e) + MvPolynomial.C (2 * gc c e)) +
            MvPolynomial.X c * MvPolynomial.X e *
              (-((eig a.1 : ℂ) + (eig b.1)) • (MvPolynomial.X a * MvPolynomial.X b) + MvPolynomial.C (2 * gc a b)) +
          (MvPolynomial.X c *
              (MvPolynomial.X a * MvPolynomial.C (gc b e) + MvPolynomial.X b * MvPolynomial.C (gc a e)) +
            MvPolynomial.X e *
              (MvPolynomial.X a * MvPolynomial.C (gc b c) + MvPolynomial.X b * MvPolynomial.C (gc a c))) +
        (MvPolynomial.X a * (MvPolynomial.X c * MvPolynomial.C (gc b e) + MvPolynomial.X e * MvPolynomial.C (gc b c)) +
          MvPolynomial.X b *
            (MvPolynomial.X c * MvPolynomial.C (gc a e) + MvPolynomial.X e * MvPolynomial.C (gc a c)))) : MvPolynomial (Mode d) ℂ)
        = (-((eig a.1 : ℂ) + eig b.1 + eig c.1 + eig e.1)) • ((MvPolynomial.X a * MvPolynomial.X b) * (MvPolynomial.X c * MvPolynomial.X e) : MvPolynomial (Mode d) ℂ)
          + (2 * gc c e) • (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Mode d) ℂ) 
          + (2 * gc a b) • (MvPolynomial.X c * MvPolynomial.X e : MvPolynomial (Mode d) ℂ)
          + (2 * gc b e) • (MvPolynomial.X a * MvPolynomial.X c : MvPolynomial (Mode d) ℂ)
          + (2 * gc a e) • (MvPolynomial.X b * MvPolynomial.X c : MvPolynomial (Mode d) ℂ)
          + (2 * gc b c) • (MvPolynomial.X a * MvPolynomial.X e : MvPolynomial (Mode d) ℂ)
          + (2 * gc a c) • (MvPolynomial.X b * MvPolynomial.X e : MvPolynomial (Mode d) ℂ) := by
      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_add, map_mul, map_ofNat]; ring
    rw [e1] at this
    simp only [map_add, E.map_smul, hE.X2, smul_eq_mul] at this
    have h1 := eig_pos a.1 h
    have h2 := eig_nonneg b.1
    have h2' := eig_nonneg c.1
    have h2'' := eig_nonneg e.1
    have h3 : ((eig a.1 : ℂ) + eig b.1 + eig c.1 + eig e.1) ≠ 0 := by
      exact_mod_cast (by positivity : (0:ℝ) < eig a.1 + eig b.1 + eig c.1 + eig e.1).ne'
    have key : ∀ x y z w : Mode d, 
        2 * gc x y * (noiseCov z w : ℂ) + 2 * gc z w * (noiseCov x y : ℂ) =
          ((eig x.1 : ℂ) + eig y.1 + eig z.1 + eig w.1) * (noiseCov x y * noiseCov z w) := by
      intro x y z w
      unfold gc
      by_cases h5 : noiseCov x y = 0
      · rw [h5]; simp
      by_cases h6 : noiseCov z w = 0
      · rw [h6]; simp
      rw [cov_eig x y h5, cov_eig z w h6]; push_cast; ring
    apply mul_left_cancel₀ h3
    linear_combination (-1 : ℂ) * this + key a b c e + key a c b e + key a e b c
end LLNS

end PartPA

section PartPD
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}

/-- real analysis: the Laplace transform of an integrated relation -/
lemma laplace_rel (c m : ℝ → ℂ) (M M' : ℝ) (hm : ∀ t, 0 ≤ t → ‖m t‖ ≤ M)
    (hmc : ContinuousOn m (Set.Ici 0)) (hc' : ∀ t, 0 ≤ t → ‖c t‖ ≤ M')
    (hc : ∀ t, 0 ≤ t → c t = c 0 + ∫ r in (0:ℝ)..t, m r) :
    ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (c t - m t) = c 0 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0 le_rfl)
  have hint : ∀ t, 0 ≤ t → IntervalIntegrable m volume 0 t := fun t ht =>
    (hmc.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hder : ∀ t ∈ Set.Ioi (0:ℝ), HasDerivAt c (m t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => c 0 + ∫ r in (0:ℝ)..t, m r) (m t) t := by
      apply HasDerivAt.const_add
      apply intervalIntegral.integral_hasDerivAt_right (hint t (le_of_lt ht))
      · exact (hmc.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht
      · exact (hmc t (Set.mem_Ici.mpr (le_of_lt ht))).continuousAt (Ici_mem_nhds ht)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hc s (le_of_lt hs)
  have hccont : ContinuousOn c (Set.Ici 0) := by
    have : ContinuousOn (fun t => c 0 + ∫ r in (0:ℝ)..t, m r) (Set.Ici 0) := by
      apply ContinuousOn.add continuousOn_const
      intro t ht
      have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := m) (a := 0) (b₁ := 0) (b₂ := t + 1)
        (hint (t+1) (by linarith [Set.mem_Ici.mp ht])) (by simp [Set.uIcc_of_le (show (0:ℝ) ≤ t+1 by linarith [Set.mem_Ici.mp ht])]; linarith [Set.mem_Ici.mp ht])
      rw [Set.uIcc_of_le (show (0:ℝ) ≤ t+1 by linarith [Set.mem_Ici.mp ht])] at this
      have h2 := this t ⟨ht, by linarith⟩
      refine h2.mono_of_mem_nhdsWithin ?_
      rw [← Set.Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    exact this.congr fun t ht => hc t ht
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (Real.exp (-t) : ℂ)) (-(Real.exp (-t) : ℂ)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-(Real.exp (-t))) t := by
      have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at this
      exact this
    have := h1.ofReal_comp
    rw [Complex.ofReal_neg] at this
    exact this
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t => -((Real.exp (-t) : ℂ) * c t)) (f' := fun t => (Real.exp (-t) : ℂ) * (c t - m t)) ?_ ?_ ?_ ?_
  · rw [hmain]; simp
  · apply ContinuousWithinAt.neg
    exact (hexp 0).continuousAt.continuousWithinAt.mul (hccont 0 (by simp))
  · intro t ht
    have := ((hexp t).mul (hder t ht)).neg
    have e : (Real.exp (-t) : ℂ) * (c t - m t) = -(-(Real.exp (-t) : ℂ) * c t + (Real.exp (-t) : ℂ) * m t) := by ring
    rw [e]; exact this
  · have hb : IntegrableOn (fun t : ℝ => Real.exp (-t) * (M' + M)) (Set.Ioi 0) := by
      have := (integrableOn_exp_neg_Ioi 0).mul_const (M' + M)
      exact this
    refine Integrable.mono' hb ?_ ?_
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply ContinuousOn.mul
      · exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn
      · exact (hccont.mono Set.Ioi_subset_Ici_self).sub (hmc.mono Set.Ioi_subset_Ici_self)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (norm_sub_le _ _).trans (add_le_add (hc' t (le_of_lt ht)) (hm t (le_of_lt ht)))
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun t : ℝ => Real.exp (-t) * M') atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).mul_const M'
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h0
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hc' t ht) (Real.exp_pos _).le

section sol
variable {Ω : Type*} [MeasurableSpace Ω] {ν c : ℝ} {N : ℕ} {P : Measure Ω} {u : ℝ → Ω → Mode d → ℂ}

/-- value of a cylinder function -/
noncomputable def ev (u : ℝ → Ω → Mode d → ℂ) (t : ℝ) (F : MvPolynomial (Mode d) ℂ) (ω : Ω) : ℂ :=
  MvPolynomial.eval (u t ω) F

lemma ev_mul (t : ℝ) (F G : MvPolynomial (Mode d) ℂ) (ω : Ω) : ev u t (F * G) ω = ev u t F ω * ev u t G ω := by
  simp [ev]
lemma ev_add (t : ℝ) (F G : MvPolynomial (Mode d) ℂ) (ω : Ω) : ev u t (F + G) ω = ev u t F ω + ev u t G ω := by
  simp [ev]

lemma eval_meas (F : MvPolynomial (Mode d) ℂ) : Measurable fun x : Mode d → ℂ => MvPolynomial.eval x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (measurable_pi_apply i)

lemma ev_meas (S : StationarySolution ν c N P u) (t : ℝ) (F : MvPolynomial (Mode d) ℂ) : Measurable (ev u t F) :=
  (eval_meas F).comp (S.meas t)

lemma ev_cont (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) (ω : Ω) :
    Continuous fun t => ev u t F ω := by
  unfold ev
  induction F using MvPolynomial.induction_on with
  | C a => simp; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (S.cont ω i)

lemma coord_re_law (S : StationarySolution ν c N P u) (t : ℝ) (ht : 0 ≤ t) (v : Mode d) :
    ∃ V, P.map (fun ω => 2 * (u t ω v).re) = gaussianReal 0 V := by
  classical
  have h := S.whiteNoise t ht (Finsupp.single v 1 + Finsupp.single (-v.1, v.2) 1) ?_
  · refine ⟨_, Eq.trans (congrArg (fun f => P.map f) (funext fun ω => ?_)) h⟩
    · symm
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), S.real t ω v.1 v.2]
      simp; ring
  · intro k j
    obtain ⟨k0, j0⟩ := v
    simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, map_add, neg_inj]
    have e1 : (k0 = -k ∧ j0 = j) ↔ (-k0 = k ∧ j0 = j) := by rw [neg_eq_iff_eq_neg]
    simp only [e1, apply_ite (starRingEnd ℂ), map_one, map_zero]; ring

lemma coord_im_law (S : StationarySolution ν c N P u) (t : ℝ) (ht : 0 ≤ t) (v : Mode d) :
    ∃ V, P.map (fun ω => -2 * (u t ω v).im) = gaussianReal 0 V := by
  classical
  have h := S.whiteNoise t ht (Finsupp.single v Complex.I + Finsupp.single (-v.1, v.2) (-Complex.I)) ?_
  · refine ⟨_, Eq.trans (congrArg (fun f => P.map f) (funext fun ω => ?_)) h⟩
    · symm
      rw [Finsupp.sum_add_index' (by simp) (by intros; ring), Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp), S.real t ω v.1 v.2]
      simp; ring
  · intro k j
    obtain ⟨k0, j0⟩ := v
    simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, map_add, neg_inj]
    have e1 : (k0 = -k ∧ j0 = j) ↔ (-k0 = k ∧ j0 = j) := by rw [neg_eq_iff_eq_neg]
    simp only [e1, apply_ite (starRingEnd ℂ), map_neg, map_zero, Complex.conj_I, neg_neg]; ring

lemma memLp_of_gauss {X : Ω → ℝ} (hX : Measurable X) {V} (h : P.map X = gaussianReal 0 V) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp X p P := by
  have := memLp_id_gaussianReal' (μ := 0) (v := V) p hp
  rw [← h] at this
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp this

lemma coord_memLp (S : StationarySolution ν c N P u) (t : ℝ) (ht : 0 ≤ t) (v : Mode d) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω => u t ω v) p P := by
  have hm : Measurable fun ω => u t ω v := (measurable_pi_apply v).comp (S.meas t)
  obtain ⟨V, hV⟩ := coord_re_law S t ht v
  obtain ⟨W, hW⟩ := coord_im_law S t ht v
  have h1 := (memLp_of_gauss ((Complex.measurable_re.comp hm).const_mul 2) hV p hp).const_mul (1/2)
  have h2 := (memLp_of_gauss ((Complex.measurable_im.comp hm).const_mul (-2)) hW p hp).const_mul (-1/2)
  have h3 : MemLp (fun ω => ((u t ω v).re : ℂ)) p P := by
    refine (h1.ofReal (K := ℂ)).congr_norm ?_ ?_
    · exact (Complex.measurable_ofReal.comp (Complex.measurable_re.comp hm)).aestronglyMeasurable
    · filter_upwards with ω; simp
  have h4 : MemLp (fun ω => ((u t ω v).im : ℂ)) p P := by
    refine (h2.ofReal (K := ℂ)).congr_norm ?_ ?_
    · exact (Complex.measurable_ofReal.comp (Complex.measurable_im.comp hm)).aestronglyMeasurable
    · filter_upwards with ω; simp
  have h5 := h3.add (h4.const_mul Complex.I)
  convert h5 using 1
  funext ω
  simp only [Pi.add_apply]
  rw [mul_comm]; exact (Complex.re_add_im _).symm

lemma ev_memLp (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ (p : ℝ≥0∞), p ≠ ∞ → MemLp (ev u t F) p P := by
  have := S.prob
  unfold ev
  induction F using MvPolynomial.induction_on with
  | C a => intro p _; simpa using memLp_const a
  | add f g hf hg => intro p hp; simp only [map_add]; exact (hf p hp).add (hg p hp)
  | mul_X f i hf =>
    intro p hp
    have h1 := hf (2 * p) (ENNReal.mul_ne_top (by simp) hp)
    have h2 := coord_memLp S t ht i (2 * p) (ENNReal.mul_ne_top (by simp) hp)
    have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
      rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
    have h3 := h2.mul h1 (p := 2 * p) (q := 2 * p) (r := p)
    simp only [map_mul, MvPolynomial.eval_X]; exact h3

lemma ev_int (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (ev u t F) P := memLp_one_iff_integrable.mp (ev_memLp S F t ht 1 (by simp))

lemma ev_int2 (S : StationarySolution ν c N P u) (F G : MvPolynomial (Mode d) ℂ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ω => ev u s F ω * ev u t G ω) P :=
  (ev_memLp S F s hs 2 (by simp)).integrable_mul (ev_memLp S G t ht 2 (by simp))

/-- two-point stationarity -/
lemma stat2 {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (S : StationarySolution ν c N P u) (φ : (Mode d → ℂ) → (Mode d → ℂ) → B)
    (hφ : Measurable (Function.uncurry φ)) (s t h : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hh : 0 ≤ h) :
    ∫ ω, φ (u (s + h) ω) (u (t + h) ω) ∂P = ∫ ω, φ (u s ω) (u t ω) ∂P := by
  have h1 := S.stationary 2 ![s, t] h (by intro i; fin_cases i <;> simp [hs, ht]) hh
  have h0 : Measurable fun x : Fin 2 → Mode d → ℂ => (x 0, x 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hg : Measurable fun x : Fin 2 → Mode d → ℂ => φ (x 0) (x 1) := hφ.comp h0
  have m1 : Measurable fun ω (i : Fin 2) => u (![s, t] i + h) ω := measurable_pi_lambda _ fun i => S.meas _
  have m2 : Measurable fun ω (i : Fin 2) => u (![s, t] i) ω := measurable_pi_lambda _ fun i => S.meas _
  have e1 := integral_map (μ := P) m1.aemeasurable (f := fun x : Fin 2 → Mode d → ℂ => φ (x 0) (x 1)) hg.aestronglyMeasurable
  have e2 := integral_map (μ := P) m2.aemeasurable (f := fun x : Fin 2 → Mode d → ℂ => φ (x 0) (x 1)) hg.aestronglyMeasurable
  rw [h1] at e1
  rw [e1] at e2
  simpa using e2

end sol
end LLNS

end PartPD

section PartPE
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {ν c : ℝ} {N : ℕ} {P : Measure Ω} {u : ℝ → Ω → Mode d → ℂ}

/-- admissible test functions of the field at one time -/
structure Adm (P : Measure Ω) (u : ℝ → Ω → Mode d → ℂ) (g : (Mode d → ℂ) → ℂ) : Prop where
  meas : Measurable g
  l2 : ∀ t, 0 ≤ t → MemLp (fun ω => g (u t ω)) 2 P
  cont : ∀ ω, Continuous fun t => g (u t ω)

lemma adm_poly (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) :
    Adm P u (fun x => MvPolynomial.eval x F) :=
  ⟨eval_meas F, fun t ht => ev_memLp S F t ht 2 (by simp), fun ω => ev_cont S F ω⟩

lemma adm_re {g : (Mode d → ℂ) → ℂ} (h : Adm P u g) : Adm P u (fun x => ((g x).re : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (Complex.measurable_re.comp h.meas), fun t ht => ?_, fun ω => ?_⟩
  · exact ((h.l2 t ht).re).ofReal
  · exact Complex.continuous_ofReal.comp (Complex.continuous_re.comp (h.cont ω))

/-- correlation -/
noncomputable def cor (P : Measure Ω) (u : ℝ → Ω → Mode d → ℂ) (f g : (Mode d → ℂ) → ℂ) (s t : ℝ) : ℂ :=
  ∫ ω, f (u s ω) * g (u t ω) ∂P

lemma adm_int {f g : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (hg : Adm P u g) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Integrable (fun ω => f (u s ω) * g (u t ω)) P := (hf.l2 s hs).integrable_mul (hg.l2 t ht)

lemma adm_sq (S : StationarySolution ν c N P u) {f : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, ‖f (u t ω)‖ ^ 2 ∂P = ∫ ω, ‖f (u 0 ω)‖ ^ 2 ∂P := by
  have := stat2 S (fun x _ => ‖f x‖ ^ 2) ((hf.meas.comp measurable_fst).norm.pow_const 2) 0 0 t le_rfl le_rfl ht
  simpa using this

/-- uniform bound -/
noncomputable def bd (P : Measure Ω) (u : ℝ → Ω → Mode d → ℂ) (f g : (Mode d → ℂ) → ℂ) : ℝ :=
  (∫ ω, ‖f (u 0 ω)‖ ^ 2 ∂P) + ∫ ω, ‖g (u 0 ω)‖ ^ 2 ∂P

lemma norm_bd (S : StationarySolution ν c N P u) {f g : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (hg : Adm P u g)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, ‖f (u s ω) * g (u t ω)‖ ∂P ≤ bd P u f g := by
  unfold bd
  rw [← adm_sq S hf s hs, ← adm_sq S hg t ht, ← integral_add]
  · apply integral_mono (adm_int hf hg s t hs ht).norm
    · exact ((hf.l2 s hs).integrable_norm_pow (by simp)).add ((hg.l2 t ht).integrable_norm_pow (by simp))
    · intro ω
      simp only [norm_mul]
      nlinarith [sq_nonneg (‖f (u s ω)‖ - ‖g (u t ω)‖), norm_nonneg (f (u s ω)), norm_nonneg (g (u t ω))]
  · exact (hf.l2 s hs).integrable_norm_pow (by simp)
  · exact (hg.l2 t ht).integrable_norm_pow (by simp)

lemma cor_bd (S : StationarySolution ν c N P u) {f g : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (hg : Adm P u g)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : ‖cor P u f g s t‖ ≤ bd P u f g :=
  (norm_integral_le_integral_norm _).trans (norm_bd S hf hg s t hs ht)

lemma adm_jm (S : StationarySolution ν c N P u) {f : (Mode d → ℂ) → ℂ} (hf : Adm P u f) :
    StronglyMeasurable fun p : Ω × ℝ => f (u p.2 p.1) := by
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := fun t ω => f (u t ω))
    (fun ω => hf.cont ω) (fun t => (hf.meas.comp (S.meas t)).stronglyMeasurable)
  exact h.comp_measurable measurable_swap

lemma prod_int (S : StationarySolution ν c N P u) {f g : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (hg : Adm P u g)
    (a b s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) :
    Integrable (fun p : Ω × ℝ => f (u p.2 p.1) * g (u s p.1)) (P.prod (volume.restrict (Set.Ioc a b))) := by
  have := S.prob
  have hm : StronglyMeasurable (fun p : Ω × ℝ => f (u p.2 p.1) * g (u s p.1)) :=
    (adm_jm S hf).mul ((hg.meas.comp (S.meas s)).comp measurable_fst).stronglyMeasurable
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact adm_int hf hg r s (ha.trans hr.1.le) hs
  · refine Integrable.mono' (integrable_const (bd P u f g)) ?_ ?_
    · exact (hm.norm.aestronglyMeasurable (μ := P.prod (volume.restrict (Set.Ioc a b)))).prod_swap.integral_prod_right'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact norm_bd S hf hg r s (ha.trans hr.1.le) hs

lemma adm_one (S : StationarySolution ν c N P u) : Adm P u (fun _ => 1) := by
  have := S.prob
  exact ⟨measurable_const, fun _ _ => memLp_const _, fun _ => continuous_const⟩

lemma fub (S : StationarySolution ν c N P u) {f g : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (hg : Adm P u g)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Integrable (fun ω => (∫ r in (0:ℝ)..t, f (u r ω)) * g (u s ω)) P ∧
    ∫ ω, (∫ r in (0:ℝ)..t, f (u r ω)) * g (u s ω) ∂P = ∫ r in (0:ℝ)..t, cor P u f g r s ∧
    IntervalIntegrable (fun r => cor P u f g r s) volume 0 t := by
  have := S.prob
  have h := prod_int S hf hg 0 t s le_rfl hs
  have e : ∀ ω, (∫ r in (0:ℝ)..t, f (u r ω)) * g (u s ω) = ∫ r in Set.Ioc 0 t, f (u r ω) * g (u s ω) := by
    intro ω
    rw [intervalIntegral.integral_of_le ht, integral_mul_const]
  refine ⟨?_, ?_, ?_⟩
  · simp only [e]; exact h.integral_prod_left
  · simp only [e]
    rw [intervalIntegral.integral_of_le ht]
    exact integral_integral_swap h
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact h.integral_prod_right

/-- a variable with zero conditional expectation is orthogonal to the past -/
lemma orth {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ) (X g : Ω → ℂ) (hX : Integrable X P)
    (h0 : P[X | m] =ᵐ[P] 0) (hg : StronglyMeasurable[m] g) (hXg : Integrable (fun ω => X ω * g ω) P) :
    ∫ ω, X ω * g ω ∂P = 0 := by
  have h1 := condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.mul ℝ ℂ) hg (by simpa using hXg) hX
  rw [← integral_condExp hm]
  apply integral_eq_zero_of_ae
  have h2 : (P[fun ω => X ω * g ω | m]) =ᵐ[P] fun ω => (P[X | m]) ω * g ω := by simpa using h1
  filter_upwards [h2, h0] with ω a b
  rw [a, b]; simp

lemma fwd (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g)
    (t : ℝ) (ht : 0 ≤ t) :
    cor P u (fun x => MvPolynomial.eval x F) g t 0 = cor P u (fun x => MvPolynomial.eval x F) g 0 0 +
      ∫ r in (0:ℝ)..t, cor P u (fun x => MvPolynomial.eval x (gen ν c N F)) g r 0 := by
  have := S.prob
  have hF := adm_poly S F
  have hL := adm_poly S (gen ν c N F)
  obtain ⟨i1, i2, _⟩ := fub S hL hg t 0 ht le_rfl
  have i3 := (fub S hL (adm_one S) t 0 ht le_rfl).1
  simp only [mul_one] at i3
  have hm : (⨆ r ∈ Set.Icc (0:ℝ) 0, MeasurableSpace.comap (u r) inferInstance) ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (S.meas r).comap_le
  have hgm : StronglyMeasurable[⨆ r ∈ Set.Icc (0:ℝ) 0, MeasurableSpace.comap (u r) inferInstance] fun ω => g (u 0 ω) := by
    apply Measurable.stronglyMeasurable
    refine hg.meas.comp (measurable_iff_comap_le.mpr ?_)
    exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc (0:ℝ) 0) => MeasurableSpace.comap (u r) inferInstance) 0 (by simp) le_rfl
  have j1 := adm_int hF hg t 0 ht le_rfl
  have j2 := adm_int hF hg 0 0 le_rfl le_rfl
  have h := orth _ hm _ (fun ω => g (u 0 ω)) (((ev_int S F t ht).sub (ev_int S F 0 le_rfl)).sub i3)
    (S.forward F 0 t le_rfl ht) hgm (by
      have := (j1.sub j2).sub i1
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply, ev]; ring)
  have e : ∀ ω, ((ev u t F - ev u 0 F) - fun ω => ∫ r in (0:ℝ)..t, MvPolynomial.eval (u r ω) (gen ν c N F)) ω * g (u 0 ω)
      = (MvPolynomial.eval (u t ω) F * g (u 0 ω) - MvPolynomial.eval (u 0 ω) F * g (u 0 ω)) -
        (∫ r in (0:ℝ)..t, MvPolynomial.eval (u r ω) (gen ν c N F)) * g (u 0 ω) := by
    intro ω; simp only [Pi.sub_apply, ev]; ring
  simp only [e] at h
  have j12 : Integrable (fun ω => MvPolynomial.eval (u t ω) F * g (u 0 ω) - MvPolynomial.eval (u 0 ω) F * g (u 0 ω)) P := j1.sub j2
  rw [integral_sub j12 i1, integral_sub j1 j2, i2] at h
  unfold cor at h ⊢
  linear_combination h

lemma bwd (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g)
    (t : ℝ) (ht : 0 ≤ t) :
    cor P u (fun x => MvPolynomial.eval x F) g 0 t = cor P u (fun x => MvPolynomial.eval x F) g 0 0 +
      ∫ r in (0:ℝ)..t, cor P u (fun x => MvPolynomial.eval x (gen ν (-c) N F)) g 0 r := by
  have := S.prob
  have hF := adm_poly S F
  have hL := adm_poly S (gen ν (-c) N F)
  obtain ⟨i1, i2, _⟩ := fub S hL hg t t ht ht
  have i3 := (fub S hL (adm_one S) t 0 ht le_rfl).1
  simp only [mul_one] at i3
  have hm : (⨆ r ∈ Set.Ici t, MeasurableSpace.comap (u r) inferInstance) ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (S.meas r).comap_le
  have hgm : StronglyMeasurable[⨆ r ∈ Set.Ici t, MeasurableSpace.comap (u r) inferInstance] fun ω => g (u t ω) := by
    apply Measurable.stronglyMeasurable
    refine hg.meas.comp (measurable_iff_comap_le.mpr ?_)
    exact le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Ici t) => MeasurableSpace.comap (u r) inferInstance) t (by simp) le_rfl
  have j1 := adm_int hF hg 0 t le_rfl ht
  have j2 := adm_int hF hg t t ht ht
  have h := orth _ hm _ (fun ω => g (u t ω)) (((ev_int S F 0 le_rfl).sub (ev_int S F t ht)).sub i3)
    (S.backward F 0 t le_rfl ht) hgm (by
      have := (j1.sub j2).sub i1
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [Pi.sub_apply, ev]; ring)
  have e : ∀ ω, ((ev u 0 F - ev u t F) - fun ω => ∫ r in (0:ℝ)..t, MvPolynomial.eval (u r ω) (gen ν (-c) N F)) ω * g (u t ω)
      = (MvPolynomial.eval (u 0 ω) F * g (u t ω) - MvPolynomial.eval (u t ω) F * g (u t ω)) -
        (∫ r in (0:ℝ)..t, MvPolynomial.eval (u r ω) (gen ν (-c) N F)) * g (u t ω) := by
    intro ω; simp only [Pi.sub_apply, ev]; ring
  simp only [e] at h
  have j12 : Integrable (fun ω => MvPolynomial.eval (u 0 ω) F * g (u t ω) - MvPolynomial.eval (u t ω) F * g (u t ω)) P := j1.sub j2
  rw [integral_sub j12 i1, integral_sub j1 j2, i2] at h
  have s1 : ∫ ω, MvPolynomial.eval (u t ω) F * g (u t ω) ∂P = cor P u (fun x => MvPolynomial.eval x F) g 0 0 := by
    have := stat2 S (fun x y => MvPolynomial.eval x F * g y)
      ((hF.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)) 0 0 t le_rfl le_rfl ht
    simpa [cor] using this
  have s2 : ∫ r in (0:ℝ)..t, cor P u (fun x => MvPolynomial.eval x (gen ν (-c) N F)) g r t =
      ∫ r in (0:ℝ)..t, cor P u (fun x => MvPolynomial.eval x (gen ν (-c) N F)) g 0 r := by
    have e1 : ∀ r ∈ Set.uIcc 0 t, cor P u (fun x => MvPolynomial.eval x (gen ν (-c) N F)) g r t =
        (fun r => cor P u (fun x => MvPolynomial.eval x (gen ν (-c) N F)) g 0 r) (t - r) := by
      intro r hr
      rw [Set.uIcc_of_le ht] at hr
      have := stat2 S (fun x y => MvPolynomial.eval x (gen ν (-c) N F) * g y)
        ((hL.meas.comp measurable_fst).mul (hg.meas.comp measurable_snd)) 0 (t - r) r le_rfl (by linarith [hr.2]) hr.1
      simpa [cor] using this
    rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_comp_sub_left]
    simp
  rw [s1, s2] at h
  unfold cor at h ⊢
  linear_combination h

end LLNS

end PartPE

section PartPF
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {ν c : ℝ} {N : ℕ} {P : Measure Ω} {u : ℝ → Ω → Mode d → ℂ}

lemma prim_cont (m : ℝ → ℂ) (c0 : ℂ) (hint : ∀ t, 0 ≤ t → IntervalIntegrable m volume 0 t) :
    ContinuousOn (fun t => c0 + ∫ r in (0:ℝ)..t, m r) (Set.Ici 0) := by
  apply ContinuousOn.add continuousOn_const
  intro t ht
  have ht' : (0:ℝ) ≤ t := ht
  have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (f := m) (a := 0) (b₁ := 0) (b₂ := t + 1)
    (hint (t+1) (by linarith)) (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  rw [Set.uIcc_of_le (show (0:ℝ) ≤ t+1 by linarith)] at this
  have h2 := this t ⟨ht, by linarith⟩
  refine h2.mono_of_mem_nhdsWithin ?_
  rw [← Set.Ici_inter_Iic]
  exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))

lemma cor_comm (f g : (Mode d → ℂ) → ℂ) (s t : ℝ) : cor P u f g s t = cor P u g f t s := by
  unfold cor; simp only [mul_comm]

lemma contF (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ContinuousOn (fun t => cor P u (fun x => MvPolynomial.eval x F) g t 0) (Set.Ici 0) := by
  refine (prim_cont _ (cor P u (fun x => MvPolynomial.eval x F) g 0 0) fun t ht => 
    (fub S (adm_poly S (gen ν c N F)) hg t 0 ht le_rfl).2.2).congr fun t ht => fwd S F hg t ht

lemma contB (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ContinuousOn (fun t => cor P u (fun x => MvPolynomial.eval x F) g 0 t) (Set.Ici 0) := by
  refine (prim_cont _ (cor P u (fun x => MvPolynomial.eval x F) g 0 0) fun t ht => ?_).congr fun t ht => bwd S F hg t ht
  have := (fub S hg (adm_poly S (gen ν (-c) N F)) t 0 ht le_rfl).2.2
  simpa only [cor_comm g] using this

lemma lapF (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (fun x => MvPolynomial.eval x F) g t 0 -
      cor P u (fun x => MvPolynomial.eval x (gen ν c N F)) g t 0) = cor P u (fun x => MvPolynomial.eval x F) g 0 0 :=
  laplace_rel _ _ _ _ (fun t ht => cor_bd S (adm_poly S _) hg t 0 ht le_rfl) (contF S _ hg)
    (fun t ht => cor_bd S (adm_poly S _) hg t 0 ht le_rfl) (fun t ht => fwd S F hg t ht)

lemma lapB (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (fun x => MvPolynomial.eval x F) g 0 t -
      cor P u (fun x => MvPolynomial.eval x (gen ν (-c) N F)) g 0 t) = cor P u (fun x => MvPolynomial.eval x F) g 0 0 :=
  laplace_rel _ _ _ _ (fun t ht => cor_bd S (adm_poly S _) hg 0 t le_rfl ht) (contB S _ hg)
    (fun t ht => cor_bd S (adm_poly S _) hg 0 t le_rfl ht) (fun t ht => bwd S F hg t ht)

lemma exp_int (r : ℝ → ℂ) (M : ℝ) (hr : ContinuousOn r (Set.Ici 0)) (hM : ∀ t, 0 ≤ t → ‖r t‖ ≤ M) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * r t) (Set.Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => Real.exp (-t) * M) (Set.Ioi 0) := (integrableOn_exp_neg_Ioi 0).mul_const M
  refine Integrable.mono' hb ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn).mul
      (hr.mono Set.Ioi_subset_Ici_self)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM t (le_of_lt ht)) (Real.exp_pos _).le

/-- white-noise expectation -/
noncomputable def EE (S : StationarySolution ν c N P u) : MvPolynomial (Mode d) ℂ →ₗ[ℂ] ℂ where
  toFun F := ∫ ω, MvPolynomial.eval (u 0 ω) F ∂P
  map_add' F G := by
    simp only [map_add]
    exact integral_add (ev_int S F 0 le_rfl) (ev_int S G 0 le_rfl)
  map_smul' a F := by
    simp only [MvPolynomial.smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul _ _

lemma EE_mul (S : StationarySolution ν c N P u) (F G : MvPolynomial (Mode d) ℂ) :
    cor P u (fun x => MvPolynomial.eval x F) (fun x => MvPolynomial.eval x G) 0 0 = EE S (F * G) := by
  simp [cor, EE]

lemma EE_gen (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) : EE S (gen ν c N F) = 0 := by
  have h := fwd S F (adm_one S) 1 zero_le_one
  have h1 : ∀ (G : MvPolynomial (Mode d) ℂ) (t : ℝ), 0 ≤ t → cor P u (fun x => MvPolynomial.eval x G) (fun _ => 1) t 0 = EE S G := by
    intro G t ht
    have := stat2 S (fun x _ => MvPolynomial.eval x G) ((eval_meas G).comp measurable_fst) 0 0 t le_rfl le_rfl ht
    simpa [cor, EE] using this
  rw [h1 F 1 zero_le_one, h1 F 0 le_rfl, intervalIntegral.integral_congr (g := fun _ => EE S (gen ν c N F))] at h
  · simpa using h
  · intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact h1 _ r hr.1

lemma EE_gen' (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) : EE S (gen ν (-c) N F) = 0 := by
  have h := bwd S F (adm_one S) 1 zero_le_one
  have h1 : ∀ (G : MvPolynomial (Mode d) ℂ) (t : ℝ), cor P u (fun x => MvPolynomial.eval x G) (fun _ => 1) 0 t = EE S G := by
    intro G t
    simp [cor, EE]
  rw [h1 F 1, h1 F 0, intervalIntegral.integral_congr (g := fun _ => EE S (gen ν (-c) N F))] at h
  · simpa using h
  · intro r hr
    exact h1 _ r

lemma EE_split (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) :
    (ν : ℂ) * EE S (heatGen F) = 0 ∧ (c : ℂ) * EE S (MvPolynomial.mkDerivation ℂ (nonlin N) F) = 0 := by
  have h1 := EE_gen S F
  have h2 := EE_gen' S F
  unfold gen at h1 h2
  rw [map_sub, (EE S).map_smul, (EE S).map_smul, smul_eq_mul, smul_eq_mul] at h1 h2
  push_cast at h2
  constructor
  · linear_combination (h1 + h2) / 2
  · linear_combination (h2 - h1) / 2

lemma EE_isExp (S : StationarySolution ν c N P u) (hν : 0 < ν) : IsExp (EE S) := by
  have := S.prob
  refine ⟨?_, fun F => ?_, fun v F hv => ?_⟩
  · simp [EE]
  · have h1 := (EE_split S F).1
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (by exact_mod_cast hν.ne')
    · exact h
  · obtain ⟨k, j⟩ := v
    simp only at hv
    subst hv
    show ∫ ω, MvPolynomial.eval (u 0 ω) (MvPolynomial.X (0, j) * F) ∂P = 0
    simp [S.meanFree]

/-- positivity of the Laplace transform of an autocorrelation -/
lemma psd (S : StationarySolution ν c N P u) {f : (Mode d → ℂ) → ℂ} (hf : Adm P u f) (hre : ∀ x, (f x).im = 0) :
    0 ≤ ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (cor P u f f t 0).re := by
  have := S.prob
  set μ0 : Measure ℝ := volume.restrict (Set.Ioi 0) with hμ0
  set r : ℝ → ℝ → ℝ := fun s t => (cor P u f f s t).re with hr
  have hrr : ∀ x, f x = ((f x).re : ℂ) := fun x => Complex.ext (by simp) (by simp [hre x])
  set g : (Mode d → ℂ) → ℝ := fun x => (f x).re with hg
  have hrg : ∀ s t, r s t = ∫ ω, g (u s ω) * g (u t ω) ∂P := by
    intro s t
    have : cor P u f f s t = ((∫ ω, g (u s ω) * g (u t ω) ∂P : ℝ) : ℂ) := by
      unfold cor
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [hrr (u s ω), hrr (u t ω)]; simp [hg]
    simp only [hr, this, Complex.ofReal_re]
  have hgm : Measurable g := Complex.measurable_re.comp hf.meas
  have hgj : StronglyMeasurable fun p : Ω × ℝ => g (u p.2 p.1) :=
    Complex.continuous_re.comp_stronglyMeasurable (adm_jm S hf)
  have hsym : ∀ s t, r s t = r t s := by intro s t; rw [hrg, hrg]; simp only [mul_comm]
  have hstat : ∀ s τ, 0 ≤ s → 0 ≤ τ → r s (s + τ) = r τ 0 := by
    intro s τ hs hτ
    rw [hsym τ 0, hrg, hrg]
    have := stat2 S (fun x y => g x * g y) ((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)) 0 τ s le_rfl hτ hs
    simpa [add_comm] using this
  have hb : ∀ s t, 0 ≤ s → 0 ≤ t → ∫ ω, ‖g (u s ω) * g (u t ω)‖ ∂P ≤ bd P u f f := by
    intro s t hs ht
    refine le_trans (le_of_eq ?_) (norm_bd S hf hf s t hs ht)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hrr (u s ω), hrr (u t ω)]; simp [hg]
  have hgi : ∀ s t, 0 ≤ s → 0 ≤ t → Integrable (fun ω => g (u s ω) * g (u t ω)) P := by
    intro s t hs ht
    exact ((hf.l2 s hs).re).integrable_mul ((hf.l2 t ht).re)
  have hei : Integrable (fun t : ℝ => Real.exp (-t)) μ0 := integrableOn_exp_neg_Ioi 0
  -- triple integrability
  set H : Ω × (ℝ × ℝ) → ℝ := fun p => (Real.exp (-p.2.1) * g (u p.2.1 p.1)) * (Real.exp (-p.2.2) * g (u p.2.2 p.1)) with hH
  have hHm : StronglyMeasurable H := by
    have a1 : StronglyMeasurable fun p : Ω × (ℝ × ℝ) => g (u p.2.1 p.1) :=
      hgj.comp_measurable (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have a2 : StronglyMeasurable fun p : Ω × (ℝ × ℝ) => g (u p.2.2 p.1) :=
      hgj.comp_measurable (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have b1 : StronglyMeasurable fun p : Ω × (ℝ × ℝ) => Real.exp (-p.2.1) := by
      apply Measurable.stronglyMeasurable; fun_prop
    have b2 : StronglyMeasurable fun p : Ω × (ℝ × ℝ) => Real.exp (-p.2.2) := by
      apply Measurable.stronglyMeasurable; fun_prop
    exact (b1.mul a1).mul (b2.mul a2)
  have hpos : ∀ᵐ p : ℝ × ℝ ∂(μ0.prod μ0), 0 < p.1 ∧ 0 < p.2 := by
    rw [hμ0, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    exact hp
  have hHi : Integrable H (P.prod (μ0.prod μ0)) := by
    rw [integrable_prod_iff' hHm.aestronglyMeasurable]
    constructor
    · filter_upwards [hpos] with p hp
      have := (hgi p.1 p.2 hp.1.le hp.2.le).const_mul (Real.exp (-p.1) * Real.exp (-p.2))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp only [hH]; ring
    · refine Integrable.mono' ((hei.mul_prod hei).mul_const (bd P u f f)) ?_ ?_
      · exact (hHm.norm.aestronglyMeasurable (μ := P.prod (μ0.prod μ0))).prod_swap.integral_prod_right'
      · filter_upwards [hpos] with p hp
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        have e : ∀ ω, ‖H (ω, p)‖ = (Real.exp (-p.1) * Real.exp (-p.2)) * ‖g (u p.1 ω) * g (u p.2 ω)‖ := by
          intro ω
          simp only [hH, norm_mul, Real.norm_eq_abs, Real.abs_exp]; ring
        simp only [e]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hb p.1 p.2 hp.1.le hp.2.le) (by positivity)
  set Φ : ℝ × ℝ → ℝ := fun p => Real.exp (-p.1) * Real.exp (-p.2) * r p.1 p.2 with hΦ
  have hΦe : ∀ p, ∫ ω, H (ω, p) ∂P = Φ p := by
    intro p
    simp only [hΦ, hrg]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hH]; ring
  have hΦi : Integrable Φ (μ0.prod μ0) := by
    have := hHi.integral_prod_right
    simpa only [hΦe] using this
  have hJ : 0 ≤ ∫ p, Φ p ∂(μ0.prod μ0) := by
    have h1 : ∫ p, Φ p ∂(μ0.prod μ0) = ∫ ω, ∫ p, H (ω, p) ∂(μ0.prod μ0) ∂P := by
      simp only [← hΦe]
      exact (integral_integral_swap hHi).symm
    rw [h1]
    refine integral_nonneg fun ω => ?_
    simp only [hH]
    rw [integral_prod_mul (fun s : ℝ => Real.exp (-s) * g (u s ω)) (fun s : ℝ => Real.exp (-s) * g (u s ω))]
    exact mul_self_nonneg _
  -- half-plane computation
  set R := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * r t 0 with hR
  have half : ∀ s, 0 < s → ∫ t in Set.Ioi s, Φ (s, t) = Real.exp (-(2 * s)) * R := by
    intro s hs
    have e1 : ∫ t in Set.Ioi s, Φ (s, t) = ∫ τ in Set.Ioi (0:ℝ), Φ (s, s + τ) := by
      have := (measurePreserving_add_left volume s).setIntegral_preimage_emb (measurableEmbedding_addLeft s)
        (fun t => Φ (s, t)) (Set.Ioi s)
      rw [← this]
      congr 2
      ext x; simp
    rw [e1, hR, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
    simp only [hΦ]
    rw [hstat s τ hs.le (le_of_lt hτ), show Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) by rw [← Real.exp_add]; ring_nf,
      show -(s + τ) = -s + -τ by ring, Real.exp_add]; ring
  have hA : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have up : ∫ p in {p : ℝ × ℝ | p.1 < p.2}, Φ p ∂(μ0.prod μ0) = (1/2) * R := by
    rw [← integral_indicator hA, integral_prod _ (hΦi.indicator hA)]
    have : ∀ᵐ s ∂μ0, ∫ t, Set.indicator {p : ℝ × ℝ | p.1 < p.2} Φ (s, t) ∂μ0 = Real.exp (-(2 * s)) * R := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [← half s hs]
      have e2 : ∀ t, Set.indicator {p : ℝ × ℝ | p.1 < p.2} Φ (s, t) = Set.indicator (Set.Ioi s) (fun t => Φ (s, t)) t := by
        intro t; simp [Set.indicator, Set.mem_Ioi]
      simp only [e2]
      rw [integral_indicator measurableSet_Ioi, hμ0, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_self_of_subset_left (Set.Ioi_subset_Ioi (le_of_lt hs))]
    rw [integral_congr_ae this, integral_mul_const]
    congr 1
    have := integral_exp_mul_Ioi (a := (-2:ℝ)) (by norm_num) 0
    have e3 : ∀ s : ℝ, Real.exp (-(2 * s)) = Real.exp (-2 * s) := by intro s; ring_nf
    simp only [e3]; rw [this]; norm_num
  have lo : ∫ p in {p : ℝ × ℝ | p.1 < p.2}ᶜ, Φ p ∂(μ0.prod μ0) = (1/2) * R := by
    have sw : ∫ p in {p : ℝ × ℝ | p.1 < p.2}ᶜ, Φ p ∂(μ0.prod μ0) = ∫ p in {p : ℝ × ℝ | p.1 ≤ p.2}, Φ p ∂(μ0.prod μ0) := by
      rw [← integral_indicator hA.compl, ← integral_indicator (measurableSet_le measurable_fst measurable_snd),
        ← integral_prod_swap]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Set.indicator, Set.mem_compl_iff, Set.mem_setOf_eq, not_lt, Prod.fst_swap, Prod.snd_swap]
      split_ifs
      · simp only [hΦ, Prod.fst_swap, Prod.snd_swap]; rw [hsym p.2 p.1]; ring
      · rfl
    rw [sw, ← up]
    rw [← integral_indicator hA, ← integral_indicator (measurableSet_le measurable_fst measurable_snd),
      integral_prod _ (hΦi.indicator hA), integral_prod _ (hΦi.indicator (measurableSet_le measurable_fst measurable_snd))]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    refine integral_congr_ae ?_
    have : ∀ᵐ t ∂μ0, t ≠ s := by
      rw [hμ0]; exact ae_restrict_of_ae (Measure.ae_ne volume s)
    filter_upwards [this] with t ht
    simp only [Set.indicator, Set.mem_setOf_eq]
    have : s ≤ t ↔ s < t := ⟨fun h => lt_of_le_of_ne h (Ne.symm ht), le_of_lt⟩
    simp only [this]
  have tot := integral_add_compl hA hΦi
  rw [up, lo] at tot
  have : ∫ p, Φ p ∂(μ0.prod μ0) = R := by rw [← tot]; ring
  rw [this] at hJ
  exact hJ
end LLNS

end PartPF

section PartPI
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {ν c : ℝ} {N : ℕ} {P : Measure Ω} {u : ℝ → Ω → Mode d → ℂ}

/-- cylinder function as a function of the field -/
noncomputable def pf (F : MvPolynomial (Mode d) ℂ) : (Mode d → ℂ) → ℂ := fun x => MvPolynomial.eval x F

lemma adm_pf (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) : Adm P u (pf F) := adm_poly S F
lemma EE_mulp (S : StationarySolution ν c N P u) (F G : MvPolynomial (Mode d) ℂ) :
    cor P u (pf F) (pf G) 0 0 = EE S (F * G) := EE_mul S F G
lemma lapFp (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (pf F) g t 0 -
      cor P u (pf (gen ν c N F)) g t 0) = cor P u (pf F) g 0 0 := lapF S F hg
lemma lapBp (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (pf F) g 0 t -
      cor P u (pf (gen ν (-c) N F)) g 0 t) = cor P u (pf F) g 0 0 := lapB S F hg
lemma contFp (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ContinuousOn (fun t => cor P u (pf F) g t 0) (Set.Ici 0) := contF S F hg
lemma contBp (S : StationarySolution ν c N P u) (F : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g) :
    ContinuousOn (fun t => cor P u (pf F) g 0 t) (Set.Ici 0) := contB S F hg

lemma cor_sub (S : StationarySolution ν c N P u) (A B : MvPolynomial (Mode d) ℂ) {g : (Mode d → ℂ) → ℂ} (hg : Adm P u g)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : cor P u (pf (A - B)) g s t = cor P u (pf A) g s t - cor P u (pf B) g s t := by
  unfold cor
  rw [← integral_sub (adm_int (adm_pf S A) hg s t hs ht) (adm_int (adm_pf S B) hg s t hs ht)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [pf, map_sub]; ring

lemma cor_smul (a : ℂ) (A : MvPolynomial (Mode d) ℂ) (g : (Mode d → ℂ) → ℂ)
    (s t : ℝ) : cor P u (pf (a • A)) g s t = a * cor P u (pf A) g s t := by
  unfold cor
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [pf, MvPolynomial.smul_eval]; ring

/-- Laplace functional -/
noncomputable def LI (q : ℝ → ℂ) : ℂ := ∫ t in Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * q t

lemma LI_re (q : ℝ → ℂ) (h : IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * q t) (Set.Ioi 0)) :
    ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (q t).re = (LI q).re := by
  have := Complex.reCLM.integral_comp_comm h
  unfold LI
  rw [← Complex.reCLM_apply, ← this]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Complex.reCLM_apply, Complex.re_ofReal_mul]

theorem keyD (S : StationarySolution ν c N P u) (φ G : MvPolynomial (Mode d) ℂ)
    (hφ : ∀ t ω, (MvPolynomial.eval (u t ω) φ).im = 0) (hG : ∀ t ω, (MvPolynomial.eval (u t ω) G).im = 0)
    (hK : G - (ν : ℂ) • heatGen G = φ - gen ν (-c) N φ) :
    ((EE S (φ * φ)).re) ^ 2 ≤ (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (cor P u (pf φ) (pf φ) t 0).re) *
      (EE S (G * (φ - gen ν (-c) N φ))).re := by
  have := S.prob
  set F := G - gen ν c N G with hF
  set Fs := G - gen ν (-c) N G with hFs
  set K := φ - gen ν (-c) N φ with hKd
  have aφ : Adm P u (pf φ) := adm_pf S φ
  have aF : Adm P u (pf F) := adm_pf S F
  have aFr : Adm P u (fun x => ((pf F x).re : ℂ)) := adm_re aF
  have hFeq : F = (2:ℂ) • K - Fs := by
    rw [hF, hFs, ← hK]; unfold gen
    simp only [MvPolynomial.smul_eq_C_mul, Complex.ofReal_neg, map_neg, map_ofNat]; ring
  -- Laplace identities
  have L2 : LI (fun t => cor P u (pf F) (pf φ) t 0) = EE S (G * φ) := by
    rw [← EE_mulp S G φ, ← lapFp S G aφ]
    unfold LI
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have := cor_sub S G (gen ν c N G) aφ t 0 (le_of_lt ht) le_rfl
    simp only [hF]; rw [this]
  have L4 : LI (fun t => cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0) = cor P u (pf G) (fun x => ((pf F x).re : ℂ)) 0 0 := by
    have h := lapFp S G aFr
    rw [show cor P u (pf G) (fun x => ((pf F x).re : ℂ)) 0 0 = cor P u (pf G) (fun x => ((pf F x).re : ℂ)) 0 0 from rfl, ← h]
    unfold LI
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have := cor_sub S G (gen ν c N G) aFr t 0 (le_of_lt ht) le_rfl
    simp only [hF] at this ⊢; rw [this]
  have intB : ∀ A : MvPolynomial (Mode d) ℂ, IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * cor P u (pf A) (pf φ) 0 t) (Set.Ioi 0) :=
    fun A => exp_int _ _ (contBp S A aφ) (fun t ht => cor_bd S (adm_pf S A) aφ 0 t le_rfl ht)
  have L3 : LI (fun t => cor P u (pf φ) (pf F) t 0) = 2 * EE S (φ * φ) - EE S (G * φ) := by
    have h1 := lapBp S G aφ
    have h2 := lapBp S φ aφ
    rw [EE_mulp S] at h1 h2
    rw [← h1, ← h2, ← integral_const_mul]
    have e1 : ∀ t ∈ Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (pf φ) (pf φ) 0 t -
        cor P u (pf (gen ν (-c) N φ)) (pf φ) 0 t) = (Real.exp (-t) : ℂ) * cor P u (pf K) (pf φ) 0 t := by
      intro t ht; rw [hKd, cor_sub S _ _ aφ 0 t le_rfl (le_of_lt ht)]
    have e2 : ∀ t ∈ Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (pf G) (pf φ) 0 t -
        cor P u (pf (gen ν (-c) N G)) (pf φ) 0 t) = (Real.exp (-t) : ℂ) * cor P u (pf Fs) (pf φ) 0 t := by
      intro t ht; rw [hFs, cor_sub S _ _ aφ 0 t le_rfl (le_of_lt ht)]
    rw [setIntegral_congr_fun measurableSet_Ioi e2,
      setIntegral_congr_fun (g := fun t => (2:ℂ) * ((Real.exp (-t) : ℂ) * cor P u (pf K) (pf φ) 0 t)) measurableSet_Ioi (fun t ht => congrArg (fun z => (2:ℂ) * z) (e1 t ht)),
      ← integral_sub ((intB K).const_mul 2) (intB Fs)]
    unfold LI
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only
    rw [cor_comm, hFeq, cor_sub S _ _ aφ 0 t le_rfl (le_of_lt ht), cor_smul]; ring
  have i1 := exp_int _ _ (contFp S φ aφ) (fun t ht => cor_bd S aφ aφ t 0 ht le_rfl)
  have i2 := exp_int _ _ (contFp S F aφ) (fun t ht => cor_bd S aF aφ t 0 ht le_rfl)
  have i3 := exp_int _ _ (contFp S φ aF) (fun t ht => cor_bd S aφ aF t 0 ht le_rfl)
  have i4 := exp_int _ _ (contFp S F aFr) (fun t ht => cor_bd S aF aFr t 0 ht le_rfl)
  set X := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (cor P u (pf φ) (pf φ) t 0).re with hX
  have L1 : X = (LI (fun t => cor P u (pf φ) (pf φ) t 0)).re := LI_re _ i1
  -- the quadratic form in r
  have quad : ∀ r : ℝ, 0 ≤ (cor P u (pf G) (fun x => ((pf F x).re : ℂ)) 0 0).re * (r * r) + (2 * (EE S (φ * φ)).re) * r + X := by
    intro r
    have af : Adm P u (fun x => ((pf (φ + (r:ℂ) • F) x).re : ℂ)) := adm_re (adm_pf S _)
    have h0 := psd S af (fun x => by simp)
    have e : ∀ t ∈ Set.Ioi (0:ℝ), Real.exp (-t) * (cor P u (fun x => ((pf (φ + (r:ℂ) • F) x).re : ℂ)) (fun x => ((pf (φ + (r:ℂ) • F) x).re : ℂ)) t 0).re =
        Real.exp (-t) * ((cor P u (pf φ) (pf φ) t 0 + r * cor P u (pf F) (pf φ) t 0 + r * cor P u (pf φ) (pf F) t 0 +
          r * r * cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0).re) := by
      intro t ht
      have ht' : (0:ℝ) ≤ t := le_of_lt ht
      congr 1
      have j1 := adm_int aφ aφ t 0 ht' le_rfl
      have j2 := (adm_int aF aφ t 0 ht' le_rfl).const_mul (r:ℂ)
      have j3 := (adm_int aφ aF t 0 ht' le_rfl).const_mul (r:ℂ)
      have j4 := (adm_int aF aFr t 0 ht' le_rfl).const_mul ((r:ℂ) * r)
      have e2 : cor P u (pf φ) (pf φ) t 0 + r * cor P u (pf F) (pf φ) t 0 + r * cor P u (pf φ) (pf F) t 0 +
          r * r * cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0 = ∫ ω, (pf φ (u t ω) * pf φ (u 0 ω) + r * (pf F (u t ω) * pf φ (u 0 ω)) +
            r * (pf φ (u t ω) * pf F (u 0 ω)) + r * r * (pf F (u t ω) * ((pf F (u 0 ω)).re : ℂ))) ∂P := by
        have j12 : Integrable (fun ω => pf φ (u t ω) * pf φ (u 0 ω) + r * (pf F (u t ω) * pf φ (u 0 ω))) P := j1.add j2
        have j123 : Integrable (fun ω => pf φ (u t ω) * pf φ (u 0 ω) + r * (pf F (u t ω) * pf φ (u 0 ω)) +
            r * (pf φ (u t ω) * pf F (u 0 ω))) P := j12.add j3
        rw [integral_add j123 j4, integral_add j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      have jall : Integrable (fun ω => (pf φ (u t ω) * pf φ (u 0 ω) + r * (pf F (u t ω) * pf φ (u 0 ω)) +
            r * (pf φ (u t ω) * pf F (u 0 ω)) + r * r * (pf F (u t ω) * ((pf F (u 0 ω)).re : ℂ)))) P := ((j1.add j2).add j3).add j4
      rw [e2, ← Complex.reCLM_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm jall]
      unfold cor
      rw [← Complex.reCLM.integral_comp_comm (adm_int af af t 0 ht' le_rfl)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have b1 : (pf φ (u t ω)).im = 0 := hφ t ω
      have b2 : (pf φ (u 0 ω)).im = 0 := hφ 0 ω
      have b3 : ∀ x, pf (φ + (r:ℂ) • F) x = pf φ x + r * pf F x := by intro x; simp only [pf, map_add, MvPolynomial.smul_eval]
      simp only [Complex.reCLM_apply, b3, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, b1, b2]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi e] at h0
    have isum : IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (cor P u (pf φ) (pf φ) t 0 + r * cor P u (pf F) (pf φ) t 0 + r * cor P u (pf φ) (pf F) t 0 +
          r * r * cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0)) (Set.Ioi 0) := by
      have := ((i1.add (i2.const_mul (r:ℂ))).add (i3.const_mul (r:ℂ))).add (i4.const_mul ((r:ℂ)*r))
      refine this.congr (Eventually.of_forall fun t => ?_)
      simp only [Pi.add_apply]; ring
    rw [LI_re _ isum] at h0
    have e3 : LI (fun t => cor P u (pf φ) (pf φ) t 0 + r * cor P u (pf F) (pf φ) t 0 + r * cor P u (pf φ) (pf F) t 0 +
          r * r * cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0) = LI (fun t => cor P u (pf φ) (pf φ) t 0) + r * LI (fun t => cor P u (pf F) (pf φ) t 0) +
          r * LI (fun t => cor P u (pf φ) (pf F) t 0) + r * r * LI (fun t => cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0) := by
      unfold LI
      have k12 := i1.add (i2.const_mul (r:ℂ))
      have k123 := k12.add (i3.const_mul (r:ℂ))
      have := integral_add k123 (i4.const_mul ((r:ℂ)*r))
      have t2 := integral_add k12 (i3.const_mul (r:ℂ))
      have t3 := integral_add i1 (i2.const_mul (r:ℂ))
      have g1 := integral_const_mul (μ := volume.restrict (Set.Ioi (0:ℝ))) (r:ℂ) (fun t : ℝ => (Real.exp (-t) : ℂ) * cor P u (pf F) (pf φ) t 0)
      have g2 := integral_const_mul (μ := volume.restrict (Set.Ioi (0:ℝ))) (r:ℂ) (fun t : ℝ => (Real.exp (-t) : ℂ) * cor P u (pf φ) (pf F) t 0)
      have g3 := integral_const_mul (μ := volume.restrict (Set.Ioi (0:ℝ))) ((r:ℂ)*r) (fun t : ℝ => (Real.exp (-t) : ℂ) * cor P u (pf F) (fun x => ((pf F x).re : ℂ)) t 0)
      rw [← g1, ← g2, ← g3]
      refine Eq.trans ?_ (this.trans ?_)
      · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [Pi.add_apply]; ring
      · refine congrArg₂ (· + ·) (t2.trans (congrArg₂ (· + ·) t3 rfl)) rfl
    rw [e3, L2, L3, L4] at h0
    rw [L1]
    have e4 : ∀ a b m q : ℂ, (a + r * b + r * (2 * m - b) + r * r * q).re = q.re * (r * r) + 2 * m.re * r + a.re := by
      intro a b m q
      have : a + r * b + r * (2 * m - b) + r * r * q = a + ((2 * r : ℝ) : ℂ) * m + ((r * r : ℝ) : ℂ) * q := by push_cast; ring
      rw [this]; simp only [Complex.add_re, Complex.re_ofReal_mul]; ring
    rw [e4] at h0
    exact h0
  have dis := discrim_le_zero quad
  have hB : (cor P u (pf G) (fun x => ((pf F x).re : ℂ)) 0 0).re = (EE S (G * K)).re := by
    have h1 : (cor P u (pf G) (fun x => ((pf F x).re : ℂ)) 0 0).re = (cor P u (pf G) (pf F) 0 0).re := by
      unfold cor
      rw [← Complex.reCLM_apply, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (adm_int (adm_pf S G) aFr 0 0 le_rfl le_rfl),
        ← Complex.reCLM.integral_comp_comm (adm_int (adm_pf S G) aF 0 0 le_rfl le_rfl)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have b1 : (pf G (u 0 ω)).im = 0 := hG 0 ω
      have b2 : (MvPolynomial.eval (u 0 ω) G).im = 0 := hG 0 ω
      simp [Complex.mul_re, b1, b2]
    rw [h1, show cor P u (pf G) (pf F) 0 0 = EE S (G * F) from EE_mulp S G F]
    have h2 : G * F = G * K + (1/2 * c : ℂ) • MvPolynomial.mkDerivation ℂ (nonlin N) (G * G) := by
      rw [Derivation.leibniz, hF, ← hK]; unfold gen
      simp only [MvPolynomial.smul_eq_C_mul, smul_eq_mul, map_mul]
      have : (MvPolynomial.C (1/2 : ℂ) : MvPolynomial (Mode d) ℂ) * 2 = 1 := by
        rw [show (2 : MvPolynomial (Mode d) ℂ) = MvPolynomial.C 2 from (map_ofNat _ 2).symm, ← map_mul]; norm_num
      linear_combination (-(G * (MvPolynomial.C (c:ℂ) * MvPolynomial.mkDerivation ℂ (nonlin N) G))) * this
    rw [h2, map_add, (EE S).map_smul, smul_eq_mul]
    have h3 := (EE_split S (G * G)).2
    have : (1/2 * c : ℂ) * EE S (MvPolynomial.mkDerivation ℂ (nonlin N) (G * G)) = 0 := by
      rw [mul_assoc, h3, mul_zero]
    rw [this, add_zero]
  rw [hB] at dis
  unfold discrim at dis
  nlinarith

end LLNS

end PartPI

section PartPC
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}

lemma mem_ball (N : ℕ) (p : Fin d → ℤ) : p ∈ ball d N ↔ normSq p ≤ (N : ℝ) ^ 2 := by
  have e : normSq p ≤ (N : ℝ) ^ 2 ↔ ∑ i, p i ^ 2 ≤ (N : ℤ) ^ 2 := by
    unfold normSq; exact_mod_cast Iff.rfl
  rw [e]
  unfold ball
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  have h1 : p i ^ 2 ≤ (N : ℤ) ^ 2 := (Finset.single_le_sum (f := fun i => p i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  rw [Finset.mem_Icc]
  exact abs_le.mp (abs_le_of_sq_le_sq h1 (by positivity))

/-- squared norm on real vectors -/
def rsq (x : Fin d → ℝ) : ℝ := ∑ i, x i ^ 2

/-- unit cube around a lattice point -/
def cube (p : Fin d → ℤ) : Set (Fin d → ℝ) := Set.pi Set.univ fun i => Set.Ioc ((p i : ℝ) - 1/2) ((p i : ℝ) + 1/2)

lemma cube_meas (p : Fin d → ℤ) : MeasurableSet (cube p) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

lemma cube_vol (p : Fin d → ℤ) : volume (cube p) = 1 := by
  unfold cube
  rw [Real.volume_pi_Ioc]
  simp only [add_sub_sub_cancel]
  norm_num

lemma cube_disj (p q : Fin d → ℤ) (h : p ≠ q) : Disjoint (cube p) (cube q) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply h; funext i
  have h1 := hx i (Set.mem_univ i)
  have h2 := hy i (Set.mem_univ i)
  simp only [Set.mem_Ioc] at h1 h2
  have a1 : (p i : ℝ) < q i + 1 := by linarith [h1.1, h2.2]
  have a2 : (q i : ℝ) < p i + 1 := by linarith [h1.2, h2.1]
  have b1 : p i < q i + 1 := by exact_mod_cast a1
  have b2 : q i < p i + 1 := by exact_mod_cast a2
  omega

lemma radial (hd : 3 ≤ d) (ρ : ℝ) (hρ : 0 < ρ) :
    IntegrableOn (fun x : Fin d → ℝ => (rsq x)⁻¹) {x | rsq x ≤ ρ ^ 2} ∧
    ∫ x in {x : Fin d → ℝ | rsq x ≤ ρ ^ 2}, (rsq x)⁻¹ = omegaD d / ((d : ℝ) - 2) * ρ ^ (d - 2) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    haveI : Nontrivial (Fin d → ℝ) := inferInstance
    exact (WithLp.equiv 2 (Fin d → ℝ)).nontrivial
  set h : ℝ → ℝ := Set.indicator (Set.Iic ρ) fun r => (r ^ 2)⁻¹ with hh
  have hn : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 = rsq (WithLp.ofLp x) := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp [rsq]
  have hS : MeasurableSet {x : Fin d → ℝ | rsq x ≤ ρ ^ 2} := by
    apply measurableSet_le _ measurable_const
    unfold rsq; fun_prop
  have e1 : ∀ x : EuclideanSpace ℝ (Fin d), h ‖x‖ = Set.indicator {x : Fin d → ℝ | rsq x ≤ ρ ^ 2} (fun x => (rsq x)⁻¹) (WithLp.ofLp x) := by
    intro x
    simp only [hh, Set.indicator, Set.mem_Iic, Set.mem_setOf_eq, hn x]
    have : ‖x‖ ≤ ρ ↔ rsq (WithLp.ofLp x) ≤ ρ ^ 2 := by
      rw [← hn x]; exact (sq_le_sq₀ (norm_nonneg _) hρ.le).symm
    simp only [this]
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  have e2 : ∀ y ∈ Set.Ioi (0:ℝ), y ^ (d - 1) • h y = Set.indicator (Set.Iic ρ) (fun y => y ^ (d - 3)) y := by
    intro y hy
    have hy' : (0:ℝ) < y := hy
    simp only [hh, Set.indicator, smul_eq_mul]
    split_ifs
    · have : d - 1 = (d - 3) + 2 := by omega
      rw [this, pow_add]; field_simp
    · simp
  have i0 : IntegrableOn (fun y : ℝ => y ^ (d - 3)) (Set.Ioc 0 ρ) :=
    (continuous_pow (d-3)).integrableOn_Ioc
  have i1 : IntegrableOn (fun y : ℝ => y ^ (d - 1) • h y) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ?_ (fun y hy => (e2 y hy).symm) measurableSet_Ioi
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm,
      Set.Ioi_inter_Iic]
    exact i0
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  have j1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => h ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume, hfr]; exact i1
  have key := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) h
  rw [hfr] at key
  simp only [e1] at j1 key
  have hemb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  constructor
  · rw [← integrable_indicator_iff hS]
    exact (hmp.integrable_comp_emb hemb).mp j1
  · rw [← integral_indicator hS]
    have k2 := hmp.integral_comp hemb (Set.indicator {x : Fin d → ℝ | rsq x ≤ ρ ^ 2} (fun x => (rsq x)⁻¹))
    rw [← k2]
    refine Eq.trans ?_ (key.trans ?_)
    · rfl
    rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hρ.le, integral_pow]
    have hV : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) = Real.sqrt Real.pi ^ d / Real.Gamma ((d:ℝ)/2 + 1) := by
      rw [Measure.real, EuclideanSpace.volume_ball]
      simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
      rw [ENNReal.toReal_ofReal]
      have := Real.Gamma_pos_of_pos (show (0:ℝ) < (d:ℝ)/2 + 1 by positivity)
      positivity
    rw [hV]
    unfold omegaD
    have hpi : Real.sqrt Real.pi ^ d = Real.pi ^ ((d:ℝ)/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
    have e3 : d - 3 + 1 = d - 2 := by omega
    have e4 : ((d - 3 : ℕ) : ℝ) + 1 = (d:ℝ) - 2 := by rw [Nat.cast_sub hd]; push_cast; ring
    rw [hpi, e3, e4, zero_pow (by omega), add_comm (1:ℝ)]
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring

lemma lattice_sum (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (normSq p)⁻¹ ≤
      M + (1 + 2 * η) * (omegaD d / ((d : ℝ) - 2) * (Real.sqrt (1 + 2 * η) * N) ^ (d - 2)) := by
  classical
  set K : ℝ := (1 + 1/η) * d / 4 / η with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (K + 1)
  have hn' : K ≤ (n:ℝ) ^ 2 := by nlinarith
  refine ⟨((ball d n).card : ℝ), by positivity, fun N hN => ?_⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => normSq p < K)]
  apply add_le_add
  · calc _ ≤ ∑ p ∈ ((ball d N).filter (fun p => p ≠ 0)).filter (fun p => normSq p < K), (1:ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Finset.mem_filter] at hp
          have h1 : (1:ℝ) ≤ normSq p := by
            have h2 := normSq_pos p hp.1.2
            have h3 : normSq p = ((∑ i, p i ^ 2 : ℤ) : ℝ) := by unfold normSq; push_cast; rfl
            rw [h3] at h2 ⊢
            exact_mod_cast h2
          exact inv_le_one_of_one_le₀ h1
      _ = (((ball d N).filter (fun p => p ≠ 0)).filter (fun p => normSq p < K)).card := by simp
      _ ≤ _ := by
          norm_cast
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter] at hp
          rw [mem_ball]; linarith [hp.2]
  · set F := ((ball d N).filter (fun p => p ≠ 0)).filter (fun p => ¬ normSq p < K) with hF
    set ρ := Real.sqrt (1 + 2 * η) * N with hρ
    have hρ0 : 0 < ρ := by positivity
    have hρ2 : ρ ^ 2 = (1 + 2 * η) * N ^ 2 := by rw [hρ, mul_pow, Real.sq_sqrt (by positivity)]
    obtain ⟨r1, r2⟩ := radial hd ρ hρ0
    have hx : ∀ p ∈ F, ∀ x ∈ cube p, rsq x ≤ (1 + 2 * η) * normSq p := by
      intro p hp x hx
      simp only [hF, Finset.mem_filter, not_lt] at hp
      have h1 : rsq x ≤ ∑ i, ((1 + η) * (p i : ℝ) ^ 2 + (1 + 1/η) * (1/4)) := by
        apply Finset.sum_le_sum
        intro i _
        have h2 := hx i (Set.mem_univ i)
        simp only [Set.mem_Ioc] at h2
        set y := x i - p i with hy
        have h3 : y ^ 2 ≤ 1/4 := by nlinarith [h2.1, h2.2]
        have h4 : x i = p i + y := by rw [hy]; ring
        rw [h4]
        have h5 : 2 * (p i : ℝ) * y ≤ η * (p i : ℝ) ^ 2 + 1/η * y ^ 2 := by
          have := sq_nonneg (Real.sqrt η * p i - (Real.sqrt η)⁻¹ * y)
          have s1 : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
          have s2 : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
          have s3 : (Real.sqrt η)⁻¹ ^ 2 = 1/η := by rw [inv_pow, s1]; simp
          have s4 : (Real.sqrt η * p i - (Real.sqrt η)⁻¹ * y) ^ 2 = Real.sqrt η ^ 2 * (p i : ℝ) ^ 2 
            - 2 * (Real.sqrt η * (Real.sqrt η)⁻¹) * (p i * y) + (Real.sqrt η)⁻¹ ^ 2 * y ^ 2 := by ring
          rw [s4, s1, s2, s3] at this
          linarith
        have h6 : 1/η * y ^ 2 ≤ 1/η * (1/4) := by gcongr
        nlinarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h7 : (d:ℝ) * ((1 + 1/η) * (1/4)) = η * K := by rw [hK]; field_simp
      have h8 : η * K ≤ η * normSq p := by gcongr; exact hp.2
      unfold normSq at *
      nlinarith
    have hpos : ∀ p ∈ F, 0 < normSq p := by
      intro p hp; simp only [hF, Finset.mem_filter] at hp; exact normSq_pos p hp.1.2
    have hsub : ∀ p ∈ F, cube p ⊆ {x | rsq x ≤ ρ ^ 2} := by
      intro p hp x hx'
      have h1 := hx p hp x hx'
      simp only [hF, Finset.mem_filter] at hp
      have h2 := (mem_ball N p).mp hp.1.1
      show rsq x ≤ ρ ^ 2
      rw [hρ2]; exact h1.trans (by gcongr)
    have hnn : ∀ x : Fin d → ℝ, 0 ≤ (rsq x)⁻¹ := fun x => inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← r2, ← integral_const_mul]
    have i1 : IntegrableOn (fun x : Fin d → ℝ => (1 + 2 * η) * (rsq x)⁻¹) {x | rsq x ≤ ρ ^ 2} := r1.const_mul _
    calc ∑ p ∈ F, (normSq p)⁻¹ ≤ ∑ p ∈ F, ∫ x in cube p, (1 + 2 * η) * (rsq x)⁻¹ := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 : (normSq p)⁻¹ = ∫ x in cube p, (normSq p)⁻¹ := by
            rw [setIntegral_const, Measure.real, cube_vol]; simp
          rw [h1]
          have hz : volume {x : Fin d → ℝ | rsq x = 0} = 0 := by
            have : {x : Fin d → ℝ | rsq x = 0} ⊆ {0} := by
              intro x hx0
              simp only [Set.mem_setOf_eq, rsq] at hx0
              rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hx0
              funext i; simpa using hx0 i (Finset.mem_univ i)
            have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
            exact measure_mono_null this (measure_singleton 0)
          apply setIntegral_mono_on_ae _ (i1.mono_set (hsub p hp)) (cube_meas p)
          · have : ∀ᵐ x : Fin d → ℝ, rsq x ≠ 0 := by
              rw [ae_iff]; simpa using hz
            filter_upwards [this] with x hx0 hxc
            have h2 := hx p hp x hxc
            have h3 : 0 < rsq x := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0)
            have h4 := hpos p hp
            rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h4 h3]
            linarith
          · exact integrableOn_const (by rw [cube_vol]; simp)
      _ = ∫ x in ⋃ p ∈ F, cube p, (1 + 2 * η) * (rsq x)⁻¹ := by
          rw [integral_biUnion_finset F (fun p _ => cube_meas p)]
          · intro p _ q _ hpq; exact cube_disj p q hpq
          · intro p hp; exact i1.mono_set (hsub p hp)
      _ ≤ _ := by
          apply setIntegral_mono_set i1
          · exact Eventually.of_forall fun x => mul_nonneg (by positivity) (hnn x)
          · exact (Set.iUnion₂_subset hsub).eventuallyLE
end LLNS

end PartPC

section PartPG
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}

/-- unit wavevector -/
def ev0 (i0 : Fin d) : Fin d → ℤ := Pi.single i0 1

/-- angular weight -/
noncomputable def Wt (i0 i1 : Fin d) (p : Fin d → ℤ) : ℝ :=
  leray p i0 i0 * leray (ev0 i0 - p) i1 i1 + leray p i0 i1 * leray (ev0 i0 - p) i0 i1

/-- index set -/
noncomputable def TT (N : ℕ) (i0 : Fin d) : Finset (Fin d → ℤ) :=
  (ball d N).filter fun p => ev0 i0 - p ∈ ball d N ∧ p ≠ 0 ∧ ev0 i0 - p ≠ 0

lemma nsq_sub (i0 : Fin d) (p : Fin d → ℤ) : normSq (ev0 i0 - p) = normSq p - 2 * p i0 + 1 := by
  classical
  unfold normSq ev0
  have : ∀ i, (((Pi.single i0 1 - p : Fin d → ℤ) i : ℤ) : ℝ) ^ 2 = (p i : ℝ) ^ 2 + (if i = i0 then (1 - 2 * (p i : ℝ)) else 0) := by
    intro i
    by_cases h : i = i0
    · subst h; simp; ring
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring

lemma nsq_one (p : Fin d → ℤ) (h : p ≠ 0) : 1 ≤ normSq p := by
  have h2 := normSq_pos p h
  have h3 : normSq p = ((∑ i, p i ^ 2 : ℤ) : ℝ) := by unfold normSq; push_cast; rfl
  rw [h3] at h2 ⊢
  exact_mod_cast h2

lemma two_le (i0 i1 : Fin d) (h : i0 ≠ i1) (p : Fin d → ℤ) : (p i0 : ℝ) ^ 2 + (p i1 : ℝ) ^ 2 ≤ normSq p := by
  classical
  unfold normSq
  rw [← Finset.sum_pair (f := fun i => (p i : ℝ) ^ 2) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- averaged angular weight -/
noncomputable def Aw (i0 i1 : Fin d) (p : Fin d → ℤ) : ℝ :=
  1 - ((p i0 : ℝ) ^ 2 / normSq p + (p i1 : ℝ) ^ 2 / normSq p) / 2

lemma Aw_bd (i0 i1 : Fin d) (h : i0 ≠ i1) (p : Fin d → ℤ) (hp : p ≠ 0) :
    0 ≤ Aw i0 i1 p ∧ Aw i0 i1 p ≤ 1 ∧
    (leray p i0 i0 ^ 2 + leray p i1 i1 ^ 2 + 2 * leray p i0 i1 ^ 2) / 2 ≤ Aw i0 i1 p := by
  have hn := normSq_pos p hp
  have h2 := two_le i0 i1 h p
  set s := (p i0 : ℝ) ^ 2 / normSq p with hs
  set t := (p i1 : ℝ) ^ 2 / normSq p with ht
  have s0 : 0 ≤ s := by positivity
  have t0 : 0 ≤ t := by positivity
  have st : s + t ≤ 1 := by rw [hs, ht, ← add_div, div_le_one hn]; exact h2
  have e1 : leray p i0 i0 = 1 - s := by simp [leray, hs, sq]
  have e2 : leray p i1 i1 = 1 - t := by simp [leray, ht, sq]
  have e3 : leray p i0 i1 ^ 2 = s * t := by simp only [leray, if_neg h, hs, ht]; field_simp; ring
  have e4 : Aw i0 i1 p = 1 - (s + t) / 2 := rfl
  rw [e1, e2, e3, e4]
  refine ⟨by linarith, by linarith, by nlinarith⟩

lemma TT_symm (N : ℕ) (i0 : Fin d) (F : (Fin d → ℤ) → ℝ) :
    ∑ p ∈ TT N i0, F (ev0 i0 - p) = ∑ p ∈ TT N i0, F p := by
  have hm : ∀ p ∈ TT N i0, ev0 i0 - p ∈ TT N i0 := by
    intro p hp
    simp only [TT, Finset.mem_filter, sub_sub_cancel] at hp ⊢
    exact ⟨hp.2.1, hp.1, hp.2.2.2, hp.2.2.1⟩
  exact Finset.sum_nbij' (fun p => ev0 i0 - p) (fun p => ev0 i0 - p) hm hm (by intros; simp) (by intros; simp)
    (by intros; rfl)

lemma swap_sum (N : ℕ) (i j : Fin d) :
    ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (p i : ℝ) ^ 2 / normSq p * (normSq p)⁻¹ =
    ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (p j : ℝ) ^ 2 / normSq p * (normSq p)⁻¹ := by
  classical
  have hn : ∀ p : Fin d → ℤ, normSq (p ∘ Equiv.swap i j) = normSq p := by
    intro p; unfold normSq
    exact Equiv.sum_comp (Equiv.swap i j) (fun k => (p k : ℝ) ^ 2)
  have hm : ∀ p ∈ (ball d N).filter (fun p => p ≠ 0), p ∘ Equiv.swap i j ∈ (ball d N).filter (fun p => p ≠ 0) := by
    intro p hp
    simp only [Finset.mem_filter, mem_ball, hn] at hp ⊢
    refine ⟨hp.1, fun h => hp.2 ?_⟩
    funext k
    have := congrFun h (Equiv.swap i j k)
    simpa using this
  refine Finset.sum_nbij' (fun p => p ∘ Equiv.swap i j) (fun p => p ∘ Equiv.swap i j) hm hm ?_ ?_ ?_
  · intro p _; funext k; simp
  · intro p _; funext k; simp
  · intro p _; simp only [hn, Function.comp_apply, Equiv.swap_apply_right]

lemma avg_sum (hd : 0 < d) (N : ℕ) (i : Fin d) :
    ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (p i : ℝ) ^ 2 / normSq p * (normSq p)⁻¹ =
    (1 / d) * ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (normSq p)⁻¹ := by
  have h1 : ∑ j : Fin d, ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (p j : ℝ) ^ 2 / normSq p * (normSq p)⁻¹ = 
      ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (normSq p)⁻¹ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := normSq_pos p (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have : ∑ j, (p j : ℝ) ^ 2 = normSq p := rfl
    rw [this, div_self hp'.ne', one_mul]
  have h2 : ∑ j : Fin d, ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (p j : ℝ) ^ 2 / normSq p * (normSq p)⁻¹ = 
      d * ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (p i : ℝ) ^ 2 / normSq p * (normSq p)⁻¹ := by
    rw [Finset.sum_congr rfl fun j _ => swap_sum N j i]; simp
  rw [← h1, h2]
  have : (d:ℝ) ≠ 0 := by positivity
  field_simp

lemma Aw_sum (hd : 0 < d) (N : ℕ) (i0 i1 : Fin d) :
    ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), Aw i0 i1 p * (normSq p)⁻¹ =
    (1 - 1 / d) * ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (normSq p)⁻¹ := by
  have : ∀ p : Fin d → ℤ, Aw i0 i1 p * (normSq p)⁻¹ = (normSq p)⁻¹ - ((p i0 : ℝ) ^ 2 / normSq p * (normSq p)⁻¹) / 2
      - ((p i1 : ℝ) ^ 2 / normSq p * (normSq p)⁻¹) / 2 := by intro p; unfold Aw; ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [avg_sum hd N i0, avg_sum hd N i1]; ring

lemma latt1 (i0 i1 : Fin d) (h : i0 ≠ i1) (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ) (hη : 0 < η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ,
    ∑ p ∈ TT N i0, Wt i0 i1 p * (δ + normSq p + normSq (ev0 i0 - p))⁻¹ ≤
      M + (1 + η) / 2 * ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), Aw i0 i1 p * (normSq p)⁻¹ := by
  classical
  set K : ℝ := ((1 + η) / η) ^ 2 with hK
  obtain ⟨n, hn⟩ := exists_nat_ge (K + 1)
  have hK0 : 0 ≤ K := by positivity
  have hn' : K ≤ (n:ℝ) ^ 2 := by nlinarith
  refine ⟨((ball d n).card : ℝ), by positivity, fun N => ?_⟩
  set D : (Fin d → ℤ) → ℝ := fun p => (δ + normSq p + normSq (ev0 i0 - p))⁻¹ with hD
  have hDs : ∀ p, D (ev0 i0 - p) = D p := by intro p; simp only [hD, sub_sub_cancel]; congr 1; ring
  have hDn : ∀ p, 0 ≤ D p := fun p => inv_nonneg.mpr (by linarith [normSq_nonneg p, normSq_nonneg (ev0 i0 - p)])
  have step1 : ∑ p ∈ TT N i0, Wt i0 i1 p * D p ≤ ∑ p ∈ TT N i0, Aw i0 i1 p * D p := by
    have a1 : ∑ p ∈ TT N i0, Wt i0 i1 p * D p ≤ ∑ p ∈ TT N i0, ((leray p i0 i0 ^ 2 + leray p i0 i1 ^ 2) / 2 * D p + 
        (leray (ev0 i0 - p) i1 i1 ^ 2 + leray (ev0 i0 - p) i0 i1 ^ 2) / 2 * D (ev0 i0 - p)) := by
      apply Finset.sum_le_sum; intro p _
      rw [hDs, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hDn p)
      unfold Wt
      nlinarith [sq_nonneg (leray p i0 i0 - leray (ev0 i0 - p) i1 i1), sq_nonneg (leray p i0 i1 - leray (ev0 i0 - p) i0 i1)]
    refine a1.trans ?_
    rw [Finset.sum_add_distrib, TT_symm N i0 (fun p => (leray p i1 i1 ^ 2 + leray p i0 i1 ^ 2) / 2 * D p), ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro p hp
    simp only [TT, Finset.mem_filter] at hp
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hDn p)
    have := (Aw_bd i0 i1 h p hp.2.2.1).2.2
    linarith
  refine step1.trans ?_
  have step2 : ∀ p ∈ TT N i0, Aw i0 i1 p * D p ≤ (if normSq p < K then 1 else 0) + (1 + η) / 2 * (Aw i0 i1 p * (normSq p)⁻¹) := by
    intro p hp
    simp only [TT, Finset.mem_filter] at hp
    obtain ⟨a0, a1, _⟩ := Aw_bd i0 i1 h p hp.2.2.1
    have n1 := nsq_one p hp.2.2.1
    have n2 := nsq_one _ hp.2.2.2
    split_ifs with hc
    · have : D p ≤ 1 := by
        simp only [hD]; exact inv_le_one_of_one_le₀ (by linarith)
      have h3 : 0 ≤ (1 + η) / 2 * (Aw i0 i1 p * (normSq p)⁻¹) := by positivity
      have h4 : Aw i0 i1 p * D p ≤ 1 := by nlinarith [hDn p]
      linarith
    · rw [not_lt] at hc
      have n0 : 0 < normSq p := by linarith
      have hp0 : (p i0 : ℝ) ^ 2 ≤ normSq p := by
        have := two_le i0 i1 h p; nlinarith [sq_nonneg (p i1 : ℝ)]
      have h5 : (1 + η) * (p i0 : ℝ) ≤ η * normSq p := by
        have h6 : (1 + η) ^ 2 ≤ η ^ 2 * normSq p := by
          have : K * η ^ 2 = (1 + η) ^ 2 := by rw [hK]; field_simp
          nlinarith [sq_nonneg η, mul_le_mul_of_nonneg_right hc (sq_nonneg η)]
        have h8 : ((1 + η) * (p i0 : ℝ)) ^ 2 ≤ (η * normSq p) ^ 2 := by
          calc ((1 + η) * (p i0 : ℝ)) ^ 2 = (1 + η) ^ 2 * (p i0 : ℝ) ^ 2 := by ring
            _ ≤ (η ^ 2 * normSq p) * normSq p := by gcongr
            _ = (η * normSq p) ^ 2 := by ring
        exact (le_abs_self _).trans (abs_le_of_sq_le_sq h8 (by positivity))
      have h7 : D p ≤ (1 + η) / 2 * (normSq p)⁻¹ := by
        simp only [hD]
        have h9 : 0 < δ + normSq p + (normSq p - 2 * p i0 + 1) := by
          have := n2; rw [nsq_sub] at this; linarith
        rw [nsq_sub, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h9 n0]
        nlinarith
      calc Aw i0 i1 p * D p ≤ Aw i0 i1 p * ((1 + η) / 2 * (normSq p)⁻¹) := by gcongr
        _ = _ := by ring
  refine (Finset.sum_le_sum step2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  apply add_le_add
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [mem_ball]; linarith [hp.2]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [TT, Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.2.1⟩
    · intro p hp _
      simp only [Finset.mem_filter] at hp
      have := (Aw_bd i0 i1 h p hp.2).1
      have := normSq_nonneg p
      positivity

lemma omega_pos (hd : 3 ≤ d) : 0 < omegaD d := by
  unfold omegaD
  have := Real.Gamma_pos_of_pos (show (0:ℝ) < 1 + (d:ℝ)/2 by positivity)
  have h2 : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

lemma latt (hd : 3 ≤ d) (i0 i1 : Fin d) (h : i0 ≠ i1) (δ : ℝ) (hδ : 0 ≤ δ) (B : ℝ)
    (hB : (1 - 1 / (d:ℝ)) * (omegaD d / ((d:ℝ) - 2)) / 2 < B) :
    ∀ᶠ N : ℕ in atTop, ((N:ℝ) ^ (d - 2))⁻¹ *
      ∑ p ∈ TT N i0, Wt i0 i1 p * (δ + normSq p + normSq (ev0 i0 - p))⁻¹ ≤ B := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1d : 0 ≤ 1 - 1 / (d:ℝ) := by
    have : 1 / (d:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  set T := omegaD d / ((d:ℝ) - 2) with hT
  set L : ℝ → ℝ := fun η => (1 + η) / 2 * ((1 - 1 / (d:ℝ)) * ((1 + 2 * η) * (T * Real.sqrt (1 + 2 * η) ^ (d - 2)))) with hL
  have hLc : Continuous L := by simp only [hL]; fun_prop
  have hL0 : L 0 < B := by
    have : L 0 = (1 - 1 / (d:ℝ)) * T / 2 := by simp [hL]; ring
    rw [this]; exact hB
  have hev : ∀ᶠ η in 𝓝[>] (0:ℝ), L η < B := 
    (hLc.continuousAt.eventually_lt continuousAt_const hL0).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hη1, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  obtain ⟨M1, hM1, b1⟩ := latt1 i0 i1 h δ hδ η hη
  obtain ⟨M2, hM2, b2⟩ := lattice_sum hd η hη
  set M := M1 + (1 + η) / 2 * ((1 - 1 / (d:ℝ)) * M2) with hM
  have hlim : Tendsto (fun N : ℕ => ((N:ℝ) ^ (d - 2))⁻¹ * M + L η) atTop (𝓝 (0 * M + L η)) := by
    apply Tendsto.add_const
    apply Tendsto.mul_const
    exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
  rw [zero_mul, zero_add] at hlim
  filter_upwards [hlim.eventually_lt_const hη1, eventually_ge_atTop 1] with N hN hN1
  refine le_trans ?_ hN.le
  have hNp : (0:ℝ) < (N:ℝ) ^ (d - 2) := by positivity
  have c1 := b1 N
  rw [Aw_sum (by omega)] at c1
  have c2 := b2 N hN1
  have c3 : ∑ p ∈ TT N i0, Wt i0 i1 p * (δ + normSq p + normSq (ev0 i0 - p))⁻¹ ≤ M + L η * (N:ℝ) ^ (d - 2) := by
    refine c1.trans ?_
    have c4 : (1 + η) / 2 * ((1 - 1 / (d:ℝ)) * ∑ p ∈ (ball d N).filter (fun p => p ≠ 0), (normSq p)⁻¹) ≤
        (1 + η) / 2 * ((1 - 1 / (d:ℝ)) * (M2 + (1 + 2 * η) * (T * (Real.sqrt (1 + 2 * η) * N) ^ (d - 2)))) := by gcongr
    refine (add_le_add (le_refl M1) c4).trans (le_of_eq ?_)
    rw [hM, hL, mul_pow]; ring
  calc _ ≤ ((N:ℝ) ^ (d - 2))⁻¹ * (M + L η * (N:ℝ) ^ (d - 2)) := by gcongr
    _ = _ := by field_simp
end LLNS

end PartPG

section PartPH
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}

/-- index set of the convolution -/
noncomputable def UU (N : ℕ) (i0 : Fin d) : Finset (Fin d → ℤ) :=
  (ball d N).filter fun p => ev0 i0 - p ∈ ball d N

/-- quadratic monomial -/
noncomputable def Ym (i0 i1 : Fin d) (p : Fin d → ℤ) : MvPolynomial (Mode d) ℂ :=
  MvPolynomial.X (p, i0) * MvPolynomial.X (ev0 i0 - p, i1)
/-- conjugate quadratic monomial -/
noncomputable def Yc (i0 i1 : Fin d) (p : Fin d → ℤ) : MvPolynomial (Mode d) ℂ :=
  MvPolynomial.X (-p, i0) * MvPolynomial.X (-(ev0 i0 - p), i1)

/-- the tested mode -/
noncomputable def phi (i0 i1 : Fin d) : MvPolynomial (Mode d) ℂ :=
  MvPolynomial.X (ev0 i0, i1) + MvPolynomial.X (-ev0 i0, i1)

lemma nsq_ev0 (i0 : Fin d) : normSq (ev0 i0) = 1 := by
  have := nsq_sub i0 (0 : Fin d → ℤ)
  simpa [normSq] using this

lemma ev0_ne (i0 : Fin d) : ev0 i0 ≠ 0 := by
  intro h; have := nsq_ev0 i0; rw [h] at this; simp [normSq] at this

lemma ball_neg (N : ℕ) (p : Fin d → ℤ) : -p ∈ ball d N ↔ p ∈ ball d N := by
  rw [mem_ball, mem_ball, normSq_neg]

lemma leray_e (i0 i1 : Fin d) (h : i0 ≠ i1) (l : Fin d) : leray (ev0 i0) i1 l = if i1 = l then 1 else 0 := by
  classical
  have : ev0 i0 i1 = 0 := by simp [ev0, h.symm]
  simp [leray, this]

lemma leray_neg (k : Fin d → ℤ) (i j : Fin d) : leray (-k) i j = leray k i j := by
  simp [leray, normSq_neg]

lemma leray_symm (k : Fin d → ℤ) (i j : Fin d) : leray k i j = leray k j i := by
  simp only [leray, eq_comm, mul_comm]

lemma nl1 (N : ℕ) (hN : 1 ≤ N) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    nonlin N ((ev0 i0, i1) : Mode d) = ∑ p ∈ UU N i0, (2 * Real.pi * Complex.I : ℂ) • Ym i0 i1 p := by
  classical
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hb : ev0 i0 ∈ ball d N := by rw [mem_ball, nsq_ev0]; nlinarith
  unfold nonlin
  simp only [hb, if_true]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single i1, Finset.sum_eq_single i0]
  · rw [leray_e i0 i1 h]; simp [Ym, MvPolynomial.smul_eq_C_mul, ev0]
  · intro m _ hm; simp [ev0, hm]
  · simp
  · intro l _ hl; rw [leray_e i0 i1 h]; simp [Ne.symm hl]
  · simp

lemma nl2 (N : ℕ) (hN : 1 ≤ N) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    nonlin N ((-ev0 i0, i1) : Mode d) = ∑ p ∈ UU N i0, (-(2 * Real.pi * Complex.I) : ℂ) • Yc i0 i1 p := by
  classical
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hb : -ev0 i0 ∈ ball d N := by rw [mem_ball, normSq_neg, nsq_ev0]; nlinarith
  unfold nonlin
  simp only [hb, if_true]
  have e : ∑ p ∈ UU N i0, (-(2 * Real.pi * Complex.I) : ℂ) • Yc i0 i1 p = 
      ∑ p ∈ (ball d N).filter (fun p => -ev0 i0 - p ∈ ball d N), (-(2 * Real.pi * Complex.I) : ℂ) • Yc i0 i1 (-p) := by
    refine Finset.sum_nbij' (fun p => -p) (fun p => -p) ?_ ?_ (by intros; simp) (by intros; simp) (by intros; simp)
    · intro p hp
      simp only [UU, Finset.mem_filter] at hp ⊢
      refine ⟨(ball_neg N p).mpr hp.1, ?_⟩
      rw [← ball_neg, show -(-ev0 i0 - -p) = ev0 i0 - p by abel]; exact hp.2
    · intro p hp
      simp only [UU, Finset.mem_filter] at hp ⊢
      refine ⟨(ball_neg N p).mpr hp.1, ?_⟩
      rw [← ball_neg, show -(ev0 i0 - -p) = -ev0 i0 - p by abel]; exact hp.2
  rw [e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single i1, Finset.sum_eq_single i0]
  · rw [leray_neg, leray_e i0 i1 h]
    have : -(ev0 i0 - -p) = -ev0 i0 - p := by abel
    simp [Yc, MvPolynomial.smul_eq_C_mul, ev0]
    abel
  · intro m _ hm; simp [ev0, hm]
  · simp
  · intro l _ hl; rw [leray_neg, leray_e i0 i1 h]; simp [Ne.symm hl]
  · simp

lemma D1phi (N : ℕ) (hN : 1 ≤ N) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1) =
      ∑ p ∈ UU N i0, (2 * Real.pi * Complex.I : ℂ) • (Ym i0 i1 p - Yc i0 i1 p) := by
  unfold phi
  rw [map_add, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X, nl1 N hN i0 i1 h, nl2 N hN i0 i1 h,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_sub, neg_smul, sub_eq_add_neg]

/-- resolvent weight -/
noncomputable def th (i0 : Fin d) (p : Fin d → ℤ) : ℝ := (1 + eig p + eig (ev0 i0 - p))⁻¹

lemma th_pos (i0 : Fin d) (p : Fin d → ℤ) : 0 < 1 + eig p + eig (ev0 i0 - p) := by
  have := eig_nonneg p; have := eig_nonneg (ev0 i0 - p); linarith

/-- the corrector -/
noncomputable def HH (c : ℝ) (N : ℕ) (i0 i1 : Fin d) : MvPolynomial (Mode d) ℂ :=
  ∑ p ∈ UU N i0, (-(c : ℂ) * (2 * Real.pi * Complex.I) * (th i0 p : ℂ)) • (Ym i0 i1 p - Yc i0 i1 p)

lemma heat_Ym (i0 i1 : Fin d) (p : Fin d → ℤ) :
    heatGen (Ym i0 i1 p) = (-((eig p : ℂ) + eig (ev0 i0 - p))) • Ym i0 i1 p := by
  unfold Ym
  rw [heat_X2]
  have : noiseCov ((p, i0) : Mode d) (ev0 i0 - p, i1) = 0 := by
    unfold noiseCov
    rw [if_neg]
    rintro ⟨_, h2⟩
    apply ev0_ne i0
    have : ev0 i0 - p = -p := h2
    simpa using this
  simp [gc, this]

lemma heat_Yc (i0 i1 : Fin d) (p : Fin d → ℤ) :
    heatGen (Yc i0 i1 p) = (-((eig p : ℂ) + eig (ev0 i0 - p))) • Yc i0 i1 p := by
  unfold Yc
  rw [heat_X2]
  have : noiseCov ((-p, i0) : Mode d) (-(ev0 i0 - p), i1) = 0 := by
    unfold noiseCov
    rw [if_neg]
    rintro ⟨_, h2⟩
    apply ev0_ne i0
    have : -(ev0 i0 - p) = -(-p) := h2
    have := neg_injective this
    simpa using this
  simp only [gc, this, eig_neg]
  simp

lemma HH_eq (c : ℝ) (N : ℕ) (hN : 1 ≤ N) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    HH c N i0 i1 - heatGen (HH c N i0 i1) = -((c : ℂ) • MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1)) := by
  rw [D1phi N hN i0 i1 h]
  have e1 : heatGen (HH c N i0 i1) = ∑ p ∈ UU N i0, (-(c : ℂ) * (2 * Real.pi * Complex.I) * (th i0 p : ℂ)) • 
      ((-((eig p : ℂ) + eig (ev0 i0 - p))) • (Ym i0 i1 p - Yc i0 i1 p)) := by
    change heatL d (HH c N i0 i1) = _
    unfold HH
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(heatL d).map_smul, map_sub]
    change _ • (heatGen _ - heatGen _) = _
    rw [heat_Ym, heat_Yc]; simp only [smul_sub]
  rw [e1]
  unfold HH
  rw [← Finset.sum_sub_distrib, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_smul, smul_smul, ← sub_smul, ← neg_smul]
  congr 1
  have h1 : (th i0 p : ℂ) * (1 + eig p + eig (ev0 i0 - p)) = 1 := by
    have := th_pos i0 p
    unfold th
    exact_mod_cast inv_mul_cancel₀ this.ne'
  linear_combination (-(c:ℂ) * (2 * Real.pi * Complex.I)) * h1

lemma heat_phi (i0 i1 : Fin d) : heatGen (phi i0 i1) = (-(4 * Real.pi ^ 2 : ℝ) : ℂ) • phi i0 i1 := by
  unfold phi
  rw [heat_add, heat_X, heat_X]
  simp only [eig_neg]
  have : eig (ev0 i0) = 4 * Real.pi ^ 2 := by simp [eig, nsq_ev0]
  rw [this, smul_add]

variable {E : MvPolynomial (Mode d) ℂ →ₗ[ℂ] ℂ}

lemma E_phiphi (hE : IsExp E) (i0 i1 : Fin d) (h : i0 ≠ i1) : E (phi i0 i1 * phi i0 i1) = 2 := by
  have hne := ev0_ne i0
  have h2 : ev0 i0 ≠ -ev0 i0 := by
    intro h3; have := congrFun h3 i0; simp [ev0] at this
  have h3 : -ev0 i0 ≠ ev0 i0 := Ne.symm h2
  have e : phi i0 i1 * phi i0 i1 = (MvPolynomial.X (ev0 i0, i1) * MvPolynomial.X (ev0 i0, i1) + 
      MvPolynomial.X (ev0 i0, i1) * MvPolynomial.X (-ev0 i0, i1)) + 
      (MvPolynomial.X (-ev0 i0, i1) * MvPolynomial.X (ev0 i0, i1) + 
      MvPolynomial.X (-ev0 i0, i1) * MvPolynomial.X (-ev0 i0, i1) : MvPolynomial (Mode d) ℂ) := by unfold phi; ring
  rw [e]
  simp only [map_add, hE.X2]
  simp only [noiseCov, leray_neg, leray_e i0 i1 h, neg_neg]
  simp [hne, h2, h3]
  norm_num

lemma E_phi_Y (hE : IsExp E) (i0 i1 : Fin d) (p : Fin d → ℤ) : E (phi i0 i1 * (Ym i0 i1 p - Yc i0 i1 p)) = 0 := by
  have e : phi i0 i1 * (Ym i0 i1 p - Yc i0 i1 p) = (Ym i0 i1 p * MvPolynomial.X (ev0 i0, i1) + Ym i0 i1 p * MvPolynomial.X (-ev0 i0, i1))
     - (Yc i0 i1 p * MvPolynomial.X (ev0 i0, i1) + Yc i0 i1 p * MvPolynomial.X (-ev0 i0, i1)) := by unfold phi; ring
  rw [e]
  simp only [map_add, map_sub, Ym, Yc, hE.X3]; simp

lemma cov_pq (p q : Fin d → ℤ) (i j : Fin d) : noiseCov ((p, i) : Mode d) (-q, j) = if p = q then (if p ≠ 0 then leray p i j else 0) else 0 := by
  unfold noiseCov
  simp only [neg_inj]
  by_cases h1 : p = q <;> by_cases h2 : p = 0 <;> simp_all [eq_comm]

lemma cov_pq' (p q : Fin d → ℤ) (i j : Fin d) : noiseCov ((-p, i) : Mode d) (q, j) = if p = q then (if p ≠ 0 then leray p i j else 0) else 0 := by
  unfold noiseCov
  simp only [neg_neg, leray_neg]
  by_cases h1 : p = q <;> by_cases h2 : p = 0 <;> simp_all [eq_comm]

/-- truncated angular weight -/
noncomputable def Wz (i0 i1 : Fin d) (p : Fin d → ℤ) : ℝ := if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then Wt i0 i1 p else 0

lemma E_YY (hE : IsExp E) (i0 i1 : Fin d) (p q : Fin d → ℤ) :
    E ((Ym i0 i1 p - Yc i0 i1 p) * (Ym i0 i1 q - Yc i0 i1 q)) =
      -(2 * (((if p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i0 * leray (ev0 i0 - p) i1 i1 else 0) +
        (if ev0 i0 - p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i1 * leray (ev0 i0 - p) i0 i1 else 0) : ℝ) : ℂ)) := by
  have e : (Ym i0 i1 p - Yc i0 i1 p) * (Ym i0 i1 q - Yc i0 i1 q) = Ym i0 i1 p * Ym i0 i1 q + Yc i0 i1 p * Yc i0 i1 q
     - (Ym i0 i1 p * Yc i0 i1 q + Yc i0 i1 p * Ym i0 i1 q) := by ring
  have hne := ev0_ne i0
  have z1 : noiseCov ((p, i0) : Mode d) (ev0 i0 - p, i1) = 0 := by
    have := heat_Ym i0 i1 p
    unfold noiseCov; rw [if_neg]; rintro ⟨_, h2⟩
    apply hne; have h3 : ev0 i0 - p = -p := h2; simpa using h3
  have z2 : noiseCov ((-p, i0) : Mode d) (-(ev0 i0 - p), i1) = 0 := by
    unfold noiseCov; rw [if_neg]; rintro ⟨_, h2⟩
    apply hne; have h3 : -(ev0 i0 - p) = -(-p) := h2
    have h4 := neg_injective h3; simpa using h4
  have y1 : E (Ym i0 i1 p * Ym i0 i1 q) = 0 := by
    unfold Ym
    rw [hE.X4, z1]
    have a1 : noiseCov ((p, i0) : Mode d) (q, i0) * noiseCov ((ev0 i0 - p, i1) : Mode d) (ev0 i0 - q, i1) = 0 := by
      unfold noiseCov; split_ifs with h1 h2
      · exfalso; apply hne
        have b1 : q = -p := h1.2
        have b2 : ev0 i0 - q = -(ev0 i0 - p) := h2.2
        rw [b1] at b2
        funext k
        have := congrFun b2 k; simp at this ⊢; omega
      all_goals simp
    have a2 : noiseCov ((p, i0) : Mode d) (ev0 i0 - q, i1) * noiseCov ((ev0 i0 - p, i1) : Mode d) (q, i0) = 0 := by
      unfold noiseCov; split_ifs with h1 h2
      · exfalso; apply hne
        have b1 : ev0 i0 - q = -p := h1.2
        have b2 : q = -(ev0 i0 - p) := h2.2
        rw [b2] at b1
        funext k
        have := congrFun b1 k; simp at this ⊢; omega
      all_goals simp
    have a1' := congrArg (fun x : ℝ => (x:ℂ)) a1
    have a2' := congrArg (fun x : ℝ => (x:ℂ)) a2
    push_cast at a1' a2'
    rw [a1', a2']; simp
  have y2 : E (Yc i0 i1 p * Yc i0 i1 q) = 0 := by
    unfold Yc
    rw [hE.X4, z2]
    have a1 : noiseCov ((-p, i0) : Mode d) (-q, i0) * noiseCov ((-(ev0 i0 - p), i1) : Mode d) (-(ev0 i0 - q), i1) = 0 := by
      unfold noiseCov; split_ifs with h1 h2
      · exfalso; apply hne
        have b1 : -q = -(-p) := h1.2
        have b2 : -(ev0 i0 - q) = -(-(ev0 i0 - p)) := h2.2
        funext k
        have c1 := congrFun b1 k; have c2 := congrFun b2 k; simp at c1 c2 ⊢; omega
      all_goals simp
    have a2 : noiseCov ((-p, i0) : Mode d) (-(ev0 i0 - q), i1) * noiseCov ((-(ev0 i0 - p), i1) : Mode d) (-q, i0) = 0 := by
      unfold noiseCov; split_ifs with h1 h2
      · exfalso; apply hne
        have b1 : -(ev0 i0 - q) = -(-p) := h1.2
        have b2 : -q = -(-(ev0 i0 - p)) := h2.2
        funext k
        have c1 := congrFun b1 k; have c2 := congrFun b2 k; simp at c1 c2 ⊢; omega
      all_goals simp
    have a1' := congrArg (fun x : ℝ => (x:ℂ)) a1
    have a2' := congrArg (fun x : ℝ => (x:ℂ)) a2
    push_cast at a1' a2'
    rw [a1', a2']; simp
  have sw : (ev0 i0 - p = ev0 i0 - q) ↔ p = q := by
    constructor
    · intro h; exact sub_right_injective h
    · intro h; rw [h]
  have sw2 : (p = ev0 i0 - q) ↔ ev0 i0 - p = q := by
    constructor
    · intro h; rw [h]; abel
    · intro h; rw [← h]; abel
  have y3 : E (Ym i0 i1 p * Yc i0 i1 q) = (((if p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i0 * leray (ev0 i0 - p) i1 i1 else 0) +
        (if ev0 i0 - p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i1 * leray (ev0 i0 - p) i0 i1 else 0) : ℝ) : ℂ) := by
    unfold Ym Yc
    rw [hE.X4, z1, cov_pq p q i0 i0, cov_pq (ev0 i0 - p) (ev0 i0 - q) i1 i1, cov_pq p (ev0 i0 - q) i0 i1, cov_pq (ev0 i0 - p) q i1 i0, leray_symm (ev0 i0 - p) i1 i0]
    simp only [sw, sw2]
    split_ifs <;> simp_all
  have y4 : E (Yc i0 i1 p * Ym i0 i1 q) = (((if p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i0 * leray (ev0 i0 - p) i1 i1 else 0) +
        (if ev0 i0 - p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i1 * leray (ev0 i0 - p) i0 i1 else 0) : ℝ) : ℂ) := by
    unfold Ym Yc
    rw [hE.X4, z2, cov_pq' p q i0 i0, cov_pq' (ev0 i0 - p) (ev0 i0 - q) i1 i1, cov_pq' p (ev0 i0 - q) i0 i1, cov_pq' (ev0 i0 - p) q i1 i0, leray_symm (ev0 i0 - p) i1 i0]
    simp only [sw, sw2]
    split_ifs <;> simp_all
  rw [e]
  simp only [map_sub, map_add]
  rw [y1, y2, y3, y4]; ring
end LLNS

end PartPH

section PartPJ
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}

section alg
variable {E : MvPolynomial (Mode d) ℂ →ₗ[ℂ] ℂ}

lemma E_HD (hE : IsExp E) (c : ℝ) (N : ℕ) (hN : 1 ≤ N) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    E (HH c N i0 i1 * MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1)) =
      ((-(8 * Real.pi ^ 2 * c) * ∑ p ∈ UU N i0, th i0 p * Wz i0 i1 p : ℝ) : ℂ) := by
  classical
  rw [D1phi N hN i0 i1 h]
  unfold HH
  rw [Finset.sum_mul, map_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : ev0 i0 - p ∈ UU N i0 := by
    simp only [UU, Finset.mem_filter, sub_sub_cancel] at hp ⊢; exact ⟨hp.2, hp.1⟩
  rw [Finset.mul_sum, map_sum]
  have e1 : ∀ q ∈ UU N i0, E (((-(c : ℂ) * (2 * Real.pi * Complex.I) * (th i0 p : ℂ)) • (Ym i0 i1 p - Yc i0 i1 p)) *
      ((2 * Real.pi * Complex.I : ℂ) • (Ym i0 i1 q - Yc i0 i1 q))) = (-(c : ℂ) * (2 * Real.pi * Complex.I) * (th i0 p : ℂ)) * (2 * Real.pi * Complex.I) *
      (-(2 * (((if p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i0 * leray (ev0 i0 - p) i1 i1 else 0) +
        (if ev0 i0 - p = q then 1 else 0) * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i1 * leray (ev0 i0 - p) i0 i1 else 0) : ℝ) : ℂ))) := by
    intro q _
    rw [smul_mul_smul_comm, E.map_smul, E_YY hE, smul_eq_mul]
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos hp, if_pos hp']
  have e2 : (1 * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i0 * leray (ev0 i0 - p) i1 i1 else 0) +
        1 * (if p ≠ 0 ∧ ev0 i0 - p ≠ 0 then leray p i0 i1 * leray (ev0 i0 - p) i0 i1 else 0) : ℝ) = Wz i0 i1 p := by
    unfold Wz Wt; split_ifs <;> simp
  rw [e2]
  linear_combination (8 * (c:ℂ) * Real.pi ^ 2 * th i0 p * Wz i0 i1 p) * Complex.I_sq

lemma sum_UT (N : ℕ) (i0 i1 : Fin d) : ∑ p ∈ UU N i0, th i0 p * Wz i0 i1 p = 
    (4 * Real.pi ^ 2)⁻¹ * ∑ p ∈ TT N i0, Wt i0 i1 p * ((4 * Real.pi ^ 2)⁻¹ + normSq p + normSq (ev0 i0 - p))⁻¹ := by
  classical
  have h1 : TT N i0 = (UU N i0).filter (fun p => p ≠ 0 ∧ ev0 i0 - p ≠ 0) := by
    unfold TT UU; rw [Finset.filter_filter]
  rw [h1, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold Wz
  split_ifs with h
  · have hp := Real.pi_pos
    have n1 := normSq_nonneg p
    have n2 := normSq_nonneg (ev0 i0 - p)
    unfold th eig
    have : (1 + 4 * Real.pi ^ 2 * normSq p + 4 * Real.pi ^ 2 * normSq (ev0 i0 - p)) =
      (4 * Real.pi ^ 2) * ((4 * Real.pi ^ 2)⁻¹ + normSq p + normSq (ev0 i0 - p)) := by field_simp
    rw [this, mul_inv]; ring
  · simp

lemma genphi (c : ℝ) (N : ℕ) (i0 i1 : Fin d) (ν : ℝ) : phi i0 i1 - gen ν (-c) N (phi i0 i1) = 
    ((1 + 4 * Real.pi ^ 2 * ν : ℝ) : ℂ) • phi i0 i1 - (c : ℂ) • MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1) := by
  unfold gen
  rw [heat_phi, smul_smul]
  have : ((-c : ℝ) : ℂ) = -(c:ℂ) := by push_cast; ring
  rw [this, neg_smul]
  have h2 : (ν:ℂ) * -((4 * Real.pi ^ 2 : ℝ) : ℂ) = -((4 * Real.pi ^ 2 * ν : ℝ) : ℂ) := by push_cast; ring
  rw [h2, neg_smul, Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul]; abel

lemma E_GK (hE : IsExp E) (c : ℝ) (N : ℕ) (hN : 1 ≤ N) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    E ((phi i0 i1 + HH c N i0 i1) * (phi i0 i1 - gen 1 (-c) N (phi i0 i1))) =
      ((2 * (1 + 4 * Real.pi ^ 2) + 2 * c ^ 2 * ∑ p ∈ TT N i0, Wt i0 i1 p * ((4 * Real.pi ^ 2)⁻¹ + normSq p + normSq (ev0 i0 - p))⁻¹ : ℝ) : ℂ) := by
  have z1 : E (phi i0 i1 * MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1)) = 0 := by
    rw [D1phi N hN i0 i1 h, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [mul_smul_comm, E.map_smul, E_phi_Y hE, smul_zero]
  have z2 : E (HH c N i0 i1 * phi i0 i1) = 0 := by
    unfold HH
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [smul_mul_assoc, E.map_smul, mul_comm (Ym i0 i1 p - Yc i0 i1 p), E_phi_Y hE, smul_zero]
  have e : (phi i0 i1 + HH c N i0 i1) * (phi i0 i1 - gen 1 (-c) N (phi i0 i1)) = 
      ((1 + 4 * Real.pi ^ 2 * 1 : ℝ) : ℂ) • (phi i0 i1 * phi i0 i1) + ((1 + 4 * Real.pi ^ 2 * 1 : ℝ) : ℂ) • (HH c N i0 i1 * phi i0 i1)
      - (c:ℂ) • (phi i0 i1 * MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1)) 
      - (c:ℂ) • (HH c N i0 i1 * MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1)) := by
    rw [genphi]; simp only [MvPolynomial.smul_eq_C_mul]; ring
  rw [e]
  simp only [map_sub, map_add, E.map_smul, z1, z2, E_phiphi hE i0 i1 h, E_HD hE c N hN i0 i1 h, sum_UT, smul_eq_mul]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_zero]
  have hp := Real.pi_pos.ne'
  norm_cast
  field_simp
  ring

/-- the fourth moment does not depend on the expectation -/
lemma E_four {E' : MvPolynomial (Mode d) ℂ →ₗ[ℂ] ℂ} (hE : IsExp E) (hE' : IsExp E') (i0 i1 : Fin d) :
    E ((phi i0 i1 * phi i0 i1) * (phi i0 i1 * phi i0 i1)) = E' ((phi i0 i1 * phi i0 i1) * (phi i0 i1 * phi i0 i1)) := by
  have e : phi i0 i1 * phi i0 i1 = (MvPolynomial.X (ev0 i0, i1) * MvPolynomial.X (ev0 i0, i1) + 
      MvPolynomial.X (ev0 i0, i1) * MvPolynomial.X (-ev0 i0, i1)) + 
      (MvPolynomial.X (-ev0 i0, i1) * MvPolynomial.X (ev0 i0, i1) + 
      MvPolynomial.X (-ev0 i0, i1) * MvPolynomial.X (-ev0 i0, i1) : MvPolynomial (Mode d) ℂ) := by unfold phi; ring
  rw [e]
  simp only [add_mul, mul_add, map_add, hE.X4, hE'.X4]

end alg

section prob
variable {Ω : Type*} [MeasurableSpace Ω] {ν c : ℝ} {N : ℕ} {P : Measure Ω} {u : ℝ → Ω → Mode d → ℂ}

lemma phi_real (S : StationarySolution ν c N P u) (i0 i1 : Fin d) (t : ℝ) (ω : Ω) :
    (MvPolynomial.eval (u t ω) (phi i0 i1)).im = 0 := by
  unfold phi
  rw [map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, S.real]
  simp

lemma HH_real (S : StationarySolution ν c N P u) (c' : ℝ) (N' : ℕ) (i0 i1 : Fin d) (t : ℝ) (ω : Ω) :
    (MvPolynomial.eval (u t ω) (HH c' N' i0 i1)).im = 0 := by
  unfold HH
  rw [map_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [MvPolynomial.smul_eval, map_sub]
  have : MvPolynomial.eval (u t ω) (Yc i0 i1 p) = (starRingEnd ℂ) (MvPolynomial.eval (u t ω) (Ym i0 i1 p)) := by
    unfold Yc Ym
    simp only [map_mul, MvPolynomial.eval_X, S.real]
  rw [this]
  simp [Complex.mul_im, Complex.mul_re]

/-- exact resolvent of the limit equation -/
lemma lim_res (S : StationarySolution ν 0 N P u) (hν : 0 < ν) (i0 i1 : Fin d) (h : i0 ≠ i1) :
    (1 + 4 * Real.pi ^ 2 * ν) * ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re = 2 := by
  have aφ := adm_pf S (phi i0 i1)
  have h1 := lapFp S (phi i0 i1) aφ
  rw [EE_mulp S, E_phiphi (EE_isExp S hν) i0 i1 h] at h1
  have hg := genphi 0 N i0 i1 ν
  rw [neg_zero, Complex.ofReal_zero, zero_smul, sub_zero] at hg
  have e : ∀ t ∈ Set.Ioi (0:ℝ), (Real.exp (-t) : ℂ) * (cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0 -
      cor P u (pf (gen ν 0 N (phi i0 i1))) (pf (phi i0 i1)) t 0) = ((1 + 4 * Real.pi ^ 2 * ν : ℝ) : ℂ) * ((Real.exp (-t) : ℂ) * cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0) := by
    intro t ht
    rw [← cor_sub S _ _ aφ t 0 (le_of_lt ht) le_rfl, hg, cor_smul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul] at h1
  have w1 := exp_int _ _ (contFp S (phi i0 i1) aφ) (fun t ht => cor_bd S aφ aφ t 0 ht le_rfl)
  rw [LI_re _ w1]
  have h2 := congrArg Complex.re h1
  rw [Complex.re_ofReal_mul] at h2
  simpa [LI] using h2

/-- truncation -/
noncomputable def cl (R x : ℝ) : ℝ := max (-R) (min R x)

lemma cl_cont (R : ℝ) : Continuous (cl R) := by unfold cl; fun_prop
lemma cl_bd (R x : ℝ) (hR : 0 ≤ R) : |cl R x| ≤ R := by
  unfold cl; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
lemma cl_abs (R x : ℝ) (hR : 0 ≤ R) : |cl R x| ≤ |x| := by
  unfold cl
  rcases le_total R x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg hR]; exact h.trans (le_abs_self x)
  · rw [min_eq_right h]
    rcases le_total (-R) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg hR, abs_of_nonpos (by linarith)]; linarith
lemma cl_err (R x : ℝ) (hR : 0 < R) : |x - cl R x| ≤ x ^ 2 / R := by
  rw [le_div_iff₀ hR]
  unfold cl
  rcases le_total R x with h | h
  · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
  · rw [min_eq_right h]
    rcases le_total (-R) x with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero, zero_mul]; positivity
    · rw [max_eq_left h2, abs_of_nonpos (by linarith)]; nlinarith

lemma cl_prod (R x y : ℝ) (hR : 0 < R) : |x * y - cl R x * cl R y| ≤ (x ^ 4 + y ^ 4 + x ^ 2 + y ^ 2) / R := by
  have e : x * y - cl R x * cl R y = (x - cl R x) * y + cl R x * (y - cl R y) := by ring
  rw [e]
  have h1 : |(x - cl R x) * y| ≤ x ^ 2 / R * |y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (cl_err R x hR) (abs_nonneg y)
  have h2 : |cl R x * (y - cl R y)| ≤ |x| * (y ^ 2 / R) := by
    rw [abs_mul]; exact mul_le_mul (cl_abs R x hR.le) (cl_err R y hR) (abs_nonneg _) (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [show x ^ 2 / R * |y| + |x| * (y ^ 2 / R) = (x ^ 2 * |y| + |x| * y ^ 2) / R by ring]
  apply div_le_div_of_nonneg_right _ hR.le
  nlinarith [sq_nonneg (x ^ 2 - |y|), sq_nonneg (y ^ 2 - |x|), sq_abs x, sq_abs y]

/-- truncation error for one solution -/
lemma trunc_err (S : StationarySolution ν c N P u) (hν : 0 < ν) (i0 i1 : Fin d) (h : i0 ≠ i1) (t : ℝ) (ht : 0 ≤ t) (R : ℝ) (hR : 0 < R) :
    |(cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re - ∫ ω, cl R ((pf (phi i0 i1) (u t ω)).re) * cl R ((pf (phi i0 i1) (u 0 ω)).re) ∂P| ≤
      (2 * (EE S ((phi i0 i1 * phi i0 i1) * (phi i0 i1 * phi i0 i1))).re + 4) / R := by
  have := S.prob
  have aφ := adm_pf S (phi i0 i1)
  have aφ2 := adm_pf S (phi i0 i1 * phi i0 i1)
  have hre : ∀ s ω, pf (phi i0 i1) (u s ω) = (((pf (phi i0 i1) (u s ω)).re : ℝ) : ℂ) := fun s ω => 
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact phi_real S i0 i1 s ω)
  have n2 : ∀ s ω, ‖pf (phi i0 i1) (u s ω)‖ ^ 2 = (pf (phi i0 i1) (u s ω)).re ^ 2 := by
    intro s ω; rw [hre s ω, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp
  have n4 : ∀ s ω, ‖pf (phi i0 i1 * phi i0 i1) (u s ω)‖ ^ 2 = (pf (phi i0 i1) (u s ω)).re ^ 4 := by
    intro s ω
    have : pf (phi i0 i1 * phi i0 i1) (u s ω) = pf (phi i0 i1) (u s ω) * pf (phi i0 i1) (u s ω) := by simp [pf]
    rw [this, norm_mul, mul_pow, n2]; ring
  have q2 : ∀ s, 0 ≤ s → Integrable (fun ω => (pf (phi i0 i1) (u s ω)).re ^ 2) P := by
    intro s hs; have := (aφ.l2 s hs).integrable_norm_pow (by simp); simpa only [ENNReal.toNNReal_ofNat, NNReal.coe_ofNat, n2] using this
  have q4 : ∀ s, 0 ≤ s → Integrable (fun ω => (pf (phi i0 i1) (u s ω)).re ^ 4) P := by
    intro s hs; have := (aφ2.l2 s hs).integrable_norm_pow (by simp); simpa only [ENNReal.toNNReal_ofNat, NNReal.coe_ofNat, n4] using this
  have v2 : ∀ s, 0 ≤ s → ∫ ω, (pf (phi i0 i1) (u s ω)).re ^ 2 ∂P = 2 := by
    intro s hs
    have h1 := adm_sq S aφ s hs
    simp only [n2] at h1
    rw [h1]
    have h2 := E_phiphi (EE_isExp S hν) i0 i1 h
    have h3 : EE S (phi i0 i1 * phi i0 i1) = ((∫ ω, (pf (phi i0 i1) (u 0 ω)).re ^ 2 ∂P : ℝ) : ℂ) := by
      rw [← EE_mulp S, ← integral_complex_ofReal]; unfold cor
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only; rw [hre 0 ω]; simp; ring
    rw [h3] at h2; exact_mod_cast h2
  have v4 : ∀ s, 0 ≤ s → ∫ ω, (pf (phi i0 i1) (u s ω)).re ^ 4 ∂P = (EE S ((phi i0 i1 * phi i0 i1) * (phi i0 i1 * phi i0 i1))).re := by
    intro s hs
    have h1 := adm_sq S aφ2 s hs
    simp only [n4] at h1
    rw [h1]
    have h3 : EE S ((phi i0 i1 * phi i0 i1) * (phi i0 i1 * phi i0 i1)) = ((∫ ω, (pf (phi i0 i1) (u 0 ω)).re ^ 4 ∂P : ℝ) : ℂ) := by
      rw [← EE_mulp S, ← integral_complex_ofReal]; unfold cor
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have : pf (phi i0 i1 * phi i0 i1) (u 0 ω) = pf (phi i0 i1) (u 0 ω) * pf (phi i0 i1) (u 0 ω) := by simp [pf]
      simp only; rw [this, hre 0 ω]; simp; ring
    rw [h3, Complex.ofReal_re]
  have hcor : (cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re = ∫ ω, (pf (phi i0 i1) (u t ω)).re * (pf (phi i0 i1) (u 0 ω)).re ∂P := by
    have : cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0 = ((∫ ω, (pf (phi i0 i1) (u t ω)).re * (pf (phi i0 i1) (u 0 ω)).re ∂P : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; unfold cor
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only; rw [hre t ω, hre 0 ω]; simp
    rw [this, Complex.ofReal_re]
  have m : ∀ s, Measurable fun ω => (pf (phi i0 i1) (u s ω)).re := fun s => Complex.measurable_re.comp (aφ.meas.comp (S.meas s))
  have w1 : Integrable (fun ω => (pf (phi i0 i1) (u t ω)).re * (pf (phi i0 i1) (u 0 ω)).re) P :=
    ((aφ.l2 t ht).re).integrable_mul ((aφ.l2 0 le_rfl).re)
  have w2 : Integrable (fun ω => cl R ((pf (phi i0 i1) (u t ω)).re) * cl R ((pf (phi i0 i1) (u 0 ω)).re)) P := by
    refine Integrable.mono' (integrable_const (R * R)) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (((cl_cont R).measurable.comp (m t)).mul ((cl_cont R).measurable.comp (m 0))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (cl_bd R _ hR.le) (cl_bd R _ hR.le) (abs_nonneg _) hR.le
  rw [hcor, ← integral_sub w1 w2]
  refine (abs_integral_le_integral_abs).trans ?_
  have w3 : Integrable (fun ω => ((pf (phi i0 i1) (u t ω)).re ^ 4 + (pf (phi i0 i1) (u 0 ω)).re ^ 4 + (pf (phi i0 i1) (u t ω)).re ^ 2 + (pf (phi i0 i1) (u 0 ω)).re ^ 2) / R) P :=
    ((((q4 t ht).add (q4 0 le_rfl)).add (q2 t ht)).add (q2 0 le_rfl)).div_const R
  refine (integral_mono (w1.sub w2).abs w3 fun ω => cl_prod R _ _ hR).trans (le_of_eq ?_)
  have k1 : Integrable (fun ω => (pf (phi i0 i1) (u t ω)).re ^ 4 + (pf (phi i0 i1) (u 0 ω)).re ^ 4) P := (q4 t ht).add (q4 0 le_rfl)
  have k2 : Integrable (fun ω => (pf (phi i0 i1) (u t ω)).re ^ 4 + (pf (phi i0 i1) (u 0 ω)).re ^ 4 + (pf (phi i0 i1) (u t ω)).re ^ 2) P := k1.add (q2 t ht)
  rw [integral_div, integral_add k2 (q2 0 le_rfl), integral_add k1 (q2 t ht), integral_add (q4 t ht) (q4 0 le_rfl),
    v4 t ht, v4 0 le_rfl, v2 t ht, v2 0 le_rfl]
  congr 1; ring

end prob
end LLNS

end PartPJ

section PartPK
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction ENNReal
open OMA.S_arxiv_2403_04911_c2

namespace LLNS
variable {d : ℕ}

lemma cor_le {Ω : Type*} [MeasurableSpace Ω] {ν c : ℝ} {N : ℕ} {P : Measure Ω} {u : ℝ → Ω → Mode d → ℂ}
    (S : StationarySolution ν c N P u) (hν : 0 < ν) (i0 i1 : Fin d) (h : i0 ≠ i1) (t : ℝ) (ht : 0 ≤ t) :
    |(cor P u (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re| ≤ 4 := by
  have aφ := adm_pf S (phi i0 i1)
  refine (Complex.abs_re_le_norm _).trans ((cor_bd S aφ aφ t 0 ht le_rfl).trans (le_of_eq ?_))
  have h2 := E_phiphi (EE_isExp S hν) i0 i1 h
  have hre : ∀ ω, pf (phi i0 i1) (u 0 ω) = (((pf (phi i0 i1) (u 0 ω)).re : ℝ) : ℂ) := fun ω => 
    Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact phi_real S i0 i1 0 ω)
  have h3 : EE S (phi i0 i1 * phi i0 i1) = ((∫ ω, ‖pf (phi i0 i1) (u 0 ω)‖ ^ 2 ∂P : ℝ) : ℂ) := by
    rw [← EE_mulp S, ← integral_complex_ofReal]; unfold cor
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only; rw [hre ω, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp; ring
  rw [h3] at h2
  have h4 : ∫ ω, ‖pf (phi i0 i1) (u 0 ω)‖ ^ 2 ∂P = 2 := by exact_mod_cast h2
  unfold bd; rw [h4]; norm_num

lemma conv_cor {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {u : ∀ N, ℝ → Ω N → Mode d → ℂ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {v : ℝ → Ω' → Mode d → ℂ}
    (cc : ℕ → ℝ) (S : ∀ N, 1 ≤ N → StationarySolution 1 (cc N) N (P N) (u N)) {ν : ℝ} (hν : 0 < ν)
    (Sv : StationarySolution ν 0 0 Q v) (H : ConvergesInLaw P u Q v) (i0 i1 : Fin d) (h : i0 ≠ i1) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => (cor (P N) (u N) (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re) atTop
      (𝓝 (cor Q v (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  set M := 2 * (EE Sv ((phi i0 i1 * phi i0 i1) * (phi i0 i1 * phi i0 i1))).re + 4 with hM
  set R := 3 * (|M| + 1) / ε with hR
  have hR0 : 0 < R := by positivity
  have hMR : M / R < ε / 3 := by
    rw [div_lt_iff₀ hR0, hR]
    have : ε / 3 * (3 * (|M| + 1) / ε) = |M| + 1 := by field_simp
    rw [this]; linarith [le_abs_self M]
  let g : (Fin 4 → ℂ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => cl R ((z 0 + z 1).re) * cl R ((z 2 + z 3).re))
    (((cl_cont R).comp (Complex.continuous_re.comp ((continuous_apply 0).add (continuous_apply 1)))).mul
      ((cl_cont R).comp (Complex.continuous_re.comp ((continuous_apply 2).add (continuous_apply 3))))) (R * R)
    (fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (cl_bd R _ hR0.le) (cl_bd R _ hR0.le) (abs_nonneg _) hR0.le)
  have hc := H 4 ![t, t, 0, 0] ![(ev0 i0, i1), (-ev0 i0, i1), (ev0 i0, i1), (-ev0 i0, i1)]
    (by intro i; fin_cases i <;> simp [ht]) g
  have eg : ∀ (n : ℕ) (ω : Ω n), 
      g (fun i => u n (![t, t, 0, 0] i) ω ((![(ev0 i0, i1), (-ev0 i0, i1), (ev0 i0, i1), (-ev0 i0, i1)] : Fin 4 → Mode d) i)) =
      cl R ((pf (phi i0 i1) (u n t ω)).re) * cl R ((pf (phi i0 i1) (u n 0 ω)).re) := by
    intro n ω
    show cl R _ * cl R _ = _
    simp [pf, phi]
  have eg' : ∀ (ω : Ω'), 
      g (fun i => v (![t, t, 0, 0] i) ω ((![(ev0 i0, i1), (-ev0 i0, i1), (ev0 i0, i1), (-ev0 i0, i1)] : Fin 4 → Mode d) i)) =
      cl R ((pf (phi i0 i1) (v t ω)).re) * cl R ((pf (phi i0 i1) (v 0 ω)).re) := by
    intro ω
    show cl R _ * cl R _ = _
    simp [pf, phi]
  simp only [eg, eg'] at hc
  rw [Metric.tendsto_atTop'] at hc
  obtain ⟨n0, hn0⟩ := hc (ε / 3) (by positivity)
  refine ⟨max n0 1, fun n hn => ?_⟩
  have h1 := hn0 n (lt_of_le_of_lt (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := (lt_of_le_of_lt (le_max_right _ _) hn).le
  have t1 := trunc_err (S n hn1) one_pos i0 i1 h t ht R hR0
  have t2 := trunc_err Sv hν i0 i1 h t ht R hR0
  rw [E_four (EE_isExp (S n hn1) one_pos) (EE_isExp Sv hν) i0 i1] at t1
  rw [Real.dist_eq] at h1 ⊢
  rw [← hM] at t1 t2
  have t1' := abs_le.mp (t1.trans hMR.le)
  have t2' := abs_lt.mp (lt_of_le_of_lt t2 hMR)
  have h1' := abs_lt.mp h1
  rw [abs_lt]
  constructor <;> linarith [t1'.1, t1'.2, t2'.1, t2'.2, h1'.1, h1'.2]

theorem final (hd : 3 ≤ d) (lam : ℝ) (hlam : 0 < lam)
    (hy : lam ^ 2 * omegaD d / (4 * Real.pi ^ 2 * ((d : ℝ) - 2)) < 4 * d / ((d : ℝ) - 1) ^ 2)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    (u : ∀ N, ℝ → Ω N → Mode d → ℂ) {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') (v : ℝ → Ω' → Mode d → ℂ)
    (S : ∀ N : ℕ, 1 ≤ N → StationarySolution 1 (lam * (N : ℝ) ^ (1 - (d : ℝ) / 2)) N (P N) (u N))
    (Sv : StationarySolution (nuEff d lam) 0 0 Q v) (H : ConvergesInLaw P u Q v) : False := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hpi := Real.pi_pos
  have hω := omega_pos hd
  set y := lam ^ 2 * omegaD d / (4 * Real.pi ^ 2 * ((d : ℝ) - 2)) with hyd
  have hd2 : (0:ℝ) < (d:ℝ) - 2 := by linarith
  have hy0 : 0 < y := by positivity
  set ν := nuEff d lam with hνd
  have hνe : ν = Real.sqrt (1 + y) := rfl
  have hν : 0 < ν := by rw [hνe]; positivity
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by simp [hi0, hi1]
  set θ := 1 - 1 / (d:ℝ) with hθ
  have gap : θ * y / 2 < ν - 1 := by
    have h1 : 1 + θ * y / 2 < ν := by
      rw [hνe]
      have hθ0 : 0 ≤ θ := by
        have : 1 / (d:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        rw [hθ]; linarith
      apply Real.lt_sqrt_of_sq_lt
      have h2 : y * ((d:ℝ) - 1) ^ 2 < 4 * d := by
        rwa [lt_div_iff₀ (by have : (0:ℝ) < (d:ℝ) - 1 := by linarith
                             positivity)] at hy
      have h3 : y * θ ^ 2 < 4 * (1 / (d:ℝ)) := by
        have e1 : y * θ ^ 2 = (y * ((d:ℝ) - 1) ^ 2) / (d:ℝ) ^ 2 := by rw [hθ]; field_simp
        have e2 : 4 * (1 / (d:ℝ)) = (4 * d) / (d:ℝ) ^ 2 := by field_simp
        rw [e1, e2]; gcongr
      have h4 : 1 / (d:ℝ) = 1 - θ := by rw [hθ]; ring
      rw [h4] at h3
      nlinarith
    linarith
  set T := omegaD d / ((d:ℝ) - 2) with hT
  have hyT : lam ^ 2 * T = 4 * Real.pi ^ 2 * y := by rw [hyd, hT]; field_simp
  set B0 := θ * T / 2 with hB0
  set B1 := 4 * Real.pi ^ 2 * (ν - 1) / lam ^ 2 with hB1
  have hB01 : B0 < B1 := by
    rw [hB1, lt_div_iff₀ (by positivity)]
    have : B0 * lam ^ 2 = 4 * Real.pi ^ 2 * (θ * y / 2) := by rw [hB0]; linear_combination (θ / 2) * hyT
    rw [this]; gcongr
  obtain ⟨B, hB, hB'⟩ := exists_between hB01
  have ev1 := latt hd i0 i1 h01 (4 * Real.pi ^ 2)⁻¹ (by positivity) B hB
  set X : ℕ → ℝ := fun N => ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (cor (P N) (u N) (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re with hX
  set Xv := ∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * (cor Q v (pf (phi i0 i1)) (pf (phi i0 i1)) t 0).re with hXv
  have hXlim : Tendsto X atTop (𝓝 Xv) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t) * 4) ?_ ?_ ((integrableOn_exp_neg_Ioi 0).mul_const 4) ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      apply ContinuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn
      exact Complex.continuous_re.comp_continuousOn ((contFp (S N hN) (phi i0 i1) (adm_pf (S N hN) _)).mono Set.Ioi_subset_Ici_self)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (cor_le (S N hN) one_pos i0 i1 h01 t (le_of_lt ht)) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (conv_cor _ S hν Sv H i0 i1 h01 t (le_of_lt ht)).const_mul _
  have hXv2 : (1 + 4 * Real.pi ^ 2 * ν) * Xv = 2 := lim_res Sv hν i0 i1 h01
  have hden : 0 < 1 + 4 * Real.pi ^ 2 * ν := by positivity
  have hXvp : 0 < Xv := by
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  set Z := 2 * (1 + 4 * Real.pi ^ 2) + 2 * lam ^ 2 * B with hZ
  have ev2 : ∀ᶠ N in atTop, 4 ≤ X N * Z := by
    filter_upwards [ev1, eventually_ge_atTop 1, hXlim.eventually (lt_mem_nhds hXvp)] with N h1 hN hXp
    have hNp : (0:ℝ) < N := by exact_mod_cast hN
    set c := lam * (N : ℝ) ^ (1 - (d : ℝ) / 2) with hc
    have SN := S N hN
    have hE := EE_isExp SN one_pos
    have hK : (phi i0 i1 + HH c N i0 i1) - ((1:ℝ) : ℂ) • heatGen (phi i0 i1 + HH c N i0 i1) = phi i0 i1 - gen 1 (-c) N (phi i0 i1) := by
      rw [genphi, heat_add, heat_phi]
      have h2 := HH_eq c N hN i0 i1 h01
      have h3 : heatGen (HH c N i0 i1) = HH c N i0 i1 + (c : ℂ) • MvPolynomial.mkDerivation ℂ (nonlin N) (phi i0 i1) := by
        rw [← sub_eq_zero]; rw [← sub_eq_zero] at h2; rw [← neg_eq_zero, ← h2]; ring
      rw [h3, Complex.ofReal_one, one_smul, mul_one, Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul, neg_smul]; abel
    have key := keyD SN (phi i0 i1) (phi i0 i1 + HH c N i0 i1) (fun t ω => phi_real SN i0 i1 t ω)
      (fun t ω => by rw [map_add, Complex.add_im, phi_real SN, HH_real SN]; simp) hK
    rw [E_phiphi hE i0 i1 h01, E_GK hE c N hN i0 i1 h01, Complex.ofReal_re] at key
    have hc2 : c ^ 2 = lam ^ 2 * ((N:ℝ) ^ (d - 2))⁻¹ := by
      rw [hc, mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hNp.le, ← Real.rpow_neg hNp.le]
      congr 1
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h4 : 2 * (1 + 4 * Real.pi ^ 2) + 2 * c ^ 2 * ∑ p ∈ TT N i0, Wt i0 i1 p * ((4 * Real.pi ^ 2)⁻¹ + normSq p + normSq (ev0 i0 - p))⁻¹ ≤ Z := by
      rw [hZ, hc2]
      have : 2 * lam ^ 2 * (((N:ℝ) ^ (d - 2))⁻¹ * ∑ p ∈ TT N i0, Wt i0 i1 p * ((4 * Real.pi ^ 2)⁻¹ + normSq p + normSq (ev0 i0 - p))⁻¹) ≤ 2 * lam ^ 2 * B := by gcongr
      linarith
    have h5 : (4:ℝ) = (2:ℂ).re ^ 2 := by norm_num
    rw [h5]
    exact key.trans (mul_le_mul_of_nonneg_left h4 hXp.le)
  have hfin : 4 ≤ Xv * Z := ge_of_tendsto (hXlim.mul_const Z) ev2
  have hBl : lam ^ 2 * B < 4 * Real.pi ^ 2 * (ν - 1) := by
    rw [hB1, lt_div_iff₀ (by positivity)] at hB'; linarith
  have h6 : Z < 2 * (1 + 4 * Real.pi ^ 2 * ν) := by rw [hZ]; nlinarith
  have h7 : Xv * Z < Xv * (2 * (1 + 4 * Real.pi ^ 2 * ν)) := by gcongr
  nlinarith
end LLNS

end PartPK

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911_c2.main := by
  intro d hd lam hlam hy Ω mΩ P u Ω' mΩ' Q v S Sv H
  exact LLNS.final hd lam hlam hy P u Q v S Sv H
