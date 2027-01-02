import OMAStatements.S_mo_412013_c2
import Mathlib

open OMA.S_mo_412013_c2

namespace W4b412013

def dot (x y : R) : ℝ := ∑ i, x i * y i

/-- The derivation `D_{a,b} x = (a × b) × x + 3 a × (b × x) + 3 (a·b) x - 3 (b·x) a`. -/
def der (a b x : R) : R := fun k =>
  cross (cross a b) x k + 3 * cross a (cross b x) k + 3 * dot a b * x k - 3 * dot b x * a k

def derL (a b : R) : R →ₗ[ℝ] R where
  toFun := der a b
  map_add' x y := by
    funext k
    fin_cases k <;> simp [der, cross, dot, Fin.sum_univ_succ] <;> ring
  map_smul' c x := by
    funext k
    fin_cases k <;> simp [der, cross, dot, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 4000000 in
theorem derL_mem (a b : R) : IsG2 (derL a b) := by
  intro x y
  funext k
  change der a b (cross x y) k = cross (der a b x) y k + cross x (der a b y) k
  fin_cases k <;> simp [der, cross, dot, Fin.sum_univ_succ] <;> ring

theorem der_self (a b : R) : der a b a = (4 * dot a a) • b - (4 * dot a b) • a := by
  funext k
  fin_cases k <;> simp [der, cross, dot, Fin.sum_univ_succ] <;> ring

variable {k : ℕ}

/-- The derivative of `x ↦ S(x, ..., x)`. -/
def Df (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => R) ℝ) (z : R) : R →L[ℝ] ℝ :=
  (S.linearDeriv fun _ => z).comp (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ R)

theorem Df_apply (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => R) ℝ) (z h : R) :
    Df S z h = ∑ i, S (Function.update (fun _ => z) i h) := by
  simp [Df, ContinuousMultilinearMap.linearDeriv_apply]

theorem hasDf (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => R) ℝ) (z : R) :
    HasFDerivAt (fun x : R => S fun _ => x) (Df S z) z := by
  have h1 := S.hasFDerivAt fun _ => z
  exact HasFDerivAt.comp z h1 (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ R).hasFDerivAt

theorem dot_pos {z : R} (hz : z ≠ 0) : 0 < dot z z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- The key identity: `(z·z) Df(z) h = k f(z) (z·h)`. -/
theorem key (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => R) ℝ) (hS : Invariant S) (z h : R) :
    dot z z * Df S z h = k * (S fun _ => z) * dot z h := by
  have e := hS (derL z h) (derL_mem z h) fun _ => z
  have e : Df S z (derL z h z) = 0 := by rw [Df_apply]; exact e
  have e1 : derL z h z = (4 * dot z z) • h - (4 * dot z h) • z := der_self z h
  have e2 : Df S z z = k * S fun _ => z := by
    rw [Df_apply]
    simp
  rw [e1, map_sub, map_smul, map_smul, e2, smul_eq_mul, smul_eq_mul] at e
  linear_combination e / 4

noncomputable def N (z : R) : ℝ := √(dot z z)

theorem hasN {z : R} (hz : z ≠ 0) : ∃ L : R →L[ℝ] ℝ, HasFDerivAt N L z ∧ ∀ h, L h = dot z h / N z := by
  have h1 : HasFDerivAt (fun z : R => dot z z)
      (∑ i : Fin 7, (z i • (ContinuousLinearMap.proj i : R →L[ℝ] ℝ) +
        z i • (ContinuousLinearMap.proj i : R →L[ℝ] ℝ))) z := by
    unfold dot
    apply HasFDerivAt.fun_sum
    intro i _
    exact (hasFDerivAt_apply i z).mul (hasFDerivAt_apply i z)
  refine ⟨_, h1.sqrt (dot_pos hz).ne', fun h => ?_⟩
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib.symm.trans rfl, ← two_mul]
  change 1 / (2 * N z) * (2 * dot z h) = _
  have : N z ≠ 0 := (Real.sqrt_pos.mpr (dot_pos hz)).ne'
  field_simp

/-- `f(z) = c |z|ᵏ` away from zero. -/
theorem radial (S : ContinuousMultilinearMap ℝ (fun _ : Fin k => R) ℝ) (hS : Invariant S) :
    ∃ c : ℝ, ∀ z : R, z ≠ 0 → (S fun _ => z) = c * N z ^ k := by
  have pos {z : R} (hz : z ≠ 0) : 0 < N z := Real.sqrt_pos.mpr (dot_pos hz)
  have der0 (z : R) (hz : z ≠ 0) : HasFDerivAt (fun z : R => (S fun _ => z) / N z ^ k)
      (0 : R →L[ℝ] ℝ) z := by
    obtain ⟨L, hL, hL'⟩ := hasN hz
    have hp := (pos hz).ne'
    have h1 := (hasDf S z).mul
      ((hasDerivAt_inv (pow_ne_zero k hp)).comp_hasFDerivAt z (hL.pow k))
    refine (h1.congr_fderiv ?_)
    ext1 h
    have hk := key S hS z h
    have hN : dot z z = N z * N z := (Real.mul_self_sqrt (dot_pos hz).le).symm
    rw [hN] at hk
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply, hL', ContinuousLinearMap.neg_apply]
    have hD : Df S z h = k * (S fun _ => z) * dot z h / (N z * N z) := by
      rw [eq_div_iff (mul_ne_zero hp hp)]
      linear_combination hk
    rw [hD]
    rcases k with _ | k
    · simp
    · simp only [Function.comp_apply, nsmul_eq_mul, Nat.add_sub_cancel]
      generalize (S fun _ => z) = s
      generalize dot z h = d
      generalize N z = r at hp
      push_cast
      field_simp
      ring
  have conn : IsPreconnected ({0}ᶜ : Set R) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  obtain ⟨c, hc⟩ := isOpen_compl_singleton.exists_is_const_of_fderiv_eq_zero conn
    (fun z hz => (der0 z hz).differentiableAt.differentiableWithinAt) (fun z hz => (der0 z hz).fderiv)
  refine ⟨c, fun z hz => ?_⟩
  rw [← hc z hz, div_mul_cancel₀ _ (pow_ne_zero k (pos hz).ne')]

theorem dot_sq (z : R) : dot z z = ∑ i, z i ^ 2 := by simp [dot, sq]

theorem even_case (m : ℕ) (S : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m) => R) ℝ)
    (hS : Invariant S) : ∃ c : ℝ, ∀ x : R, (S fun _ => x) = c * (∑ i, x i ^ 2) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨S fun _ => 0, fun x => ?_⟩
    rw [pow_zero, mul_one]
    congr 1
    funext i
    exact absurd i.2 (by simp)
  · obtain ⟨c, hc⟩ := radial S hS
    refine ⟨c, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      rw [S.map_coord_zero ⟨0, by omega⟩ rfl]
      simp [hm.ne']
    · rw [hc x hx, pow_mul, N, Real.sq_sqrt (dot_pos hx).le, dot_sq]

theorem odd_case (m : ℕ) (S : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * m + 1) => R) ℝ)
    (hS : Invariant S) (x : R) : (S fun _ => x) = 0 := by
  obtain ⟨c, hc⟩ := radial S hS
  by_cases hx : x = 0
  · subst hx
    exact S.map_coord_zero ⟨0, by omega⟩ rfl
  · have h1 := hc x hx
    have h2 := hc (-x) (neg_ne_zero.mpr hx)
    have h3 : (S fun _ => -x) = -S fun _ => x := by
      have := S.map_smul_univ (fun _ => (-1 : ℝ)) fun _ => x
      simpa [pow_succ, pow_mul] using this
    have h4 : N (-x) = N x := by simp [N, dot]
    rw [h3, h4, ← h1] at h2
    linarith

end W4b412013

open W4b412013

theorem OMA.solution : type_of% @OMA.S_mo_412013_c2.main :=
  ⟨fun S hS => even_case 3 S hS, even_case, odd_case⟩
