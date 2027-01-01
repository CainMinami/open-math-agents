import OMAStatements.S_mo_369383
import Mathlib

/-! New: one lemma `F`, for any real star algebra whose elements satisfy `q * star q = star q * q = ν q`, describes the fibres of both the complex and the
quaternionic Hopf map, with the explicit unit `u = star a * c + star b * d` and no case split. The octonionic statements follow from the norm being
multiplicative and definite, and the rotation matrix is checked on entries. -/

open OMA.S_mo_369383 Quaternion
open OMA.S_mo_369383 renaming hNormSq → η, oNormSq → μ, oMul → ω, qRotMat → ρ, e1O → e₁, e2O → e₂, oConj → κ, e4O → e₄

variable (q : H)

theorem n : η q = normSq q := by simp [η, normSq_def']

theorem m : q * star q = η q := by rw [n, self_mul_star]

theorem m' : star q * q = η q := by rw [n, star_mul_self]

theorem N (x y : O) : μ (ω x y) = μ x * μ y := by
  simp [μ, ω, η]
  ring

theorem Z (x : O) : μ x = 0 ↔ x = (0, 0) := by
  simp [μ, n, add_eq_zero_iff_of_nonneg, normSq_nonneg, Prod.ext_iff]

theorem j (z : ℂ × ℂ) : qRotVec (pairToH z) ⟨0, 1, 0, 0⟩ = s2ToPureH (hC z) := by
  set i : H := ⟨0, 1, 0, 0⟩
  ext <;> simp [qRotVec] <;> simp [i, pairToH, s2ToPureH, hC, Complex.normSq_apply] <;> ring

theorem F {A} [Ring A] [StarRing A] [Algebra ℝ A] [Nontrivial A] {ν : A → ℝ} (m : ∀ q, q * star q = algebraMap ℝ A (ν q)) (n : ∀ q, star q * q = algebraMap ℝ A (ν q)) {a b c d : A} (h : ν a + ν b = 1) (i : ν c + ν d = 1) (j : ν a - ν b = ν c - ν d) (k : a * star b = c * star d) : ∃ u, ν u = 1 ∧ (c, d) = (a * u, b * u) := by
  have l := congrArg star k
  simp at l
  have p {a b c d} (i : ν a + ν d = 1) (k : a * star b = c * star d) : a * (star a * c + star b * d) = c := by
    simp only [mul_add, ← mul_assoc, m, k]
    rw [mul_assoc, n, ← Algebra.commutes, ← add_mul, ← map_add, i, map_one, one_mul]
  have q := p (by linarith) l
  rw [add_comm] at q
  have p := p (by linarith) k
  refine ⟨_, ?_, by rw [p, q]⟩
  generalize star a * c + star b * d = u at *
  apply (algebraMap ℝ A).injective
  rw [← i, map_add, ← n, ← n, ← n, ← p, ← q]
  simp [mul_assoc, ← mul_assoc (star a), ← mul_assoc (star b), n, ← mul_add, ← add_mul, ← map_add, h]

theorem I (v : Fin 3 → H) (h : ∑ i, η (v i) = 1) : ∑ i, (η (v i) : H) = 1 := by
  rw [← coe_one, ← h]
  simp [Fin.sum_univ_three]

theorem t (x : O) : μ ((2 : ℝ) • x.1, (2 : ℝ) • x.2) = 4 * μ x := by
  simp [μ, η]
  ring

theorem w : ω (ω e₁ e₂) e₄ = (-(ω e₁ (ω e₂ e₄)).1, -(ω e₁ (ω e₂ e₄)).2) ∧ ω (ω e₁ e₂) e₄ ≠ ω e₁ (ω e₂ e₄) := by
  simp [ω, show e₁.2 = 0 from rfl, show e₂.2 = 0 from rfl, show e₄ = (0, 1) from rfl]
  refine ⟨by ext <;> simp <;> simp [e₁, e₂], fun h ↦ ?_⟩
  replace h := congrArg (·.imK) h
  simp at h
  norm_num [e₁, e₂] at h

theorem r (h : η q = 1) : (ρ q).transpose * ρ q = 1 ∧ (ρ q).det = 1 ∧ (ρ q = 1 ↔ q = 1 ∨ q = -1) := by
  simp [ρ, qRotVec, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three, η, Quaternion.ext_iff, re_one, imI_one, imJ_one, imK_one] at *
  refine ⟨by grind, by grind, fun _ ↦ ?_, by grind⟩
  have : q.imI = 0 := by nlinarith
  have : q.imJ = 0 := by nlinarith
  have : q.imK = 0 := by nlinarith
  simp_all

theorem OMA.solution : type_of% @OMA.S_mo_369383.main := by
  refine ⟨⟨fun z h ↦ ?_, fun u h z ↦ ?_, fun z w h i j ↦ ?_, r, j, fun z ↦ ?_⟩, ⟨fun x h ↦ ?_, fun u h x ↦ ?_, fun x y h i j ↦ ?_, fun v h ↦ ⟨?_, by simp [hProj], by simp [hProj, m, I v h]⟩⟩, N, fun x h ↦ ?_, fun u h x ↦ by simp [N, h], fun x h ↦ ?_, w⟩
  · simp [hC]
    grind
  · have i := Complex.normSq_eq_conj_mul_self (z := u)
    simp [hC, h] at *
    grind
  · simp [hC] at j
    have ⟨u, a, b⟩ := F (ν := Complex.normSq) (by simp [Complex.mul_conj]) (by simp [Complex.normSq_eq_conj_mul_self]) h i j.1 (by simpa [mul_assoc] using congrArg star j.2)
    exact ⟨u, a, by rw [mul_comm u, mul_comm u]; exact b⟩
  · ext i
    fin_cases i <;> simp [ρ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exacts [congrArg (·.imI) (j z), congrArg (·.imJ) (j z), congrArg (·.imK) (j z)]
  · simp [hH, n, normSq_smul] at *
    grind
  · simp [hH, n, mul_assoc] at *
    simp [h, ← mul_assoc u, m, n]
  · simp [hH] at j
    exact F m m' h i j.1 j.2
  · ext1 i j
    have t k : v i * star (v k) * (v k * star (v j)) = η (v k) * (v i * star (v j)) := by
      rw [mul_assoc, ← mul_assoc (star _), m', ← mul_assoc, ← mul_assoc, coe_commutes]
    simp [hProj, Matrix.mul_apply, t, ← Finset.sum_mul, I v h]
  · have := t (ω x.1 (κ x.2))
    rw [N, show μ (κ x.2) = μ x.2 by simp [μ, κ, n]] at this
    change (μ x.1 - μ x.2) ^ 2 + μ (_, _) = 1
    rw [this]
    grind
  · constructor <;> refine ⟨fun i ↦ ?_, fun ⟨i, j⟩ ↦ by simp [hO, ω, κ, i, j]; simp [μ, η]⟩
    all_goals
      replace i := congrArg Prod.fst i
      simp [← Z, hO] at *
      grind
