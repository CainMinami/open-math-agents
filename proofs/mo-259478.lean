-- Upstream: statements/mo-259478.lean (declaration main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_259478
import Mathlib

open OMA.S_mo_259478
open OMA.S_mo_259478 renaming counterexampleM → Mₓ, counterexampleB → Bₓ, IsSymplectic → SpM
open scoped Matrix
open Matrix (transpose_transpose mul_apply trace diag)

open Matrix renaming mul_assoc → mA, fromBlocks → fbM, fromBlocks_multiply → fbP, fromBlocks_transpose → fbT, transpose_mul → trM, fromBlocks_neg → fbN, fromBlocks_diagonal → fbD, diagonal → diM, one_apply → oM, one_mul → oP, mul_one → pO, diagonal_apply → dA, diagonal_apply_eq → dE, transpose_one → tO, fromBlocks_one → bO, mulVec_mulVec → vV
open Fintype renaming sum_sum_type → sT
open Sum renaming inl → sgL, inr → sgR

namespace SB259478

abbrev Sq (n : ℕ) (K : Type) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K

variable {n : ℕ} {K : Type} [CommRing K]

lemma JJ : J n K * J n K = -1 := by
  simp [J, fbP]
  rw [← bO, fbN]; simp

lemma JT : (J n K)ᵀ = -J n K := by
  simp [J, fbT, fbN]

lemma p1 (H : Sq n K) (h : IsHamiltonian H) : H.trace = 0 := by
  have e : ∀ i, H (sgL i) (sgL i) + H (sgR i) (sgR i) = 0 := by
    intro i
    have := congrFun (congrFun h (sgL i)) (sgR i)
    simpa [J, mul_apply, sT, oM, add_comm] using this
  simp only [trace, diag, sT]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero λ i _ ↦ e i

lemma symp_inv (R : Sq n K) (hR : SpM R) :
    (-(J n K) * Rᵀ * J n K) * R = 1 := by
  unfold SpM at hR
  simp only [neg_mul, mA]
  rw [← mA Rᵀ, hR, JJ, neg_neg]

lemma symp_conj (M R : Sq n K) :
    (-(J n K) * Rᵀ * J n K) * (J n K * M) * R = J n K * (Rᵀ * M * R) := by
  rw [mA _ (J n K) _, ← mA (J n K), JJ]
  simp [mA]

end SB259478

open SB259478

theorem OMA.solution : type_of% @OMA.S_mo_259478.main := by
  refine ⟨λ n K _ H h ↦ p1 H h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K _ M P Pinv hM hPP hPP' hH
    apply hM
    have := p1 _ hH
    rwa [Matrix.trace_mul_cycle, hPP, oP] at this
  · intro n K _ A B D hA hD
    have hMs : (fbM A B Bᵀ D)ᵀ = fbM A B Bᵀ D := by
      rw [fbT, hA, hD, transpose_transpose]
    refine ⟨?_, ?_, ?_⟩
    · show J n K * (J n K * _) + (J n K * _)ᵀ * J n K = 0
      rw [← mA, JJ, trM, JT, hMs, mA, neg_mul (J n K), JJ]
      simp
    · intro R hR
      exact ⟨symp_inv R hR, (symp_conj _ R).symm⟩
    · intro u v lam mu hu hv
      set M := fbM A B Bᵀ D with hMdef
      have hK : (J n K * M)ᵀ * J n K = M := by
        rw [trM, JT, hMs, mA, neg_mul (J n K), JJ, neg_neg, pO]
      have h1 : lam * (u ⬝ᵥ (J n K *ᵥ v)) = u ⬝ᵥ (M *ᵥ v) := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hu, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
          vV, hK]
      have h2 : mu * (u ⬝ᵥ (J n K *ᵥ v)) = -(u ⬝ᵥ (M *ᵥ v)) := by
        rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul, ← hv, vV,
          ← mA, JJ, neg_mul, oP, Matrix.neg_mulVec, dotProduct_neg]
      linear_combination h1 + h2
  · intro n K _ M R lam s hR hs hD U
    have hU : SpM U := by
      unfold SpM
      simp [U, J, fbT, fbP]
      constructor <;> ext i j <;> simp [oM] <;> split_ifs <;> first | simp | linear_combination hs | linear_combination -hs
    have key : Rᵀ * M * R = fbM 0 (diM lam) (diM lam) 0 := by
      rw [symp_conj] at hD
      have : Rᵀ * M * R = -(J n K * (J n K * (Rᵀ * M * R))) := by
        rw [← mA, JJ]; simp
      rw [this, hD]
      simp [J, fbP, -fbD]
      rw [fbN]; congr 1 <;> ext i j <;> simp [dA] <;> split_ifs <;> simp
    have e (P : Sq n K) :
        (R * U)ᵀ * P * (R * U) = Uᵀ * (Rᵀ * P * R) * U := by
      simp only [trM, mA]
    constructor
    · unfold SpM at hR hU ⊢
      rw [e, hR, hU]
    · rw [e, key]
      simp [U, fbT, fbP, -fbD]
      refine ⟨?_, ?_⟩ <;> ext i j <;> simp [dA] <;> split_ifs <;> first | simp | linear_combination (lam i) * hs | linear_combination -(lam i) * hs
  · intro n K _ L Linv Q s sInv hL hL' hQ hs hQJ R
    let T : Sq n K :=
      fbM (diM s) 0 0 (diM s)
    have hS : Tᵀ = T := by simp [T]
    constructor
    · unfold SpM
      have e : Rᵀ * J n K * R = Tᵀ * (Qᵀ * (Linvᵀ * J n K * Linv) * Q) * T := by
        simp only [R, T, trM, mA]
      rw [e, hQJ, hS]
      simp [T, J, fbP, -fbD]
      constructor
      · funext i; simp; linear_combination (s i * sInv i + 1) * hs i
      · ext i j
        by_cases h : i = j
        · subst h; simp; linear_combination (s i * sInv i + 1) * hs i
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    · have e : Rᵀ * (Lᵀ * L) * R =
          Tᵀ * (Qᵀ * ((L * Linv)ᵀ * (L * Linv)) * Q) * T := by
        simp only [R, T, trM, mA]
      rw [e, hL, tO, oP, pO, hQ, pO, hS]
      simp [T]
  · intro n K _ A Ainv B D hA hAA hAA' hS
    have hAi : Ainvᵀ = Ainv := by
      calc Ainvᵀ = Ainvᵀ * Aᵀ * Ainv := by
            rw [hA, mA, hAA, pO]
        _ = Ainv := by rw [← trM, hAA, tO, oP]
    refine ⟨fbM 1 (-(Ainv * B)) 0 1, ?_, A, D - Bᵀ * (Ainv * B), ?_⟩
    · unfold SpM
      simp [J, fbT, fbP, hS]
    · have hAB : A * (Ainv * B) = B := by rw [← mA, hAA, oP]
      simp [fbT, fbP, hAi, mA, hAA', hAB, -fbD]
      try abel
  · intro K _ _ _
    have hJM : J 2 K * Mₓ K = fbM (Bₓ K)ᵀ 0 0 (-Bₓ K) := by
      simp [J, Mₓ, fbP]
    have hB4 : Bₓ K ^ 4 = (-4 : K) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_succ, Bₓ, mul_apply, Fin.sum_univ_two] <;> norm_num
    have hBT4 : (Bₓ K)ᵀ ^ 4 = (-4 : K) • 1 := by
      rw [← Matrix.transpose_pow, hB4]; simp
    have hJM4 : (J 2 K * Mₓ K) ^ 4 = (-4 : K) • 1 := by
      rw [hJM, Matrix.fromBlocks_diagonal_pow, hBT4, neg_pow, hB4]
      rw [← bO, Matrix.fromBlocks_smul]; simp; norm_num
    refine ⟨?_, hJM4, ?_, ?_⟩
    · simp [Mₓ, fbT]
    · rintro ⟨R, a, d, hR, hRD⟩
      have hRinv := symp_inv R hR
      set Ri := -(J 2 K) * Rᵀ * J 2 K with hRi
      have hRinv' : R * Ri = 1 := mul_eq_one_comm.mp hRinv
      have hc := symp_conj (Mₓ K) R
      rw [← hRi, hRD] at hc
      have h4 : (Ri * (J 2 K * Mₓ K) * R) ^ 4 =
          Ri * (J 2 K * Mₓ K) ^ 4 * R :=
        Units.conj_pow ⟨Ri, R, hRinv, hRinv'⟩ _ 4
      rw [hc, hJM4] at h4
      simp only [Matrix.mul_smul, Matrix.smul_mul, pO, hRinv] at h4
      have e := congrFun (congrFun h4 (sgL 0)) (sgL 0)
      simp [pow_succ, J, fbP, -fbD] at e
      nlinarith [sq_nonneg (a 0 * d 0), sq_nonneg (a 0), sq_nonneg (d 0)]
    · refine ⟨fbM 1 (diM ![-1/2, 1/2]) (diM ![1, -1]) (diM ![1/2, 1/2]), ?_,
        !![2, -2; -2, -2], !![-1/2, -1/2; -1/2, 1/2], ?_⟩
      all_goals
        try unfold SpM
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [J, Mₓ, Bₓ, mul_apply, sT,
            oM, dA] <;> norm_num
  · intro K _ _ _ _ M hM
    have L7 : ∀ p q r t : K, p * t - q * r = 1 →
        p * (M (sgL 0) (sgL 0) * q + M (sgL 0) (sgR 0) * t)
          + r * (M (sgL 0) (sgR 0) * q + M (sgR 0) (sgR 0) * t) = 0 → IsSympDiag M := by
      intro p q r t hdet hoff
      have hb : M (sgR 0) (sgL 0) = M (sgL 0) (sgR 0) := by
        have := congrFun (congrFun hM (sgL 0)) (sgR 0)
        simpa using this
      set R : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
        fbM (!![p]) (!![q]) (!![r]) (!![t]) with hR
      refine ⟨R, λ _ ↦ (Rᵀ * M * R) (sgL 0) (sgL 0),
        λ _ ↦ (Rᵀ * M * R) (sgR 0) (sgR 0), ?_, ?_⟩
      · unfold SpM
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [R, J, mul_apply, sT] <;> first | ring1 | linear_combination hdet | linear_combination -hdet
      · have h12 : (Rᵀ * M * R) (sgL 0) (sgR 0) = 0 := by
          simp [R, mul_apply, sT, hb]
          linear_combination hoff
        have h21 : (Rᵀ * M * R) (sgR 0) (sgL 0) = 0 := by
          simp [R, mul_apply, sT, hb]
          linear_combination hoff
        ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
        · simp only [Matrix.fromBlocks_apply₁₁, dE]; rfl
        · simpa using h12
        · simpa using h21
        · simp only [Matrix.fromBlocks_apply₂₂, dE]; rfl
    by_cases ha : M (sgL 0) (sgL 0) = 0
    · by_cases hd : M (sgR 0) (sgR 0) = 0
      · exact L7 1 (-1/2) 1 (1/2) (by ring) (by rw [ha, hd]; ring)
      · exact L7 1 0 (-(M (sgL 0) (sgR 0)) / M (sgR 0) (sgR 0)) 1 (by ring)
          (by rw [ha]; field_simp; ring)
    · exact L7 1 (-(M (sgL 0) (sgR 0)) / M (sgL 0) (sgL 0)) 0 1 (by ring)
        (by field_simp; ring)
