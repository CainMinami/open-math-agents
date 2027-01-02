import OMAStatements.S_mo_143865

-- Problem: Asymptotic growth of recurrence relation (mo-143865)
-- Credit: @kintonc
-- Credit: @sashaMSU for the common dyadic estimates
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/748315ede466fb01064d08e3a1844102965193af/proofs/mo-143865.lean

namespace ProofMO143865

open OMA.S_mo_143865

lemma q13 {a : ℝ} {x y : ℕ → ℝ} (hx : Recurs a x) (hy : Recurs a y) :
    ∀ n : ℕ, 1 ≤ n → x n = y n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hx.1, hy.1]
    · have hn2' : 2 ≤ n := hn2
      have q99 : ∀ i j : ℕ, 0 < i → 0 < j → i + j = n → cost a x i j = cost a y i j := by grind [cost]
      obtain ⟨i₁, j₁, hi₁, hj₁, hij₁, hx₁⟩ := (hx.2 n hn2').2
      obtain ⟨i₂, j₂, hi₂, hj₂, hij₂, hy₂⟩ := (hy.2 n hn2').2
      have h1 : y n ≤ x n := by
        rw [hx₁, q99 i₁ j₁ hi₁ hj₁ hij₁]
        exact (hy.2 n hn2').1 i₁ j₁ hi₁ hj₁ hij₁
      have h2 : x n ≤ y n := by
        rw [hy₂, ← q99 i₂ j₂ hi₂ hj₂ hij₂]
        exact (hx.2 n hn2').1 i₂ j₂ hi₂ hj₂ hij₂
      linarith

lemma q15 {x y g : ℕ → ℝ} (hxy : ∀ n : ℕ, 1 ≤ n → x n = y n) :
    OrderOf x g ↔ OrderOf y g := by
  constructor <;> rintro ⟨c, C, hc, hC, N, hN⟩ <;> refine ⟨c, C, hc, hC, max N 1, fun n hn => ?_⟩
  · grind
  · grind

lemma q34 {a : ℝ} {x y : ℕ → ℝ} (hxy : ∀ n : ℕ, 1 ≤ n → x n = y n)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (x (i + j) = cost a x i j ↔ y (i + j) = cost a y i j) := by
  simp only [cost, hxy (i + j) (by omega), hxy i hi, hxy j hj]

lemma q36 (a : ℝ) (x : ℕ → ℝ) (i j : ℕ) : cost a x i j = cost a x j i := by grind [cost]

lemma q4 {x : ℕ → ℝ} {r₁ r₂ : ℝ} (h : r₁ < r₂)
    (h1 : OrderOf x (fun n => (n : ℝ) ^ r₁))
    (h2 : OrderOf x (fun n => (n : ℝ) ^ r₂)) : False := by
  obtain ⟨c₁, C₁, hc₁, hC₁, N₁, hN₁⟩ := h1
  obtain ⟨c₂, C₂, hc₂, hC₂, N₂, hN₂⟩ := h2
  have q85 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (r₂ - r₁)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  rw [Filter.tendsto_atTop_atTop] at q85
  obtain ⟨N₃, hN₃⟩ := q85 (C₁ / c₂ + 1)
  let n := max (max N₁ N₂) (max N₃ 1)
  have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_max_left _ _)
  have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_max_left _ _)
  have hn3 : N₃ ≤ n := le_trans (le_max_left N₃ 1) (le_max_right _ _)
  have q77 : (0 : ℝ) < (n : ℝ) := by positivity
  have q123 : x n < C₁ * (n : ℝ) ^ r₁ := (hN₁ n hn1).2
  have q119 : c₂ * (n : ℝ) ^ r₂ < x n := (hN₂ n hn2).1
  have hlt : c₂ * (n : ℝ) ^ r₂ < C₁ * (n : ℝ) ^ r₁ := lt_trans q119 q123
  have q100 : (n : ℝ) ^ r₂ = (n : ℝ) ^ r₁ * (n : ℝ) ^ (r₂ - r₁) := by
    rw [← Real.rpow_add q77]
    ring
  rw [q100] at hlt
  have q66 : 0 < (n : ℝ) ^ r₁ := Real.rpow_pos_of_pos q77 r₁
  have q73 : (n : ℝ) ^ (r₂ - r₁) < C₁ / c₂ := by
    rw [lt_div_iff₀ hc₂]
    nlinarith
  have hge := hN₃ n hn3
  linarith

lemma q6 {x : ℕ → ℝ} {r₁ r₂ : ℝ}
    (h1 : OrderOf x (fun n => (n : ℝ) ^ r₁))
    (h2 : OrderOf x (fun n => (n : ℝ) ^ r₂)) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact False.elim (q4 h h1 h2)
  · exact h
  · exact False.elim (q4 h h2 h1)

lemma q0 {x : ℕ → ℝ} {r : ℝ} (_hr : 0 < r)
    (hlog : OrderOf x (fun n => (n : ℝ) ^ 2 * Real.log n))
    (q100 : OrderOf x (fun n => (n : ℝ) ^ r)) : False := by
  obtain ⟨c₁, C₁, hc₁, hC₁, N₁, hN₁⟩ := hlog
  obtain ⟨c₂, C₂, hc₂, hC₂, N₂, hN₂⟩ := q100
  by_cases hr2 : r ≤ 2
  · have q85 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at q85
    obtain ⟨N₃, hN₃⟩ := q85 (C₂ / c₁ + 1)
    let n := max (max N₁ N₂) (max N₃ 2)
    have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_max_left _ _)
    have hn3 : N₃ ≤ n := le_trans (le_max_left N₃ 2) (le_max_right _ _)
    have q84 : 2 ≤ n := le_trans (le_max_right N₃ 2) (le_max_right _ _)
    have q72 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) q84
    have q77 : (0 : ℝ) < (n : ℝ) := by linarith
    have h1 : c₁ * ((n : ℝ) ^ 2 * Real.log n) < x n := (hN₁ n hn1).1
    have h2 : x n < C₂ * (n : ℝ) ^ r := (hN₂ n hn2).2
    have hle : (n : ℝ) ^ r ≤ (n : ℝ) ^ 2 := by
      have hle' := Real.rpow_le_rpow_of_exponent_le q72 hr2
      simpa using hle'
    have h3 : C₂ * (n : ℝ) ^ r ≤ C₂ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hle hC₂.le
    have h4 : c₁ * (n : ℝ) ^ 2 * Real.log n < C₂ * (n : ℝ) ^ 2 := by linarith
    have q63 : Real.log n < C₂ / c₁ := by
      rw [lt_div_iff₀ hc₁]
      nlinarith
    have hge := hN₃ n hn3
    linarith
  · push Not at hr2
    let δ := (r - 2) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_rem : 0 < r - (2 + δ) := by dsimp [δ]; linarith
    have q85 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (r - (2 + δ))) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hδ_rem).comp tendsto_natCast_atTop_atTop
    rw [Filter.tendsto_atTop_atTop] at q85
    obtain ⟨N₃, hN₃⟩ := q85 (C₁ / (δ * c₂) + 1)
    let n := max (max N₁ N₂) (max N₃ 2)
    have hn1 : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_max_left _ _)
    have hn3 : N₃ ≤ n := le_trans (le_max_left N₃ 2) (le_max_right _ _)
    have q77 : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : c₂ * (n : ℝ) ^ r < x n := (hN₂ n hn2).1
    have h2 : x n < C₁ * ((n : ℝ) ^ 2 * Real.log n) := (hN₁ n hn1).2
    have q31 : Real.log n ≤ (n : ℝ) ^ δ / δ := by
      have q51 : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos q77 δ
      have q115 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ - 1 := Real.log_le_sub_one_of_pos q51
      rw [Real.log_rpow q77 δ] at q115
      rw [le_div_iff₀' hδ_pos]
      grind
    have q54 : (n : ℝ) ^ 2 * (n : ℝ) ^ δ = (n : ℝ) ^ (2 + δ) := by
      have h := Real.rpow_add q77 2 δ
      simpa using h.symm
    have h3 : C₁ * ((n : ℝ) ^ 2 * Real.log n) ≤ (C₁ / δ) * (n : ℝ) ^ (2 + δ) := by
      have q120 : (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ δ / δ) :=
        mul_le_mul_of_nonneg_left q31 (sq_nonneg (n : ℝ))
      have heq : (n : ℝ) ^ 2 * ((n : ℝ) ^ δ / δ) = (n : ℝ) ^ (2 + δ) / δ := by grind
      rw [heq] at q120
      calc C₁ * ((n : ℝ) ^ 2 * Real.log n)
          ≤ C₁ * ((n : ℝ) ^ (2 + δ) / δ) := mul_le_mul_of_nonneg_left q120 hC₁.le
        _ = (C₁ / δ) * (n : ℝ) ^ (2 + δ) := by ring
    have h4 : c₂ * (n : ℝ) ^ r < (C₁ / δ) * (n : ℝ) ^ (2 + δ) := by linarith
    have q33 : (n : ℝ) ^ r = (n : ℝ) ^ (2 + δ) * (n : ℝ) ^ (r - (2 + δ)) := by
      rw [← Real.rpow_add q77]
      ring
    rw [q33] at h4
    have q61 : 0 < (n : ℝ) ^ (2 + δ) := Real.rpow_pos_of_pos q77 (2 + δ)
    have q73 : (n : ℝ) ^ (r - (2 + δ)) < C₁ / (δ * c₂) := by
      rw [lt_div_iff₀ (mul_pos hδ_pos hc₂)]
      have q120 : (n : ℝ) ^ (2 + δ) * (c₂ * (n : ℝ) ^ (r - (2 + δ)) * δ) <
          (n : ℝ) ^ (2 + δ) * C₁ := by
        have h4' : (n : ℝ) ^ (2 + δ) * (c₂ * (n : ℝ) ^ (r - (2 + δ))) <
            (n : ℝ) ^ (2 + δ) * (C₁ / δ) := by linarith
        have h5 := lt_of_mul_lt_mul_left h4' q61.le
        have h6 : c₂ * (n : ℝ) ^ (r - (2 + δ)) * δ < C₁ := (lt_div_iff₀ hδ_pos).mp h5
        exact mul_lt_mul_of_pos_left h6 q61
      nlinarith
    have hge := hN₃ n hn3
    linarith

-- Regime 1: 0 < a < 1
def P_lt (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => a * P_lt a (n + 1) + 2 * (n + 1 : ℝ)

lemma q39 (a : ℝ) : ∀ n : ℕ, 1 ≤ n → P_lt a (n + 1) = a * P_lt a n + 2 * (n : ℝ)
  | 0, h => by omega
  | k + 1, _ => by aesop

lemma q38 (a : ℝ) : ∀ n : ℕ, 1 ≤ n →
    (1 - a) * (P_lt a (n + 1) - P_lt a n) = 2 * (1 - a ^ n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | h2
    · have hk : k = 0 := by omega
      subst hk
      simp [P_lt]
      ring
    · have hk : 1 ≤ k := by omega
      have ihk := ih hk
      have q127 := q39 a (k + 1) (by omega)
      have q122 := q39 a k hk
      rw [pow_succ']
      push_cast at q127 ⊢
      linear_combination a * ihk + (1 - a) * q127 - (1 - a) * q122

lemma q29 (a : ℝ) : ∀ n : ℕ, 1 ≤ n →
    (1 - a) ^ 2 * P_lt a n = 2 * ((n : ℝ) - 1 - (n : ℝ) * a + a ^ n) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | h2
    · have hk : k = 0 := by omega
      subst hk
      simp [P_lt]
    · have hk : 1 ≤ k := by omega
      have ihk := ih hk
      have q106 := q38 a k hk
      push_cast
      linear_combination ihk + (1 - a) * q106

lemma q12 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ d : ℕ, 1 - a ^ d ≤ (1 - a) * (d : ℝ) := by
  intro d
  induction d with
  | zero => simp
  | succ k ih =>
    have q121 : a ^ k ≤ 1 := pow_le_one₀ ha0.le ha1.le
    have h1a : 0 ≤ 1 - a := by linarith
    rw [pow_succ']
    push_cast
    nlinarith

lemma q21 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i + 2 ≤ j) :
    cost a (P_lt a) i j < cost a (P_lt a) (i + 1) (j - 1) := by
  have hj1 : 1 ≤ j - 1 := by omega
  have hd1 : (1 - a) * (P_lt a (i + 1) - P_lt a i) = 2 * (1 - a ^ i) := q38 a i hi
  have hd2 : (1 - a) * (P_lt a j - P_lt a (j - 1)) = 2 * (1 - a ^ (j - 1)) := by
    have h := q38 a (j - 1) hj1
    grind
  have h1a : 0 < 1 - a := by linarith
  have q37 : (1 - a) * (cost a (P_lt a) (i + 1) (j - 1) - cost a (P_lt a) i j) =
      2 * ((1 - a) * ((j - 1 - i : ℕ) : ℝ) - a ^ (i + 1) * (1 - a ^ (j - 1 - i))) := by
    have q98 : j = (i + 1) + (j - 1 - i) := by omega
    have q69 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      have : 1 ≤ j := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    have q52 : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - 1 - (i : ℝ) := by
      rw [Nat.cast_sub (by omega), q69]
    simp only [cost]
    rw [q69, q52]
    push_cast
    have q83 : a ^ j = a ^ (i + 1) * a ^ (j - 1 - i) := by grind
    have q47 : a * a ^ (j - 1) = a ^ j := by grind
    linear_combination a * hd1 - a * hd2 + 2 * q83 + 2 * q47
  have hle_d : 1 - a ^ (j - 1 - i) ≤ (1 - a) * ((j - 1 - i : ℕ) : ℝ) :=
    q12 ha0 ha1 (j - 1 - i)
  have q45 : a ^ (i + 1) < 1 := pow_lt_one₀ ha0.le ha1 (by omega)
  have q51 : 0 < 1 - a ^ (j - 1 - i) := by
    have : a ^ (j - 1 - i) < 1 := pow_lt_one₀ ha0.le ha1 (by omega)
    grind
  have hstrict : a ^ (i + 1) * (1 - a ^ (j - 1 - i)) < (1 - a) * ((j - 1 - i : ℕ) : ℝ) := by nlinarith
  have q126 : 0 < (1 - a) * (cost a (P_lt a) (i + 1) (j - 1) - cost a (P_lt a) i j) := by grind
  have hpos' : 0 < cost a (P_lt a) (i + 1) (j - 1) - cost a (P_lt a) i j :=
    (mul_pos_iff_of_pos_left h1a).mp q126
  linarith

lemma q24 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      P_lt a (i + j) ≤ cost a (P_lt a) i j ∧
      (P_lt a (i + j) = cost a (P_lt a) i j ↔ i = 1 ∨ j = 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hi hj
    rcases eq_or_lt_of_le hi with rfl | hi2
    · have h1 : cost a (P_lt a) 1 j = P_lt a (1 + j) := by
        rw [Nat.add_comm 1 j, q39 a j hj]
        simp [cost, P_lt]
      rw [h1]
      exact ⟨le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
    · rcases eq_or_lt_of_le hj with rfl | hj2
      · have h1 : cost a (P_lt a) i 1 = P_lt a (i + 1) := by
          rw [q39 a i hi]
          simp [cost, P_lt]
        rw [h1]
        exact ⟨le_rfl, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
      · have hlt : P_lt a (i + j) < cost a (P_lt a) i j := by
          by_cases hij : i ≤ j
          · have q90 := q21 ha0 ha1 (by omega : 1 ≤ i - 1) (by omega : (i - 1) + 2 ≤ j + 1)
            have q114 : (i - 1) + 1 = i := by omega
            have q107 : (j + 1) - 1 = j := by omega
            rw [q114, q107] at q90
            have hih := (ih (i - 1) (by omega) (j + 1) (by omega) (by omega)).1
            have q117 : (i - 1) + (j + 1) = i + j := by omega
            rw [q117] at hih
            linarith
          · have hij' : j < i := by omega
            rw [q36]
            have q90 := q21 ha0 ha1 (by omega : 1 ≤ j - 1) (by omega : (j - 1) + 2 ≤ i + 1)
            have q114 : (j - 1) + 1 = j := by omega
            have q107 : (i + 1) - 1 = i := by omega
            rw [q114, q107] at q90
            have hih := (ih (j - 1) (by omega) (i + 1) (by omega) (by omega)).1
            have q117 : (j - 1) + (i + 1) = i + j := by omega
            rw [q117] at hih
            linarith
        refine ⟨hlt.le, ?_⟩
        constructor
        · intro h
          linarith
        · rintro (rfl | rfl) <;> omega

lemma q27 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : Recurs a (P_lt a) := by
  refine ⟨rfl, fun n hn => ⟨?_, ?_⟩⟩
  · intro i j hi hj hij
    rw [← hij]
    exact (q24 ha0 ha1 i j hi hj).1
  · refine ⟨1, n - 1, by omega, by omega, by omega, ?_⟩
    have h := (q24 ha0 ha1 1 (n - 1) (by omega) (by omega)).2.mpr (Or.inl rfl)
    rwa [show 1 + (n - 1) = n by omega] at h

lemma q19 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    OrderOf (P_lt a) (fun n => (n : ℝ) ^ (1 : ℝ)) := by
  have h1a : 0 < 1 - a := by linarith
  refine ⟨1 / (1 - a), 3 / (1 - a), div_pos one_pos h1a, div_pos (by norm_num) h1a,
    Nat.ceil (2 / (1 - a)) + 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have q64 := q29 a n hn1
  have q102 : 2 / (1 - a) ≤ (n : ℝ) := by
    have hceil : 2 / (1 - a) ≤ (Nat.ceil (2 / (1 - a)) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / (1 - a)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 / (1 - a)) ≤ n)
    grind
  have h1an : 2 ≤ (1 - a) * (n : ℝ) := (div_le_iff₀' h1a).mp q102
  have q51 : 0 < a ^ n := pow_pos ha0 n
  have q62 : a ^ n ≤ 1 := pow_le_one₀ ha0.le ha1.le
  dsimp only
  rw [Real.rpow_one]
  constructor
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h1a]
    have q120 : (1 - a) * (1 * (n : ℝ)) < (1 - a) * (P_lt a n * (1 - a)) := by grind
    exact lt_of_mul_lt_mul_left q120 h1a.le
  · rw [div_mul_eq_mul_div, lt_div_iff₀ h1a]
    have q120 : (1 - a) * (P_lt a n * (1 - a)) < (1 - a) * (3 * (n : ℝ)) := by grind
    exact lt_of_mul_lt_mul_left q120 h1a.le

-- Regime 2: a = 1
def P_eq (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1)

lemma q43 (i j : ℕ) : cost 1 P_eq i j = P_eq (i + j) := by grind [cost, P_eq]

lemma q26 : Recurs 1 P_eq := by
  refine ⟨by simp [P_eq], fun n hn => ⟨?_, ?_⟩⟩
  · intro i j _ _ hij
    rw [← hij, q43]
  · exact ⟨1, n - 1, by omega, by omega, by omega, by rw [q43, show 1 + (n - 1) = n by omega]⟩

lemma q20 : OrderOf P_eq (fun n => (n : ℝ) ^ (2 : ℝ)) := by
  refine ⟨1 / 3, 2, by norm_num, by norm_num, 2, fun n hn => ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have q77 : (0 : ℝ) < (n : ℝ) := by linarith
  have q100 : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := Real.rpow_two (n : ℝ)
  dsimp only
  rw [q100]
  simp only [P_eq]
  constructor
  · nlinarith
  · nlinarith

-- Regime 3: 1 < a
def P_gt (a : ℝ) (n : ℕ) : ℝ :=
  if h : n < 2 then 0
  else a * (P_gt a (n / 2) + P_gt a (n - n / 2)) + 2 * (n / 2 : ℕ) * (n - n / 2 : ℕ)
termination_by n
decreasing_by all_goals omega

lemma q48 (a : ℝ) : P_gt a 1 = 0 := by simp [P_gt]

lemma q40 (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    P_gt a (2 * k) = 2 * a * P_gt a k + 2 * (k : ℝ) ^ 2 := by
  rw [P_gt]
  have q128 : ¬ (2 * k < 2) := by omega
  have h1 : (2 * k) / 2 = k := by omega
  have h2 : 2 * k - k = k := by omega
  simp only [q128, ↓reduceDIte, h1, h2]
  ring

lemma q46 (a : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    P_gt a (2 * k + 1) = a * (P_gt a k + P_gt a (k + 1)) + 2 * (k : ℝ) * ((k : ℝ) + 1) := by
  rw [P_gt]
  have q128 : ¬ (2 * k + 1 < 2) := by omega
  have h1 : (2 * k + 1) / 2 = k := by omega
  have h2 : 2 * k + 1 - k = k + 1 := by omega
  simp only [q128, ↓reduceDIte, h1, h2]
  push_cast
  ring

lemma q25 {a : ℝ} (ha : 1 < a) : ∀ n : ℕ, 2 ≤ n →
    2 ≤ P_gt a (n + 1) - 2 * P_gt a n + P_gt a (n - 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have hk1 : 1 ≤ k := by omega
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [show 1 + 1 + 1 = 2 * 1 + 1 by rfl, show 1 + 1 = 2 * 1 by rfl,
          show 2 * 1 - 1 = 1 by rfl, q46 a (by omega), q40 a (by omega), q48]
        have h2 : P_gt a 2 = 2 := by
          rw [show (2 : ℕ) = 2 * 1 by rfl, q40 a (by omega), q48]
          ring
        rw [h2]
        push_cast
        linarith
      · have q86 : 2 ≤ k := by omega
        have q116 : k + k + 1 = 2 * k + 1 := by omega
        have q130 : k + k = 2 * k := by omega
        have q118 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [q116, q130, q118, q46 a hk1, q40 a hk1, q46 a (by omega : 1 ≤ k - 1)]
        have q124 : k - 1 + 1 = k := by omega
        rw [q124]
        have hih := ih k (by omega) q86
        have q120 : a * (P_gt a (k + 1) - 2 * P_gt a k + P_gt a (k - 1)) ≥ a * 2 :=
          mul_le_mul_of_nonneg_left hih (by linarith)
        have q93 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by aesop
        rw [q93] at *
        have q129 : a * (P_gt a k + P_gt a (k + 1)) + 2 * (k : ℝ) * ((k : ℝ) + 1) -
            2 * (2 * a * P_gt a k + 2 * (k : ℝ) ^ 2) +
            (a * (P_gt a (k - 1) + P_gt a k) + 2 * ((k : ℝ) - 1) * (((k : ℝ) - 1) + 1)) =
            a * (P_gt a (k + 1) - 2 * P_gt a k + P_gt a (k - 1)) := by ring
        rw [q129]
        linarith
    · subst hk
      have hk1 : 1 ≤ k := by omega
      have q116 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      have q130 : 2 * k + 1 - 1 = 2 * k := by omega
      rw [q116, q130, q40 a (by omega : 1 ≤ k + 1), q46 a hk1, q40 a hk1]
      push_cast
      linarith

lemma q17 {a : ℝ} (ha : 1 < a) : ∀ n : ℕ, 1 ≤ n →
    2 ≤ P_gt a (n + 1) - P_gt a n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hn with h1 | h2
    · have hk : k = 0 := by omega
      subst hk
      rw [show 0 + 1 + 1 = 2 * 1 by rfl, q40 a (by omega), q48]
      norm_num
    · have hih := ih (by omega)
      have q97 := q25 ha (k + 1) (by omega)
      have q114 : k + 1 - 1 = k := by omega
      rw [q114] at q97
      linarith

lemma q41 {a : ℝ} (ha : 1 < a) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    P_gt a m ≤ P_gt a n := by
  induction hmn with
  | refl => exact le_rfl
  | step h ih =>
    have q106 := q17 ha _ (le_trans hm h)
    linarith

lemma q5 {a : ℝ} (ha : 1 < a) {i : ℕ} (hi : 1 ≤ i) :
    ∀ d : ℕ, 1 ≤ d →
      2 * (d : ℝ) ≤ (P_gt a (i + 1 + d) - P_gt a (i + d)) - (P_gt a (i + 1) - P_gt a i) := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hd with h1 | h2
    · have hk : k = 0 := by omega
      subst hk
      have q97 := q25 ha (i + 1) (by omega)
      have q114 : i + 1 - 1 = i := by omega
      rw [q114] at q97
      rw [show i + 1 + (0 + 1) = i + 1 + 1 by omega, show i + (0 + 1) = i + 1 by omega]
      push_cast
      linarith
    · have hih := ih (by omega)
      have q97 := q25 ha (i + k + 1) (by omega)
      have q114 : i + k + 1 - 1 = i + k := by omega
      rw [q114] at q97
      have q116 : i + 1 + (k + 1) = i + k + 1 + 1 := by omega
      have q130 : i + (k + 1) = i + k + 1 := by omega
      have q104 : i + 1 + k = i + k + 1 := by omega
      rw [q104] at hih
      rw [q116, q130]
      push_cast
      linarith

lemma q23 {a : ℝ} (ha : 1 < a) {i j : ℕ} (hi : 1 ≤ i) (hij : i + 2 ≤ j) :
    cost a (P_gt a) (i + 1) (j - 1) < cost a (P_gt a) i j := by
  let d := j - 1 - i
  have hd : 1 ≤ d := by omega
  have hj1 : i + d = j - 1 := by omega
  have hj2 : i + 1 + d = j := by omega
  have q113 := q5 ha hi d hd
  rw [hj1, hj2] at q113
  have q69 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have q57 : (d : ℝ) = (j : ℝ) - 1 - (i : ℝ) := by
    dsimp [d]
    rw [Nat.cast_sub (by omega), q69]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have q120 : a * (2 * (d : ℝ)) ≤
      a * ((P_gt a j - P_gt a (j - 1)) - (P_gt a (i + 1) - P_gt a i)) :=
    mul_le_mul_of_nonneg_left q113 (by linarith)
  have q106 : cost a (P_gt a) (i + 1) (j - 1) - cost a (P_gt a) i j =
      2 * (d : ℝ) - a * ((P_gt a j - P_gt a (j - 1)) - (P_gt a (i + 1) - P_gt a i)) := by
    simp only [cost]
    rw [q69, q57]
    push_cast
    ring
  have hlt : 2 * (d : ℝ) - a * (2 * (d : ℝ)) < 0 := by aesop
  linarith

lemma q18 {a : ℝ} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h1 : i ≤ j + 1) (h2 : j ≤ i + 1) :
    cost a (P_gt a) i j = P_gt a (i + j) := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have q98 : j = i + 1 := by omega
    subst q98
    rw [show i + (i + 1) = 2 * i + 1 by omega, q46 a hi]
    simp only [cost]
    push_cast
    ring
  · rw [show i + i = 2 * i by omega, q40 a hi]
    simp only [cost]
    ring
  · have q105 : i = j + 1 := by omega
    subst q105
    rw [q36, show j + 1 + j = 2 * j + 1 by omega, q46 a hj]
    simp only [cost]
    push_cast
    ring

lemma q22 {a : ℝ} (ha : 1 < a) :
    ∀ d i j : ℕ, 1 ≤ i → 1 ≤ j → (j - i) + (i - j) = d →
      P_gt a (i + j) ≤ cost a (P_gt a) i j ∧
      (P_gt a (i + j) = cost a (P_gt a) i j ↔ i ≤ j + 1 ∧ j ≤ i + 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j hi hj hd
    by_cases hbal : i ≤ j + 1 ∧ j ≤ i + 1
    · have heq := q18 (a := a) hi hj hbal.1 hbal.2
      rw [heq]
      exact ⟨le_rfl, ⟨fun _ => hbal, fun _ => rfl⟩⟩
    · have hlt : P_gt a (i + j) < cost a (P_gt a) i j := by
        by_cases hij : i + 2 ≤ j
        · have q90 := q23 ha hi hij
          have hd' : (j - 1 - (i + 1)) + ((i + 1) - (j - 1)) < d := by omega
          have hih := (ih _ hd' (i + 1) (j - 1) (by omega) (by omega) rfl).1
          have q117 : (i + 1) + (j - 1) = i + j := by omega
          rw [q117] at hih
          linarith
        · have hji : j + 2 ≤ i := by omega
          rw [q36]
          have q90 := q23 ha hj hji
          have hd' : (i - 1 - (j + 1)) + ((j + 1) - (i - 1)) < d := by omega
          have hih := (ih _ hd' (j + 1) (i - 1) (by omega) (by omega) rfl).1
          have q117 : (j + 1) + (i - 1) = i + j := by omega
          rw [q117] at hih
          linarith
      refine ⟨hlt.le, ⟨fun h => by linarith, fun h => absurd h hbal⟩⟩

lemma q28 {a : ℝ} (ha : 1 < a) : Recurs a (P_gt a) := by
  refine ⟨by rw [P_gt]; simp, fun n hn => ⟨?_, ?_⟩⟩
  · intro i j hi hj hij
    rw [← hij]
    exact (q22 ha _ i j hi hj rfl).1
  · refine ⟨n / 2, n - n / 2, by omega, by omega, by omega, ?_⟩
    have q96 : n / 2 ≤ (n - n / 2) + 1 := by omega
    have q103 : n - n / 2 ≤ n / 2 + 1 := by omega
    have h := q18 (a := a) (by omega : 1 ≤ n / 2) (by omega : 1 ≤ n - n / 2) q96 q103
    rw [show n / 2 + (n - n / 2) = n by omega] at h
    exact h.symm

lemma q16 : ∀ m : ℕ, P_gt 2 (2 ^ m) = (1 / 2 : ℝ) * (m : ℝ) * ((2 ^ m : ℕ) : ℝ) ^ 2 := by
  intro m
  induction m with
  | zero => simp [q48]
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have q121 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [q121, q40 2 hk, ih]
    push_cast
    ring

lemma q10 (m : ℕ) : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
  calc ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by ring
    _ = ((2 : ℝ) * 2) ^ m := by rw [← mul_pow]
    _ = (4 : ℝ) ^ m := by norm_num

lemma q14 (a : ℝ) : ∀ m : ℕ, (2 - a) * P_gt a (2 ^ m) = (4 : ℝ) ^ m - (2 * a) ^ m := by
  intro m
  induction m with
  | zero => simp [q48]
  | succ k ih =>
    have hk : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have q121 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [q121, q40 a hk]
    have h4 : ((2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) ^ k := by
      push_cast
      exact q10 k
    rw [h4]
    calc (2 - a) * (2 * a * P_gt a (2 ^ k) + 2 * (4 : ℝ) ^ k)
        = 2 * a * ((2 - a) * P_gt a (2 ^ k)) + 2 * (2 - a) * (4 : ℝ) ^ k := by ring
      _ = 2 * a * ((4 : ℝ) ^ k - (2 * a) ^ k) + 2 * (2 - a) * (4 : ℝ) ^ k := by rw [ih]
      _ = (4 : ℝ) ^ (k + 1) - (2 * a) ^ (k + 1) := by ring

/-- Compare opposite ends of each dyadic interval once for all three regimes. -/
private lemma dyadic {a : ℝ} (ha : 1 < a) {g : ℕ → ℝ}
    (mono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → g i ≤ g j)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ m : ℕ, 1 ≤ m →
      c * g (2^(m+1)) < P_gt a (2^m) ∧ P_gt a (2^(m+1)) < C * g (2^m)) :
    OrderOf (P_gt a) g := by
  refine ⟨c,C,hc,hC,2,fun n hn => ?_⟩
  let m := Nat.log 2 n
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hlo : 2^m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hhi : n ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide) n).le
  have hp : 2 ≤ 2^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
  obtain ⟨hl,hu⟩ := bounds m hm
  exact ⟨(mul_le_mul_of_nonneg_left (mono _ _ hn hhi) hc.le).trans_lt
    (hl.trans_le (q41 ha (by omega) hlo)), (q41 ha (by omega) hhi).trans_lt
    (hu.trans_le (mul_le_mul_of_nonneg_left (mono _ _ hp hlo) hC.le))⟩

/-- Away from criticality, the larger exponential dominates the difference. -/
private lemma power_growth {a b d r u : ℝ} (ha : 1 < a) (hr : 0 < r)
    (hu : 0 ≤ u) (hub : u < b) (hd : 0 < d) (hb : (2 : ℝ)^r = b)
    (h : ∀ m : ℕ, d * P_gt a (2^m) = b^m - u^m) :
    OrderOf (P_gt a) (fun n => (n : ℝ)^r) := by
  have hb0 := hu.trans_lt hub
  have hp (m : ℕ) : ((2^m : ℕ) : ℝ)^r = b^m := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m : ℝ) r, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, hb]
  refine dyadic ha (fun i j _ hij => Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hij) hr.le) (c := (b-u)/(2*d*b^2)) (C := 2*b/d)
    (by have := sub_pos.mpr hub; positivity) (by positivity) ?_
  rintro (_|m) hm
  · omega
  rw [hp, hp]
  constructor
  · apply (mul_lt_mul_iff_right₀ hd).mp
    rw [h, pow_succ b (m+1), pow_succ b m, pow_succ u m]
    have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hub.le m) hu
    have hpos := mul_pos (sub_pos.mpr hub) (pow_pos hb0 m)
    field_simp
    linarith
  · apply (mul_lt_mul_iff_right₀ hd).mp
    rw [h, pow_succ b (m+1)]
    field_simp
    linarith [pow_nonneg hu (m+1+1), mul_pos (pow_pos hb0 (m+1)) hb0]

lemma q9 {a : ℝ} (ha1 : 1 < a) (ha2 : a < 2) :
    OrderOf (P_gt a) (fun n => (n : ℝ) ^ (2 : ℝ)) :=
  power_growth ha1 (by norm_num) (u := 2*a) (b := 4) (d := 2-a)
    (by linarith) (by linarith) (by linarith) (by norm_num) (q14 a)

lemma q7 : OrderOf (P_gt 2) (fun n => (n : ℝ)^2 * Real.log n) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine dyadic (by norm_num : (1:ℝ) < 2) ?_ (c := 1/(32*Real.log 2))
    (C := 8/Real.log 2) (by positivity) (by positivity) ?_
  · intro i j hi hij
    have hab : (i : ℝ) ≤ j := by exact_mod_cast hij
    have hone : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hab 2)
      (Real.log_le_log (by linarith) hab) (Real.log_nonneg hone) (by positivity)
  intro m hm
  rw [q16, q16]
  push_cast
  rw [Real.log_pow, Real.log_pow, pow_succ (2 : ℝ) m]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  constructor <;> field_simp <;> linarith

lemma q8 {a : ℝ} (ha2 : 2 < a) :
    OrderOf (P_gt a) (fun n => (n : ℝ) ^ (1 + Real.log a / Real.log 2)) := by
  have ha1 : 1 < a := by linarith
  have ha0 : 0 < a := by linarith
  have q80 : 0 < a - 2 := by linarith
  let r := 1 + Real.log a / Real.log 2
  have q35 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have q82 : 0 < r := by
    have : 0 < Real.log a / Real.log 2 := div_pos (Real.log_pos ha1) q35
    grind
  have q70 : (2 : ℝ) ^ r = 2 * a := by
    have h2 : (2 : ℝ) ^ (Real.log a / Real.log 2) = a := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have heq : Real.log 2 * (Real.log a / Real.log 2) = Real.log a := by grind
      rw [heq, Real.exp_log ha0]
    dsimp [r]
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, h2]
  refine power_growth ha1 q82 (u := 4) (b := 2*a) (d := a-2)
    (by norm_num) (by linarith) q80 q70 ?_
  intro m
  linear_combination -q14 a m

end ProofMO143865

theorem OMA.solution : type_of% @OMA.S_mo_143865.main := by
  intro a ha
  rcases lt_trichotomy a 1 with ha_lt1 | rfl | ha_gt1
  · -- Regime 1: 0 < a < 1
    have q108 : OMA.S_mo_143865.Recurs a (ProofMO143865.P_lt a) :=
      ProofMO143865.q27 ha ha_lt1
    refine ⟨⟨ProofMO143865.P_lt a, q108⟩, fun x hx => ?_⟩
    have hxy := ProofMO143865.q13 hx q108
    have q91 : OMA.S_mo_143865.OrderOf x (fun n => (n : ℝ) ^ (1 : ℝ)) :=
      (ProofMO143865.q15 hxy).mpr (ProofMO143865.q19 ha ha_lt1)
    refine ⟨fun r _hr => ?_, fun ha2 => by linarith, fun i j hi hj => ?_⟩
    · constructor
      · intro hordr
        exact Or.inl ⟨ha_lt1, ProofMO143865.q6 hordr q91⟩
      · grind
    · rw [ProofMO143865.q34 hxy hi hj]
      rw [(ProofMO143865.q24 ha ha_lt1 i j hi hj).2]
      constructor
      · grind
      · grind
  · -- Regime 2: a = 1
    have q108 : OMA.S_mo_143865.Recurs 1 ProofMO143865.P_eq := ProofMO143865.q26
    refine ⟨⟨ProofMO143865.P_eq, q108⟩, fun x hx => ?_⟩
    have hxy := ProofMO143865.q13 hx q108
    have q95 : OMA.S_mo_143865.OrderOf x (fun n => (n : ℝ) ^ (2 : ℝ)) :=
      (ProofMO143865.q15 hxy).mpr ProofMO143865.q20
    refine ⟨fun r _hr => ?_, fun h => by norm_num at h, fun i j hi hj => ?_⟩
    · constructor
      · intro hordr
        exact Or.inr (Or.inl ⟨le_rfl, by norm_num, ProofMO143865.q6 hordr q95⟩)
      · grind
    · rw [ProofMO143865.q34 hxy hi hj, ProofMO143865.q43]
      exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => rfl⟩
  · -- Regime 3: 1 < a
    have q108 : OMA.S_mo_143865.Recurs a (ProofMO143865.P_gt a) :=
      ProofMO143865.q28 ha_gt1
    refine ⟨⟨ProofMO143865.P_gt a, q108⟩, fun x hx => ?_⟩
    have hxy := ProofMO143865.q13 hx q108
    refine ⟨fun r hr => ?_, fun ha2 => ?_, fun i j hi hj => ?_⟩
    · rcases lt_trichotomy a 2 with ha_lt2 | rfl | ha_gt2
      · have q95 : OMA.S_mo_143865.OrderOf x (fun n => (n : ℝ) ^ (2 : ℝ)) :=
          (ProofMO143865.q15 hxy).mpr (ProofMO143865.q9 ha_gt1 ha_lt2)
        constructor
        · intro hordr
          exact Or.inr (Or.inl ⟨ha_gt1.le, ha_lt2, ProofMO143865.q6 hordr q95⟩)
        · grind
      · have q49 : OMA.S_mo_143865.OrderOf x (fun n => (n : ℝ) ^ 2 * Real.log n) :=
          (ProofMO143865.q15 hxy).mpr ProofMO143865.q7
        constructor
        · intro hordr
          exact False.elim (ProofMO143865.q0 hr q49 hordr)
        · simp
      · have q44 : OMA.S_mo_143865.OrderOf x (fun n => (n : ℝ) ^ (1 + Real.log a / Real.log 2)) :=
          (ProofMO143865.q15 hxy).mpr (ProofMO143865.q8 ha_gt2)
        constructor
        · intro hordr
          exact Or.inr (Or.inr ⟨ha_gt2, ProofMO143865.q6 hordr q44⟩)
        · grind
    · subst ha2
      exact (ProofMO143865.q15 hxy).mpr ProofMO143865.q7
    · rw [ProofMO143865.q34 hxy hi hj]
      rw [(ProofMO143865.q22 ha_gt1 _ i j hi hj rfl).2]
      constructor
      · grind
      · grind

