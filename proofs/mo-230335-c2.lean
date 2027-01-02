import OMAStatements.S_mo_230335_c2
import Mathlib

namespace MO230335C2

open Polynomial OMA.S_mo_230335_c2

lemma card_filter_le (m d₁ d₂ : ℕ) :
    ((Finset.HasAntidiagonal.antidiagonal m).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂)).card ≤ min d₁ d₂ + 1 := by
  have h1 : ((Finset.HasAntidiagonal.antidiagonal m).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂)).card ≤ d₁ + 1 := by
    calc _ ≤ (Finset.range (d₁ + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun x => x.1)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro x hx y hy hxy
            simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
            simp only at hxy
            ext <;> omega
      _ = d₁ + 1 := Finset.card_range _
  have h2 : ((Finset.HasAntidiagonal.antidiagonal m).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂)).card ≤ d₂ + 1 := by
    calc _ ≤ (Finset.range (d₂ + 1)).card := by
          apply Finset.card_le_card_of_injOn (fun x => x.2)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
            simp only [Finset.coe_range, Set.mem_Iio]
            omega
          · intro x hx y hy hxy
            simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
            simp only at hxy
            ext <;> omega
      _ = d₂ + 1 := Finset.card_range _
  omega

lemma bound (P Q : ℤ[X]) (d₁ d₂ : ℕ) (A B : ℤ) (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂)
    (hA : ∀ k, |P.coeff k| ≤ A) (hB : ∀ k, |Q.coeff k| ≤ B) (m : ℕ) :
    |(P * Q).coeff m| ≤ ((min d₁ d₂ + 1 : ℕ) : ℤ) * A * B := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hsum : (P * Q).coeff m = ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter
      (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂), P.coeff x.1 * Q.coeff x.2 := by
    rw [coeff_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with h
    · rfl
    · by_cases h1 : x.1 ≤ d₁
      · have h2 : d₂ < x.2 := by omega
        rw [Q.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
      · rw [P.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega)), zero_mul]
  rw [hsum]
  calc _ ≤ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂),
          |P.coeff x.1 * Q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂), A * B := by
          apply Finset.sum_le_sum
          intro x _
          rw [abs_mul]
          exact mul_le_mul (hA _) (hB _) (abs_nonneg _) hA0
    _ = (((Finset.HasAntidiagonal.antidiagonal m).filter (fun x : ℕ × ℕ => x.1 ≤ d₁ ∧ x.2 ≤ d₂)).card : ℤ) * (A * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((min d₁ d₂ + 1 : ℕ) : ℤ) * (A * B) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA0 hB0)
          exact_mod_cast card_filter_le m d₁ d₂
    _ = _ := by ring

lemma ones_coeff (d k : ℕ) : (ones d).coeff k = if k ≤ d then 1 else 0 := by
  unfold ones
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_ite_eq (Finset.range (d + 1)) k (fun _ => (1 : ℤ))]
  simp [Finset.mem_range]

lemma ones_deg (d : ℕ) : (ones d).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [ones_coeff, if_neg (by exact_mod_cast not_le.2 hk)]

lemma ones_abs (d k : ℕ) : |(ones d).coeff k| ≤ 1 := by
  rw [ones_coeff]; split_ifs <;> simp

lemma ones_prod (d₁ d₂ : ℕ) :
    (ones d₁ * ones d₂).coeff (min d₁ d₂) = ((min d₁ d₂ + 1 : ℕ) : ℤ) := by
  rw [coeff_mul]
  have : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal (min d₁ d₂), (ones d₁).coeff x.1 * (ones d₂).coeff x.2 = 1 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ones_coeff, ones_coeff, if_pos (by omega), if_pos (by omega), mul_one]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.Nat.card_antidiagonal]
  simp

end MO230335C2

theorem OMA.solution : type_of% @OMA.S_mo_230335_c2.main := by
  refine ⟨MO230335C2.bound, fun d₁ d₂ => ⟨MO230335C2.ones_deg d₁, MO230335C2.ones_deg d₂,
    MO230335C2.ones_abs d₁, MO230335C2.ones_abs d₂, MO230335C2.ones_prod d₁ d₂⟩, ?_⟩
  intro P Q d₁ d₂ b₁ b₂ hP hQ hA hB m
  have hA' : ∀ k, |P.coeff k| ≤ 2 ^ b₁ - 1 := fun k => by have := hA k; omega
  have hB' : ∀ k, |Q.coeff k| ≤ 2 ^ b₂ - 1 := fun k => by have := hB k; omega
  have h := MO230335C2.bound P Q d₁ d₂ _ _ hP hQ hA' hB' m
  have hc : min d₁ d₂ + 1 ≤ 2 ^ Nat.clog 2 (min d₁ d₂ + 1) := Nat.le_pow_clog (by norm_num) _
  have hc' : ((min d₁ d₂ + 1 : ℕ) : ℤ) ≤ 2 ^ Nat.clog 2 (min d₁ d₂ + 1) := by exact_mod_cast hc
  have p1 : (1 : ℤ) ≤ 2 ^ b₁ := one_le_pow₀ (by norm_num)
  have p2 : (1 : ℤ) ≤ 2 ^ b₂ := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℤ) < ((min d₁ d₂ + 1 : ℕ) : ℤ) := by positivity
  rw [pow_add, pow_add]
  calc |(P * Q).coeff m| ≤ ((min d₁ d₂ + 1 : ℕ) : ℤ) * (2 ^ b₁ - 1) * (2 ^ b₂ - 1) := h
    _ < ((min d₁ d₂ + 1 : ℕ) : ℤ) * 2 ^ b₁ * 2 ^ b₂ := by
        have : (2 ^ b₁ - 1) * (2 ^ b₂ - 1) < (2 : ℤ) ^ b₁ * 2 ^ b₂ := by nlinarith
        nlinarith
    _ ≤ 2 ^ Nat.clog 2 (min d₁ d₂ + 1) * 2 ^ b₁ * 2 ^ b₂ := by
        have : (0 : ℤ) ≤ 2 ^ b₁ * 2 ^ b₂ := by positivity
        nlinarith
    _ = 2 ^ b₁ * 2 ^ b₂ * 2 ^ Nat.clog 2 (min d₁ d₂ + 1) := by ring
