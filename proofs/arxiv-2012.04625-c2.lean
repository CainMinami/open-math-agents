import OMAStatements.S_arxiv_2012_04625_c2
import Mathlib

namespace MoMArx201204625

open OMA.S_arxiv_2012_04625_c2

lemma rec (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    signFlip b n = -(b : ℤ) * signFlip b (n / b) + ((n % b : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [signFlip, Nat.ofDigits]
  · unfold signFlip
    rw [Nat.digits_def' (by omega) hn]
    simp only [Nat.ofDigits]
    ring

lemma rec2 (b : ℕ) (hb : 2 ≤ b) (q s : ℕ) (hs : s < b) :
    signFlip b (b * q + s) = -(b : ℤ) * signFlip b q + s := by
  rw [rec b hb]
  have h1 : (b * q + s) / b = q := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
  have h2 : (b * q + s) % b = s := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [h1, h2]

lemma inj (b : ℕ) (hb : 2 ≤ b) : Function.Injective (signFlip b) := by
  have key : ∀ s : ℕ, ∀ n₁ n₂ : ℕ, n₁ + n₂ = s → signFlip b n₁ = signFlip b n₂ → n₁ = n₂ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro n₁ n₂ hs he
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · omega
      rw [rec b hb n₁, rec b hb n₂] at he
      have hr1 := Nat.mod_lt n₁ (show 0 < b by omega)
      have hr2 := Nat.mod_lt n₂ (show 0 < b by omega)
      set x := signFlip b (n₁ / b) - signFlip b (n₂ / b) with hx
      have hdiff : ((n₁ % b : ℕ) : ℤ) - ((n₂ % b : ℕ) : ℤ) = b * x := by rw [hx]; linarith
      have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
      have hr1' : ((n₁ % b : ℕ) : ℤ) < b := by exact_mod_cast hr1
      have hr2' : ((n₂ % b : ℕ) : ℤ) < b := by exact_mod_cast hr2
      have hx0 : x = 0 := by
        rcases lt_trichotomy x 0 with h | h | h
        · have : x ≤ -1 := by omega
          nlinarith
        · exact h
        · have : 1 ≤ x := by omega
          nlinarith
      have hm : n₁ % b = n₂ % b := by
        have : ((n₁ % b : ℕ) : ℤ) = ((n₂ % b : ℕ) : ℤ) := by rw [hx0] at hdiff; linarith
        exact_mod_cast this
      have hq : n₁ / b = n₂ / b := by
        have hlt : n₁ / b + n₂ / b < s := by
          have a1 : n₁ / b ≤ n₁ := Nat.div_le_self _ _
          have a2 : n₂ / b ≤ n₂ := Nat.div_le_self _ _
          rcases Nat.eq_zero_or_pos n₁ with h1 | h1
          · have : 0 < n₂ := by omega
            have := Nat.div_lt_self this (show 1 < b by omega)
            omega
          · have := Nat.div_lt_self h1 (show 1 < b by omega)
            omega
        exact ih _ hlt _ _ rfl (by rw [hx] at hx0; linarith)
      rw [← Nat.div_add_mod n₁ b, ← Nat.div_add_mod n₂ b, hq, hm]
  exact fun n₁ n₂ h => key _ n₁ n₂ rfl h

lemma U_mul (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : ((b : ℤ) + 1) * U b k = (b : ℤ) ^ (2 * k) - 1 := by
  have hd : b + 1 ∣ b ^ (2 * k) - 1 := by
    have h1 : b + 1 ∣ b ^ 2 - 1 := ⟨b - 1, by
      zify [show 1 ≤ b ^ 2 by nlinarith, show 1 ≤ b by omega]; ring⟩
    have h2 : b ^ 2 - 1 ∣ (b ^ 2) ^ k - 1 ^ k := Nat.sub_dvd_pow_sub_pow _ _ _
    rw [one_pow, ← pow_mul] at h2
    exact h1.trans h2
  unfold U
  have h1 : 1 ≤ b ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
  have h0 := Nat.mul_div_cancel' hd
  have h3 := congrArg (fun x : ℕ => (x : ℤ)) h0
  simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h3
  exact h3

lemma U_succ (b : ℕ) (hb : 2 ≤ b) (k : ℕ) : U b (k + 1) = (b : ℤ) ^ 2 * U b k + (b - 1) := by
  have h1 := U_mul b hb k
  have h2 := U_mul b hb (k + 1)
  have hne : ((b : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hne
  rw [h2, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  linear_combination (-(b : ℤ) ^ 2) * h1

lemma U_zero (b : ℕ) : U b 0 = 0 := by simp [U]

lemma bounds (b : ℕ) (hb : 2 ≤ b) (k : ℕ) :
    ∀ n < b ^ (2 * k), -(b : ℤ) * U b k ≤ signFlip b n ∧ signFlip b n ≤ U b k := by
  induction k with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [signFlip, U_zero, Nat.ofDigits]
  | succ k ih =>
    intro n hn
    have hb0 : 0 < b := by omega
    have hq : n / b / b < b ^ (2 * k) := by
      rw [Nat.div_lt_iff_lt_mul hb0, Nat.div_lt_iff_lt_mul hb0]
      calc n < b ^ (2 * (k + 1)) := hn
        _ = b ^ (2 * k) * b * b := by ring
    obtain ⟨hl, hu⟩ := ih _ hq
    rw [rec b hb n, rec b hb (n / b), U_succ b hb]
    have hi := Nat.mod_lt n hb0
    have hj := Nat.mod_lt (n / b) hb0
    have hi' : ((n % b : ℕ) : ℤ) ≤ b - 1 := by
      have : n % b ≤ b - 1 := by omega
      have h : ((n % b : ℕ) : ℤ) ≤ ((b - 1 : ℕ) : ℤ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    have hj' : ((n / b % b : ℕ) : ℤ) ≤ b - 1 := by
      have : n / b % b ≤ b - 1 := by omega
      have h : ((n / b % b : ℕ) : ℤ) ≤ ((b - 1 : ℕ) : ℤ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    have hi0 : (0 : ℤ) ≤ ((n % b : ℕ) : ℤ) := by positivity
    have hj0 : (0 : ℤ) ≤ ((n / b % b : ℕ) : ℤ) := by positivity
    have hbz : (0 : ℤ) ≤ (b : ℤ) := by positivity
    have hb2 : (0 : ℤ) ≤ (b : ℤ) ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left hu hb2
    have e2 := mul_le_mul_of_nonneg_left hl hb2
    have e3 := mul_le_mul_of_nonneg_left hj' hbz
    have e4 := mul_nonneg hbz hj0
    constructor <;> nlinarith

lemma succ_eq (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : n % b ≠ b - 1) :
    signFlip b (n + 1) = signFlip b n + 1 := by
  have hb0 : 0 < b := by omega
  have hr := Nat.mod_lt n hb0
  have e : n + 1 = b * (n / b) + (n % b + 1) := by
    have := Nat.div_add_mod n b
    omega
  rw [e, rec2 b hb _ _ (by omega), rec b hb n]
  push_cast
  ring

lemma carry_diff (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : n % b = b - 1) :
    signFlip b (n + 1) - signFlip b n =
      -(b : ℤ) * (signFlip b (n / b + 1) - signFlip b (n / b)) - (b - 1) := by
  have hb0 : 0 < b := by omega
  have e : n + 1 = b * (n / b + 1) + 0 := by
    have := Nat.div_add_mod n b
    have : b * (n / b + 1) = b * (n / b) + b := by ring
    omega
  rw [e, rec2 b hb _ _ hb0, rec b hb n, hn, Nat.cast_sub (by omega)]
  push_cast
  ring

lemma diff_ne (b : ℕ) (hb : 2 ≤ b) (q : ℕ) : signFlip b (q + 1) - signFlip b q ≠ -1 := by
  by_cases hq : q % b = b - 1
  · rw [carry_diff b hb q hq]
    have hD : signFlip b (q / b + 1) - signFlip b (q / b) ≠ 0 := by
      intro h
      have := inj b hb (show signFlip b (q / b + 1) = signFlip b (q / b) by linarith)
      omega
    set D := signFlip b (q / b + 1) - signFlip b (q / b)
    have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
    intro h
    have h2 : (b : ℤ) * (D + 1) = 2 := by linarith
    rcases lt_trichotomy (D + 1) 0 with h3 | h3 | h3
    · nlinarith
    · rw [h3] at h2; norm_num at h2
    · have h4 : (1 : ℤ) ≤ D + 1 := by omega
      have h6 : D + 1 = 1 ∨ 2 ≤ D + 1 := by omega
      rcases h6 with h6 | h6
      · apply hD; omega
      · nlinarith
  · rw [succ_eq b hb q hq]; norm_num

lemma succ_iff (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    signFlip b (n + 1) = signFlip b n + 1 ↔ n % b ≠ b - 1 := by
  refine ⟨fun h hn => ?_, succ_eq b hb n⟩
  have h1 := carry_diff b hb n hn
  have h2 := diff_ne b hb (n / b)
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  apply h2
  have h3 : (b : ℤ) * (signFlip b (n / b + 1) - signFlip b (n / b) + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · omega
  · linarith

end MoMArx201204625

open MoMArx201204625 OMA.S_arxiv_2012_04625_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_04625_c2.main := by
  intro b hb
  have himg : ∀ k : ℕ, (Finset.range (b ^ (2 * k))).image (signFlip b) =
      Finset.Icc (-(b : ℤ) * U b k) (U b k) := by
    intro k
    have hsub : (Finset.range (b ^ (2 * k))).image (signFlip b) ⊆
        Finset.Icc (-(b : ℤ) * U b k) (U b k) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
      have := bounds b hb k n (Finset.mem_range.mp hn)
      exact Finset.mem_Icc.mpr this
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective _ (inj b hb), Finset.card_range, Int.card_Icc]
    have h := U_mul b hb k
    have : U b k + 1 - -(b : ℤ) * U b k = ((b ^ (2 * k) : ℕ) : ℤ) := by
      push_cast; linear_combination h
    rw [this, Int.toNat_natCast]
  have hedge : ∀ k i j : ℕ, valueEdge b (b ^ (2 * k)) i j ↔
      i < b ^ (2 * k) ∧ j < b ^ (2 * k) ∧ signFlip b j = signFlip b i + 1 := by
    intro k i j
    constructor
    · rintro ⟨hi, hj, hlt, hno⟩
      refine ⟨hi, hj, ?_⟩
      by_contra hne
      apply hno
      have hin : signFlip b i + 1 ∈ Finset.Icc (-(b : ℤ) * U b k) (U b k) := by
        have hb1 := bounds b hb k i hi
        have hb2 := bounds b hb k j hj
        rw [Finset.mem_Icc]
        constructor <;> omega
      rw [← himg k] at hin
      obtain ⟨m, hm, hmv⟩ := Finset.mem_image.mp hin
      exact ⟨m, Finset.mem_range.mp hm, by omega, by omega⟩
    · rintro ⟨hi, hj, he⟩
      refine ⟨hi, hj, by omega, ?_⟩
      rintro ⟨m, -, h1, h2⟩
      omega
  refine ⟨fun k => ⟨himg k, fun x _ y _ h => inj b hb h, hedge k, ?_⟩, succ_iff b hb⟩
  intro n hn
  refine ⟨?_, ?_⟩
  · rw [hedge, ← succ_iff b hb]
    constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨by omega, hn, h⟩
  · rw [hedge]
    rintro ⟨-, -, h⟩
    exact diff_ne b hb n (by linarith)
