import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1

/-! Nothing meets all the conditions. If a^4 + b^j = c^j, the branch j ∣ a has
c - b = j^3 u^4 ≥ 125, so a^4 = c^j - b^j ≥ (c-b)^j ≥ 125^5 > 75^4 ≥ a^4.
In the branch ¬ j ∣ a we have c - b = u^4 and S = ∑_{k<j} c^k b^{j-1-k} = v^4 ≥ c^{j-1},
while v ≤ a ≤ 75. So 1 + u^4 ≤ c and (1+u^4)^{j-1} ≤ 75^4 forces u ≤ 2.
u = 2: 17^{j-1} ≤ 37^4 gives j = 5, then c = b + 16 ≤ 37, b odd, b ≤ 21 (11 values).
u = 1: c = b + 1, and parity gives b ≡ 0 or 15 mod 16, so b ≥ 15 and 16^{j-1} ≤ 75^4 gives j ∈ {5,7}:
j = 5 has b ≤ 74 (8 values) and j = 7 has b ≤ 16 (2 values).
For each of these 21 cases S lies strictly between k^4 and (k+1)^4. -/

namespace Aux

lemma add_pow_ge (x y n : ℕ) (hn : 1 ≤ n) : x ^ n + y ^ n ≤ (x + y) ^ n := by
  rw [add_pow]
  have hsub : ({0, n} : Finset ℕ) ⊆ Finset.range (n + 1) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun m => x ^ m * y ^ (n - m) * Nat.choose n m)
    (fun t _ _ => Nat.zero_le _)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ n)] at hle
  simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_mul, Nat.sub_zero,
    Nat.sub_self, mul_one] at hle
  exact le_trans (by omega : x ^ n + y ^ n ≤ y ^ n + x ^ n) hle

lemma le_sum_term (c b j : ℕ) (hj : 1 ≤ j) :
    c ^ (j - 1) ≤ ∑ k ∈ Finset.range j, c ^ k * b ^ (j - 1 - k) := by
  have h := Finset.single_le_sum (f := fun k => c ^ k * b ^ (j - 1 - k))
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : j - 1 < j))
  simpa using h

lemma fourth_ne (k S v : ℕ) (h1 : k ^ 4 < S) (h2 : S < (k + 1) ^ 4) (hv : v ^ 4 = S) : False := by
  by_cases h : v ≤ k
  · have h' : v ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left h 4
    omega
  · have h' : k + 1 ≤ v := by omega
    have h'' : (k + 1) ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left h' 4
    omega

end Aux

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro a b c j u v hle ha hb hbc hab hac hbcop hjprime hjodd hj5 hu hv hvodd hnjv huv hpar
    hevena hevenb hevenc hbranch hgoal
  have hgg : a ^ 4 = c ^ j - b ^ j := by omega
  rcases hbranch with ⟨hnja, huv_a, hcb, hsum⟩ | ⟨hja, hjuv_a, hcb, hsum⟩
  · -- ===== branch ¬ j ∣ a =====
    have hc_eq : c = b + u ^ 4 := by omega
    -- c^(j-1) ≤ v^4
    have hSge : c ^ (j - 1) ≤ v ^ 4 := by
      have h := Aux.le_sum_term c b j (by omega)
      rw [hsum] at h
      exact h
    -- v ≤ a ≤ 75
    have hva : v ≤ a := by
      rw [← huv_a]
      exact Nat.le_mul_of_pos_left v hu
    have hv75 : v ≤ 75 := by omega
    have hv4le : v ^ 4 ≤ 75 ^ 4 := Nat.pow_le_pow_left hv75 4
    -- 1 + u^4 ≤ c
    have hcge : 1 + u ^ 4 ≤ c := by omega
    have hmain : (1 + u ^ 4) ^ (j - 1) ≤ v ^ 4 := by
      have h := Nat.pow_le_pow_left hcge (j - 1)
      omega
    rcases lt_or_ge u 2 with hu1 | hu3
    · -- ===== u = 1 =====
      have hu1' : u = 1 := by omega
      rw [hu1'] at hc_eq hmain huv_a
      simp only [one_pow, mul_one, one_mul] at hc_eq huv_a
      -- huv_a : v = a, hc_eq : c = b + 1
      have haodd : Odd a := by rw [← huv_a]; exact hvodd
      have hbres : b % 16 = 0 ∨ b % 16 = 15 := by
        rcases hpar with ⟨hae, hob, hoc⟩ | ⟨hao, hbe, hoc⟩ | ⟨hao, hob, hce⟩
        · obtain ⟨t, ht⟩ := haodd
          obtain ⟨r, hr⟩ := hae
          omega
        · left
          have h := hevenb hbe
          omega
        · right
          exact hevenc hce
      have hb15 : 15 ≤ b := by
        rcases hbres with h | h <;> omega
      have h16 : 16 ^ (j - 1) ≤ v ^ 4 := by
        have h1 : 16 ^ (j - 1) ≤ (b + 1) ^ (j - 1) := Nat.pow_le_pow_left (by omega) _
        have h2 : (b + 1) ^ (j - 1) = c ^ (j - 1) := by rw [hc_eq]
        omega
      have hjle : j - 1 ≤ 6 := by
        by_contra h
        push_neg at h
        have h1 : 16 ^ 7 ≤ 16 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e1 : (16 : ℕ) ^ 7 = 268435456 := by norm_num
        have e2 : (75 : ℕ) ^ 4 = 31640625 := by norm_num
        omega
      have hj567 : j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hj567 with hj5' | hj6' | hj7'
      · subst hj5'
        have hS4 : c ^ 4 ≤ v ^ 4 := by simpa using hSge
        -- j = 5
        have hb74 : b ≤ 74 := by
          by_contra h
          push_neg at h
          have h76 : 76 ≤ c := by omega
          have h1 : 76 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h76 4
          have e1 : (76 : ℕ) ^ 4 = 33362176 := by norm_num
          have e2 : (75 : ℕ) ^ 4 = 31640625 := by norm_num
          omega
        rcases hbres with h0 | h15
        · obtain ⟨m, rfl⟩ : ∃ m, b = 16 * m := ⟨b / 16, by omega⟩
          have hm1 : 1 ≤ m := by omega
          have hm4 : m ≤ 4 := by omega
          interval_cases m
          · have hcl : c = 17 := by omega
            have hv4 : v ^ 4 = 371281 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 24 371281 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 33 := by omega
            have hv4 : v ^ 4 = 5580961 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 48 5580961 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 49 := by omega
            have hv4 : v ^ 4 = 27671281 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 72 27671281 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 65 := by omega
            have hv4 : v ^ 4 = 86548801 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 96 86548801 v (by norm_num) (by norm_num) hv4
        · obtain ⟨m, rfl⟩ : ∃ m, b = 16 * m + 15 := ⟨b / 16, by omega⟩
          have hm3 : m ≤ 3 := by omega
          interval_cases m
          · have hcl : c = 16 := by omega
            have hv4 : v ^ 4 = 289201 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 23 289201 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 32 := by omega
            have hv4 : v ^ 4 = 4925281 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 47 4925281 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 48 := by omega
            have hv4 : v ^ 4 = 25458961 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 71 25458961 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 64 := by omega
            have hv4 : v ^ 4 = 81305281 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 94 81305281 v (by norm_num) (by norm_num) hv4
      · subst hj6'
        norm_num at hjprime
      · subst hj7'
        have hS6 : c ^ 6 ≤ v ^ 4 := by simpa using hSge
        -- j = 7
        have hb16 : b ≤ 16 := by
          by_contra h
          push_neg at h
          have h18 : 18 ≤ c := by omega
          have h1 : 18 ^ 6 ≤ c ^ 6 := Nat.pow_le_pow_left h18 6
          have e1 : (18 : ℕ) ^ 6 = 34012224 := by norm_num
          have e2 : (75 : ℕ) ^ 4 = 31640625 := by norm_num
          omega
        rcases hbres with h0 | h15
        · obtain ⟨m, rfl⟩ : ∃ m, b = 16 * m := ⟨b / 16, by omega⟩
          have hm1 : m = 1 := by omega
          subst hm1
          have hcl : c = 17 := by omega
          have hv4 : v ^ 4 = 141903217 := by
            rw [← hsum, hcl]
            norm_num [Finset.sum_range_succ]
          exact Aux.fourth_ne 109 141903217 v (by norm_num) (by norm_num) hv4
        · obtain ⟨m, rfl⟩ : ∃ m, b = 16 * m + 15 := ⟨b / 16, by omega⟩
          have hm0 : m = 0 := by omega
          subst hm0
          have hcl : c = 16 := by omega
          have hv4 : v ^ 4 = 97576081 := by
            rw [← hsum, hcl]
            norm_num [Finset.sum_range_succ]
          exact Aux.fourth_ne 99 97576081 v (by norm_num) (by norm_num) hv4
    · -- ===== u ≥ 2 =====
      have hucase : u = 2 ∨ 3 ≤ u := by omega
      rcases hucase with hu2' | hu4
      · -- ===== u = 2 =====
        rw [hu2'] at hc_eq huv_a
        norm_num at hc_eq huv_a
        -- c = b + 16, 2 * v = a
        have haE : Even a := ⟨v, by omega⟩
        have hbodd : Odd b := by
          rcases hpar with ⟨_, hob, _⟩ | ⟨hao, hbe, hoc⟩ | ⟨hao, hob, hce⟩
          · exact hob
          · obtain ⟨t, ht⟩ := hao
            obtain ⟨r, hr⟩ := haE
            omega
          · obtain ⟨t, ht⟩ := hao
            obtain ⟨r, hr⟩ := haE
            omega
        have hv37 : v ≤ 37 := by omega
        have hv4le37 : v ^ 4 ≤ 37 ^ 4 := Nat.pow_le_pow_left hv37 4
        have h17 : 17 ^ (j - 1) ≤ v ^ 4 := by
          have hc17 : 17 ≤ c := by omega
          have h1 : 17 ^ (j - 1) ≤ c ^ (j - 1) := Nat.pow_le_pow_left hc17 _
          omega
        have hjle : j - 1 ≤ 5 := by
          by_contra h
          push_neg at h
          have h1 : 17 ^ 6 ≤ 17 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have e1 : (17 : ℕ) ^ 6 = 24137569 := by norm_num
          have e2 : (37 : ℕ) ^ 4 = 1874161 := by norm_num
          omega
        have hj56 : j = 5 ∨ j = 6 := by omega
        rcases hj56 with hj5' | hj6'
        · subst hj5'
          have hS4 : c ^ 4 ≤ v ^ 4 := by simpa using hSge
          -- j = 5
          have hb21 : b ≤ 21 := by
            by_contra h
            push_neg at h
            have h38 : 38 ≤ c := by omega
            have h1 : 38 ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h38 4
            have e1 : (38 : ℕ) ^ 4 = 2085136 := by norm_num
            have e2 : (37 : ℕ) ^ 4 = 1874161 := by norm_num
            omega
          obtain ⟨t, rfl⟩ : ∃ t, b = 2 * t + 1 := hbodd
          have ht10 : t ≤ 10 := by omega
          interval_cases t
          · have hcl : c = 17 := by omega
            have hv4 : v ^ 4 = 88741 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 17 88741 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 19 := by omega
            have hv4 : v ^ 4 = 154741 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 19 154741 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 21 := by omega
            have hv4 : v ^ 4 = 255061 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 22 255061 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 23 := by omega
            have hv4 : v ^ 4 = 401221 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 25 401221 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 25 := by omega
            have hv4 : v ^ 4 = 606661 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 27 606661 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 27 := by omega
            have hv4 : v ^ 4 = 886741 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 30 886741 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 29 := by omega
            have hv4 : v ^ 4 = 1258741 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 33 1258741 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 31 := by omega
            have hv4 : v ^ 4 = 1741861 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 36 1741861 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 33 := by omega
            have hv4 : v ^ 4 = 2357221 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 39 2357221 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 35 := by omega
            have hv4 : v ^ 4 = 3127861 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 42 3127861 v (by norm_num) (by norm_num) hv4
          · have hcl : c = 37 := by omega
            have hv4 : v ^ 4 = 4078741 := by
              rw [← hsum, hcl]
              norm_num [Finset.sum_range_succ]
            exact Aux.fourth_ne 44 4078741 v (by norm_num) (by norm_num) hv4
        · subst hj6'
          norm_num at hjprime
      · -- ===== u ≥ 3 =====
        have hv25 : v ≤ 25 := by
          have h1 : 3 * v ≤ u * v := Nat.mul_le_mul_right v hu4
          omega
        have hle25 : v ^ 4 ≤ 25 ^ 4 := Nat.pow_le_pow_left hv25 4
        have hu81 : 81 ≤ u ^ 4 := by
          have h := Nat.pow_le_pow_left hu4 4
          simpa using h
        have h82 : 82 ≤ c := by omega
        have h1 : 82 ^ 4 ≤ c ^ (j - 1) := by
          have ha := Nat.pow_le_pow_left h82 (j - 1)
          have hb' : 4 ≤ j - 1 := by omega
          have hc := Nat.pow_le_pow_right (by norm_num : 0 < 82) hb'
          omega
        have e1 : (82 : ℕ) ^ 4 = 45212176 := by norm_num
        have e2 : (25 : ℕ) ^ 4 = 390625 := by norm_num
        omega
  · -- ===== branch j ∣ a =====
    have hcB : c = b + j ^ 3 * u ^ 4 := by omega
    have hd125 : 125 ≤ j ^ 3 * u ^ 4 := by
      have h1 : 125 ≤ j ^ 3 := by
        have h := Nat.pow_le_pow_left hj5 3
        simpa using h
      have h2 : 1 ≤ u ^ 4 := by
        have h := pow_pos hu 4
        omega
      calc 125 = 125 * 1 := (mul_one 125).symm
        _ ≤ j ^ 3 * u ^ 4 := Nat.mul_le_mul h1 h2
    have hge : (j ^ 3 * u ^ 4) ^ j ≤ a ^ 4 := by
      have h1 : b ^ j + (j ^ 3 * u ^ 4) ^ j ≤ c ^ j := by
        have h := Aux.add_pow_ge b (j ^ 3 * u ^ 4) j (by omega)
        rw [← hcB] at h
        exact h
      omega
    have hbig : (125 : ℕ) ^ 5 ≤ (j ^ 3 * u ^ 4) ^ j := by
      have h1 : (125 : ℕ) ^ 5 ≤ (j ^ 3 * u ^ 4) ^ 5 := Nat.pow_le_pow_left hd125 5
      have h2 : (j ^ 3 * u ^ 4) ^ 5 ≤ (j ^ 3 * u ^ 4) ^ j :=
        Nat.pow_le_pow_right (by omega) hj5
      omega
    have hsmall : a ^ 4 ≤ 75 ^ 4 := Nat.pow_le_pow_left hle 4
    have e1 : (125 : ℕ) ^ 5 = 30517578125 := by norm_num
    have e2 : (75 : ℕ) ^ 4 = 31640625 := by norm_num
    omega
