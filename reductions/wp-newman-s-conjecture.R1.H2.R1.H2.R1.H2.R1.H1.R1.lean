import OMAReductions.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-!
Euler's recurrence identifies each finite table with the partition counts on its prefix.
The three intervals have 39, 33 and 27 eligible moduli, respectively. Their prefix lengths
keep the number of table entries checked across all moduli in each interval nearly equal.
-/

namespace OMA.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n * Fintype.card (Nat.Partition n) =
    ∑ j ∈ Finset.Icc 1 n, (∑ d ∈ j.divisors, d) * Fintype.card (Nat.Partition (n - j))

def H2 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧
    (∀ n : ℕ, n < 4727 → n * a n =
      ∑ j ∈ Finset.Icc 1 n, (∑ d ∈ j.divisors, d) * a (n - j)) ∧
    ∀ M : ℕ, 301 < M → M ≤ 423 → Odd M → ¬ IsPrimePow M →
      ∀ r : ℕ, r < M → ∃ n : ℕ, n < 4727 ∧ a n % M = r

def H3 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧
    (∀ n : ℕ, n < 5542 → n * a n =
      ∑ j ∈ Finset.Icc 1 n, (∑ d ∈ j.divisors, d) * a (n - j)) ∧
    ∀ M : ℕ, 423 < M → M ≤ 519 → Odd M → ¬ IsPrimePow M →
      ∀ r : ℕ, r < M → ∃ n : ℕ, n < 5542 ∧ a n % M = r

def H4 : Prop :=
  ∃ a : ℕ → ℕ, a 0 = 1 ∧
    (∀ n : ℕ, n < 6812 → n * a n =
      ∑ j ∈ Finset.Icc 1 n, (∑ d ∈ j.divisors, d) * a (n - j)) ∧
    ∀ M : ℕ, 519 < M → M ≤ 602 → Odd M → ¬ IsPrimePow M →
      ∀ r : ℕ, r < M → ∃ n : ℕ, n < 6812 ∧ a n % M = r

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have hzero : Fintype.card (Nat.Partition 0) = 1 := Fintype.card_unique
  have agree (L : ℕ) (a : ℕ → ℕ) (ha : a 0 = 1)
      (hrec : ∀ n : ℕ, n < L → n * a n =
        ∑ j ∈ Finset.Icc 1 n, (∑ d ∈ j.divisors, d) * a (n - j)) :
      ∀ n : ℕ, n < L → a n = Fintype.card (Nat.Partition n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : n = 0
      · subst n
        exact ha.trans hzero.symm
      have hpos := Nat.pos_of_ne_zero h
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [hrec n hn, h1 n]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hlt : n - j < n := Nat.sub_lt hpos (Finset.mem_Icc.mp hj).1
      rw [ih (n - j) hlt (Nat.lt_trans hlt hn)]
  intro M hlo hhi hodd hpow r hr
  by_cases hlow : M ≤ 423
  · obtain ⟨a, ha, hrec, cover⟩ := h2
    obtain ⟨n, hn, hmod⟩ := cover M hlo hlow hodd hpow r hr
    refine ⟨n, ?_⟩
    rwa [← agree 4727 a ha hrec n hn]
  by_cases hmid : M ≤ 519
  · obtain ⟨a, ha, hrec, cover⟩ := h3
    obtain ⟨n, hn, hmod⟩ := cover M (lt_of_not_ge hlow) hmid hodd hpow r hr
    refine ⟨n, ?_⟩
    rwa [← agree 5542 a ha hrec n hn]
  · obtain ⟨a, ha, hrec, cover⟩ := h4
    obtain ⟨n, hn, hmod⟩ := cover M (lt_of_not_ge hmid) hhi hodd hpow r hr
    refine ⟨n, ?_⟩
    rwa [← agree 6812 a ha hrec n hn]

end OMA.R_wp_newman_s_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
