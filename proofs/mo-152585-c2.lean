import OMAStatements.S_mo_152585_c2

open OMA.S_mo_152585_c2

private theorem products (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * (∏ p ∈ s, (p - 1)) ∧
    2 ^ s.card ≤ 2 * (∏ p ∈ s, (p - 1)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    have ha := hs a (Finset.mem_insert_self _ _)
    have lo : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hn : a ∉ s := fun h => (lt a h).false
    have hc := Finset.card_le_card (show s ⊆ Finset.Ico 2 a from
      fun p hp => Finset.mem_Ico.mpr ⟨lo p hp, lt p hp⟩)
    rw [Nat.card_Ico] at hc
    obtain ⟨h₁, h₂⟩ := ih lo
    rw [Finset.card_insert_of_notMem hn, Finset.prod_insert hn, Finset.prod_insert hn]
    constructor
    · have h : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
        nlinarith [Nat.sub_add_cancel (show 1 ≤ a by omega), show s.card + 2 ≤ a by omega]
      exact (Nat.mul_le_mul_left a h₁).trans (by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ h)
    · by_cases e : a = 2
      · have se : s = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [se, e]
      rw [pow_succ, mul_comm (2 ^ s.card), mul_left_comm 2 (a - 1)]
      exact Nat.mul_le_mul (by omega) h₂

private theorem bound (n : ℕ) (hn : 0 < n) :
    n ≤ n.totient * (Nat.log 2 (2 * n.totient) + 1) := by
  obtain ⟨h, k⟩ := products n.primeFactors fun _ hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  let q := n / ∏ p ∈ n.primeFactors, p
  have eq : q * (∏ p ∈ n.primeFactors, p) = n :=
    Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)
  have hq : 1 ≤ q := by
    by_contra! hq
    rw [show q = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hq), zero_mul] at eq
    omega
  have hk : n.primeFactors.card ≤ Nat.log 2 (2 * n.totient) := by
    apply Nat.le_log_of_pow_le (by decide)
    apply k.trans
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hq)
  have hh := Nat.mul_le_mul_left q h
  rw [eq, mul_left_comm q, ← Nat.totient_eq_div_primeFactors_mul] at hh
  rw [mul_comm n.totient]
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk 1))

theorem OMA.solution : type_of% @OMA.S_mo_152585_c2.main := by
  intro d
  have spec : ∀ n : ℕ, n ∈ indices d ↔
      0 < n ∧ (Polynomial.cyclotomic n ℤ).natDegree = d := by
    intro n
    have he : degreeFromFactors n = n.totient := (Nat.totient_eq_div_primeFactors_mul n).symm
    simp only [indices, candidates, List.mem_filter, List.mem_range', one_mul,
      beq_iff_eq, he, Polynomial.natDegree_cyclotomic]
    constructor
    · rintro ⟨⟨i, _, rfl⟩, h⟩
      exact ⟨by omega, h⟩
    · rintro ⟨hn, rfl⟩
      have hb := bound n hn
      exact ⟨⟨n - 1, by omega, by omega⟩, rfl⟩
  refine ⟨by simp [candidates], List.Nodup.filter _ (List.nodup_range' 1), spec, ?_⟩
  intro P
  rw [polynomials, List.mem_map]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨((spec n).mp hn).2, n, ((spec n).mp hn).1, rfl⟩
  · rintro ⟨hd, n, hn, rfl⟩
    exact ⟨n, (spec n).mpr ⟨hn, hd⟩, rfl⟩
