import OMAStatements.S_oeis_a285891_c2

open OMA.S_oeis_a285891_c2 Finset

namespace A285891Proof

private lemma interval_sum (m k : ℕ) :
    2 * (Ioc m (m + k)).val.sum = k * (k + 1 + 2 * m) := by
  rw [sum_val]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, sum_Ioc_succ_top (Nat.le_add_right m k), mul_add, ih]
    simp only [id_eq]
    ring

private lemma twice_tri (k : ℕ) : 2 * triangular k = k * (k + 1) := by
  have h := interval_sum 0 k
  simp only [mul_zero, add_zero] at h
  unfold triangular
  rw [← h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma parts_total (m k : ℕ) :
    (Ioc m (m + k)).val.sum = triangular k + k * m := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [interval_sum, mul_add 2 (triangular k), twice_tri]
  ring

private lemma occurs {n k : ℕ} :
    triangular k ≤ n ∧ k ∣ n - triangular k ↔ ∃ m, n = triangular k + k * m := by
  constructor
  · rintro ⟨h, m, hm⟩
    exact ⟨m, by omega⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Nat.le_add_right _ _, m, Nat.add_sub_cancel_left _ _⟩

private lemma mem_consecutive {n k : ℕ} {p : Nat.Partition n} :
    p ∈ consecutive n k ↔ ∃ m : ℕ, p.parts = (Ioc m (m + k)).val := by
  simp [consecutive]

private lemma count {n k : ℕ} (hk : 0 < k) :
    (consecutive n k).card = A237048 n k := by
  unfold A237048
  split
  · next h =>
      obtain ⟨m, hm⟩ := occurs.mp h
      let p : Nat.Partition n :=
        ⟨(Ioc m (m + k)).val, fun hi => lt_of_le_of_lt (Nat.zero_le m) (mem_Ioc.mp hi).1,
          (parts_total m k).trans hm.symm⟩
      apply card_eq_one.mpr
      refine ⟨p, eq_singleton_iff_unique_mem.mpr ⟨mem_consecutive.mpr ⟨m, rfl⟩, ?_⟩⟩
      intro q hq
      obtain ⟨a, ha⟩ := mem_consecutive.mp hq
      have hs := q.parts_sum
      rw [ha, parts_total, hm] at hs
      have ham := Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel hs)
      exact Nat.Partition.ext (by rw [ha, ham])
  · next h =>
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨m, hm⟩ := mem_consecutive.mp hp
      apply h
      exact occurs.mpr ⟨m, by rw [← parts_total, ← hm, p.parts_sum]⟩

/- 连续分拆给出 2n 的一对因子。较小者为项数，较大者为首尾之和。 -/
private lemma factorization {n k : ℕ} (hn : 0 < n) :
    k ∈ positiveColumns n ↔
      0 < k ∧ ∃ q : ℕ, k < q ∧ k % 2 ≠ q % 2 ∧ 2 * n = k * q := by
  rw [positiveColumns, Finset.mem_filter, columns, Finset.mem_filter, Finset.mem_Icc, T, A237048]
  constructor
  · rintro ⟨⟨⟨hk, _⟩, ht⟩, h⟩
    split at h
    · next hit =>
        obtain ⟨m, hm⟩ := occurs.mp hit
        refine ⟨hk, k + 1 + 2 * m, by omega, by omega, ?_⟩
        rw [hm, mul_add 2 (triangular k), twice_tri]
        ring
    · simp at h
  · rintro ⟨hk, q, hq, hpar, he⟩
    let m := (q - k - 1) / 2
    have hq' : q = k + 1 + 2 * m := by dsimp [m]; omega
    have hm : n = triangular k + k * m := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      rw [he, hq', mul_add 2 (triangular k), twice_tri]
      ring
    have hit := occurs.mpr ⟨m, hm⟩
    have hkt : k ≤ triangular k := by
      have hl := Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
      rw [← twice_tri, mul_two] at hl
      omega
    refine ⟨⟨⟨hk, hkt.trans hit.1⟩, hit.1⟩, ?_⟩
    rwa [if_pos hit, mul_one]

private lemma divisor_data {n d : ℕ} (hn : 0 < n) (hd : d ∈ oddDivisors n) :
    d % 2 = 1 ∧ 0 < n / d ∧ 2 * n = d * (2 * (n / d)) := by
  obtain ⟨hdv, ho⟩ := mem_filter.mp hd
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hdv).1
  refine ⟨ho, ?_, ?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
    omega
  · rw [mul_left_comm d, he]

private lemma to_column {n d : ℕ} (hn : 0 < n) (hd : d ∈ oddDivisors n) :
    min d (2 * (n / d)) ∈ positiveColumns n := by
  obtain ⟨ho, hp, he⟩ := divisor_data hn hd
  rw [factorization hn]
  by_cases h : d ≤ 2 * (n / d)
  · rw [min_eq_left h]
    exact ⟨by omega, 2 * (n / d), by omega, by omega, he⟩
  · rw [min_eq_right (by omega : 2 * (n / d) ≤ d)]
    exact ⟨by omega, d, by omega, by omega, he.trans (mul_comm _ _)⟩

private lemma from_factors {n d e : ℕ} (hn : 0 < n)
    (hd : d % 2 = 1) (he : e % 2 = 0) (h : 2 * n = d * e) :
    d ∈ oddDivisors n ∧ 2 * (n / d) = e := by
  have he' : e = 2 * (e / 2) := by omega
  have hn' : n = d * (e / 2) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [h, mul_left_comm 2 d, ← he']
  refine ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨e / 2, hn'⟩, hn.ne'⟩, hd⟩, ?_⟩
  rw [hn', Nat.mul_div_cancel_left _ (by omega : 0 < d), ← he']

private lemma row_bijection {n : ℕ} (hn : 0 < n) :
    Set.BijOn (fun d => min d (2 * (n / d))) (↑(oddDivisors n)) (↑(positiveColumns n)) := by
  refine ⟨fun _ hd => to_column hn hd, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨hoa, hpa, hea⟩ := divisor_data hn ha
    obtain ⟨hob, _, heb⟩ := divisor_data hn hb
    by_cases h : a = b
    · exact h
    have eq : 2 * (n / a) = 2 * (n / b) := by
      change min a (2 * (n / a)) = min b (2 * (n / b)) at hab
      rw [min_def, min_def] at hab
      split_ifs at hab <;> omega
    rw [← eq] at heb
    exact Nat.eq_of_mul_eq_mul_right (by omega) (hea.symm.trans heb)
  · intro k hk
    obtain ⟨_, q, hq, hpar, he⟩ := (factorization hn).mp hk
    by_cases ho : k % 2 = 1
    · obtain ⟨hd, hdq⟩ := from_factors hn ho (by omega : q % 2 = 0) he
      exact ⟨k, hd, by dsimp; rw [hdq, min_eq_left hq.le]⟩
    · obtain ⟨hd, hdk⟩ := from_factors hn (by omega : q % 2 = 1)
        (by omega : k % 2 = 0) (he.trans (mul_comm _ _))
      exact ⟨q, hd, by dsimp; rw [hdk, min_eq_right hq.le]⟩

end A285891Proof

open A285891Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285891_c2.main := by
  intro n hn
  have hb := row_bijection hn
  have hc : (positiveColumns n).card = (oddDivisors n).card := by
    simpa only [Set.ncard_coe_finset] using hb.ncard_eq.symm
  refine ⟨?_, hb, hc, ?_⟩
  · intro k hk
    have hcount := A285891Proof.count (n := n) (mem_Icc.mp (mem_filter.mp hk).1).1
    refine ⟨hcount, ?_⟩
    simp only [Nat.Partition.parts_sum, sum_const, smul_eq_mul, hcount, T, mul_comm]
  · calc
      ∑ k ∈ columns n, T n k = ∑ _k ∈ positiveColumns n, n := by
        rw [positiveColumns, sum_filter]
        apply sum_congr rfl
        intro k _
        unfold T A237048
        split <;> simp [hn]
      _ = n * (oddDivisors n).card := by rw [sum_const, smul_eq_mul, hc, mul_comm]
