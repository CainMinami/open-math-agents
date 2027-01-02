import OMAStatements.S_oeis_a176997_c2

-- Problem: oeis-a176997-c2
-- Upstream: open-math-agents statements/oeis-a176997-c2.lean (declaration OMA.S_oeis_a176997_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
1. `original = A176997`: elements of `A176997` are odd and satisfy `(2^j)^(n-1) ≡ 1 ≡ 2^(n-1) [MOD n]`;
   conversely, for odd `n ≥ 2` in `original`, `j = 2` and coprimality of `2^(n-1)` with `n` give
   `2^(n-1) ≡ 1 [MOD n]`.
2. `A001567 = {n | Nat.FermatPsp n 2}`: checked directly for `n ≤ 4`, ruled out for primes `n > 4`
   by Wilson's theorem plus Fermat's little theorem, and reduced to `n ∣ 2^(n-1) - 1` for
   composite `n > 4` via `n ∣ (n - 1)!`.
3. Fermat's little theorem on odd primes then yields both decompositions of `A176997`.
-/

namespace OMA.P1

open OMA.S_oeis_a176997_c2

private lemma odd_of_mem_A176997 {n : ℕ} (hn : n ∈ A176997) : Odd n := by
  rcases hn with ⟨hpos, hmod⟩
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  rcases hnot with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by omega
  have hdvd : 2 ∣ n := ⟨k, by omega⟩
  have hmod2 : 2 ^ (n - 1) ≡ 1 [MOD 2] := hmod.of_dvd hdvd
  have hnsub : 1 ≤ n - 1 := by omega
  have hpow0 : 2 ^ (n - 1) % 2 = 0 := by
    cases h : n - 1 with
    | zero => omega
    | succ m => simp [pow_succ]
  rw [Nat.ModEq, hpow0] at hmod2
  norm_num at hmod2

private lemma original_eq_A176997 : original = A176997 := by
  ext n
  constructor
  · rintro ⟨hodd, hj⟩
    have hpos : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
    refine ⟨hpos, ?_⟩
    by_cases hn1 : n = 1
    · subst hn1; rfl
    · have hn3 : 2 ≤ n := by omega
      have hlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
      have h2 := hj 2 (by omega) (by omega)
      have hsq : (2 ^ 2) ^ (n - 1) = 2 ^ (n - 1) * 2 ^ (n - 1) := by
        rw [← pow_mul, mul_comm 2 (n - 1), pow_mul, sq]
      rw [hsq] at h2
      have hcop : Nat.Coprime (2 ^ (n - 1)) n := by
        apply Nat.Coprime.pow_left
        rcases hodd with ⟨k, rfl⟩
        exact Nat.coprime_two_left.mpr (⟨k, rfl⟩)
      have h2' : 2 ^ (n - 1) * 2 ^ (n - 1) ≡ 2 ^ (n - 1) * 1 [MOD n] := by
        simpa using h2
      exact h2'.cancel_left_of_coprime hcop.symm
  · intro hn
    have hodd := odd_of_mem_A176997 hn
    refine ⟨hodd, fun j _ _ => ?_⟩
    have hpow : (2 ^ j) ^ (n - 1) = (2 ^ (n - 1)) ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow]
    exact (hn.2.pow j).trans (by simpa using hn.2.symm)

private lemma dvd_factorial_pred_of_composite {n : ℕ} (hn4 : 4 < n) (hcomp : ¬ n.Prime) :
    n ∣ (n - 1).factorial := by
  let p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p * p ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp
  let q := n / p
  have hmul : p * q = n := Nat.mul_div_cancel' hp_dvd
  have hp_pos : 2 ≤ p := hp_prime.two_le
  have hq_ge_p : p ≤ q := by nlinarith
  have hq_lt : q ≤ n - 1 := by
    have : q < p * q := (lt_mul_iff_one_lt_left (by omega)).mpr (by omega)
    omega
  by_cases hpq : p = q
  · -- n = p * p with p ≥ 3 (since n > 4)
    have hnp2 : n = p * p := by rw [← hmul, ← hpq]
    have hp3 : 3 ≤ p := by nlinarith
    have h2p_le : 2 * p ≤ n - 1 := by
      have : 2 * p + 1 ≤ p * p := by nlinarith
      omega
    have hp_lt_2p : p < 2 * p := by omega
    have hsub : ({p, 2 * p} : Finset ℕ) ⊆ Finset.Icc 1 (n - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      rcases hx with rfl | rfl <;> omega
    have hprod_fact : ∀ m : ℕ, (∏ x ∈ Finset.Icc 1 m, x) = m.factorial := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]
    have hdvd_prod : (∏ x ∈ ({p, 2 * p} : Finset ℕ), x) ∣ (n - 1).factorial := by
      rw [← hprod_fact (n - 1)]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_pair (ne_of_lt hp_lt_2p)] at hdvd_prod
    have hn_dvd : n ∣ p * (2 * p) := ⟨2, by rw [hnp2]; ring⟩
    exact hn_dvd.trans hdvd_prod
  · -- p < q ≤ n - 1
    have hp_lt_q : p < q := lt_of_le_of_ne hq_ge_p hpq
    have hp_le_n1 : p ≤ n - 1 := le_trans (le_of_lt hp_lt_q) hq_lt
    have hsub : ({p, q} : Finset ℕ) ⊆ Finset.Icc 1 (n - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      rcases hx with rfl | rfl
      · exact ⟨by omega, hp_le_n1⟩
      · exact ⟨by omega, hq_lt⟩
    have hprod_fact : ∀ m : ℕ, (∏ x ∈ Finset.Icc 1 m, x) = m.factorial := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.factorial_succ, mul_comm]
    have hdvd_prod : (∏ x ∈ ({p, q} : Finset ℕ), x) ∣ (n - 1).factorial := by
      rw [← hprod_fact (n - 1)]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_pair (ne_of_lt hp_lt_q), hmul] at hdvd_prod
    exact hdvd_prod

private lemma odd_prime_mem_A176997 {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    p ∈ A176997 := by
  refine ⟨hp.pos, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hne2 : p ≠ 2 := by rintro rfl; simp [Nat.odd_iff] at hodd
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h0
    exact hne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h0)
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact hflt

private lemma A001567_eq_fermatPsp : A001567 = {n : ℕ | Nat.FermatPsp n 2} := by
  ext n
  simp only [A001567, Set.mem_ofPred_eq, Nat.FermatPsp, Nat.ProbablePrime]
  by_cases hn4 : n ≤ 4
  · interval_cases n <;> decide
  · push Not at hn4
    by_cases hpr : n.Prime
    · constructor
      · rintro ⟨_, hmod⟩
        exfalso
        have : Fact n.Prime := ⟨hpr⟩
        have hodd : Odd n := hpr.odd_of_ne_two (by omega)
        have hflt := (odd_prime_mem_A176997 hpr hodd).2
        have hz : (((n - 1).factorial + 2 ^ (n - 1) : ℕ) : ZMod n) = (1 : ZMod n) := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        have h2z : ((2 ^ (n - 1) : ℕ) : ZMod n) = (1 : ZMod n) := by
          exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hflt
        push_cast at hz
        rw [ZMod.wilsons_lemma n, show ((2 : ZMod n) ^ (n - 1)) = ((2 ^ (n - 1) : ℕ) : ZMod n) by push_cast; rfl,
          h2z, neg_add_cancel] at hz
        have : Fact (1 < n) := ⟨by omega⟩
        exact zero_ne_one hz
      · rintro ⟨_, hnotp, _⟩
        exact (hnotp hpr).elim
    · have hdvd_fact : n ∣ (n - 1).factorial := dvd_factorial_pred_of_composite hn4 hpr
      have hfact_mod : (n - 1).factorial ≡ 0 [MOD n] := Nat.modEq_zero_iff_dvd.mpr hdvd_fact
      constructor
      · rintro ⟨_, hmod⟩
        have hpow_mod : 2 ^ (n - 1) ≡ 1 [MOD n] := by
          have := (hfact_mod.add_right (2 ^ (n - 1))).symm.trans hmod
          simpa using this
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        exact ⟨(Nat.modEq_iff_dvd' h1).mp hpow_mod.symm, hpr, by omega⟩
      · rintro ⟨hdvd, _, _⟩
        refine ⟨by omega, ?_⟩
        have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        have hpow_mod : 2 ^ (n - 1) ≡ 1 [MOD n] := ((Nat.modEq_iff_dvd' h1).mpr hdvd).symm
        simpa using hfact_mod.add hpow_mod

theorem sol_aux :
    original = A176997 ∧
    A176997 = {1} ∪ A065091 ∪ A001567 ∧
    A176997 = A006005 ∪ A001567 ∧
    A001567 = {n : ℕ | Nat.FermatPsp n 2} := by
  have h4 := A001567_eq_fermatPsp
  have h2 : A176997 = {1} ∪ A065091 ∪ A001567 := by
    rw [h4]
    ext n
    simp only [A176997, A065091, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Nat.FermatPsp, Nat.ProbablePrime]
    constructor
    · intro hn
      have hodd := odd_of_mem_A176997 hn
      rcases hn with ⟨hpos, hmod⟩
      by_cases hn1 : n = 1
      · exact Or.inl (Or.inl hn1)
      · by_cases hpr : n.Prime
        · exact Or.inl (Or.inr ⟨hpr, hodd⟩)
        · right
          have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
          exact ⟨(Nat.modEq_iff_dvd' h1).mp hmod.symm, hpr, by omega⟩
    · rintro ((rfl | ⟨hpr, hodd⟩) | ⟨hdvd, _, hn1⟩)
      · exact ⟨by omega, rfl⟩
      · exact odd_prime_mem_A176997 hpr hodd
      · have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        exact ⟨by omega, ((Nat.modEq_iff_dvd' h1).mpr hdvd).symm⟩
  have h1_6005 : ({1} : Set ℕ) ∪ A065091 = A006005 := by
    ext n
    simp only [A065091, A006005, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨hpr, hodd⟩)
      · exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
      · exact ⟨hodd, Or.inr hpr⟩
    · rintro ⟨hodd, rfl | hpr⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hpr, hodd⟩
  have h3 : A176997 = A006005 ∪ A001567 := by
    rw [h2, h1_6005]
  exact ⟨original_eq_A176997, h2, h3, h4⟩

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a176997_c2.main := OMA.P1.sol_aux
