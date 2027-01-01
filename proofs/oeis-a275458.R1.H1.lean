import OMAReductions.R_oeis_a275458_R1


open Finset Nat

def P (d a n : ℕ) := ∏ k ∈ range n, (d * k + a)

@[simp] lemma nn (d a n : ℕ) (h : 0 < a) : P d a n ≠ 0 := (prod_pos λ k _ ↦ by lia).ne'

@[simp] alias fN := factorial_ne_zero

lemma cnt {q c a n j : ℕ} (hc : Coprime c q) (hr : q*j/c < q ∧ q*j%c = a) :
    #{k ∈ range n | q ∣ c*k+a} = n/q + if q*j/c < n%q then 1 else 0 := by
  have h : q ∣ c*(q*j/c)+a := ⟨j, by rw [← hr.2, div_add_mod]⟩
  rw [← mod_eq_of_lt hr.1, ← count_modEq_card n (zero_lt_of_lt hr.1), count_eq_card_filter_range]
  exact congrArg _ (filter_congr λ k _ ↦ ⟨λ hk ↦ ModEq.cancel_left_of_coprime hc.symm
    (ModEq.add_right_cancel' a (hk.modEq_zero_nat.trans h.zero_modEq_nat)),
    λ hk ↦ (((hk.mul_left c).add_right a).dvd_iff dvd_rfl).2 h⟩)

lemma per (n : ℕ) {q : ℕ} (hc : Coprime 3 q) :
    #{k ∈ range n | q ∣ 3 * k + 2} + 2 * (n / q) ≤
      #{k ∈ range n | q ∣ 9 * k + 4} + #{k ∈ range n | q ∣ 9 * k + 5} +
        #{k ∈ range n | q ∣ 9 * k + 7} := by
  let T a b := q*a/9 < q ∧ q*a%9 = b
  have ⟨a,b,c,d,A,B,C,D,h⟩ :
      ∃ a b c d, T a 4 ∧ T b 5 ∧ T c 7 ∧ (q*d/3 < q ∧ q*d%3 = 2) ∧
      (q*a/9 ≤ q*d/3 ∨ q*b/9 ≤ q*d/3 ∨ q*c/9 ≤ q*d/3) := by
    have := hc.eq_one_of_dvd
    dsimp [T]
    have : q%9<9 := by lia
    interval_cases e : q%9
    · lia
    · exact ⟨4,5,7,2,by lia⟩
    · exact ⟨2,7,8,1,by lia⟩
    · lia
    · exact ⟨1,8,4,2,by lia⟩
    · exact ⟨8,1,5,1,by lia⟩
    · lia
    · exact ⟨7,2,1,2,by lia⟩
    · exact ⟨5,4,2,1,by lia⟩
  have u : Coprime 9 q := hc.mul_left hc
  rw [cnt hc D, cnt u A, cnt u B, cnt u C]
  split_ifs <;> lia

lemma fac {p : ℕ} (hp : p.Prime) (d a n : ℕ) (h : d ≤ 9 ∧ 0 < a ∧ a ≤ 8) :
    (P d a n).factorization p = ∑ j ∈ Ico 1 (9 * n + 8), #{k ∈ range n | p ^ j ∣ d * k + a} := by
  rw [P, factorization_prod λ k _ ↦ by lia, Finsupp.finsetSum_apply]
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl λ k hk ↦ ?_
  simp at hk
  have v:= Nat.lt_pow_self (n := 9*n+8) hp.one_lt
  rw [factorization_eq_card_pow_dvd_of_lt hp (by lia) (lt_trans (by nlinarith) v),card_filter]

lemma divP (n : ℕ) : P 3 2 n * n ! ^ 2 ∣ 3 ^ n * P 9 4 n * P 9 5 n * P 9 7 n := by
  rw [← factorization_prime_le_iff_dvd (by simp) (by simp)]
  intro p hp
  have := Fact.mk hp
  simp
  by_cases h : 3 = p
  · subst h
    have := sub_one_mul_padicValNat_factorial (p := 3) n
    rw [← factorization_def _ hp] at this
    have := factorization_eq_zero_of_not_dvd (p := 3) (n := P 3 2 n) λ h ↦ by
      obtain ⟨k, -, hk⟩ := hp.prime.exists_mem_finset_dvd h; omega
    rw [hp.factorization_self]
    lia
  · simp (disch := decide) only [fac hp]
    have := (factorization_def _ hp).trans
      (padicValNat_factorial (n := n) (b := 9 * n + 8) (by have := log_le_self p n; lia))
    have := sum_le_sum λ j (_ : j ∈ Ico 1 (9 * n + 8)) ↦
      per n (((coprime_primes prime_three hp).2 h).pow_right j)
    simp only [sum_add_distrib, ← mul_sum] at this
    lia

theorem OMA.solution : OMA.R_oeis_a275458_R1.H1 := λ b h0 hr n ↦ by
  have key : ((P 3 2 n * n ! ^ 2 : ℕ) : ℚ) * b n =
      (3 ^ n * P 9 4 n * P 9 5 n * P 9 7 n : ℕ) := by
    induction n with
    | zero => simp [P, h0]
    | succ m ih =>
      simp only [P, prod_range_succ, factorial_succ] at ih ⊢
      have := hr m
      push_cast at *
      grind [pow_succ]
  have ⟨c, hc⟩ := divP n
  rw [hc] at key
  push_cast at key
  exact ⟨c, by exact_mod_cast (mul_left_cancel₀ (by simp) key).symm⟩
