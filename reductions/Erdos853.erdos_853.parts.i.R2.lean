import FormalConjectures.ErdosProblems.«853»

/-!
# Composite-Interior Sieve and Dickson Pair Reduction for Erdős Problem 853 (Part i)

Erdős Problem 853 (Part i) asks whether `Erdos853.r x`, the least positive even integer not
occurring as a prime gap `primeGap n = p_{n+1} - p_n` for `n ≤ x`, tends to infinity as
`x → ∞`.

We prove unconditionally:
1. `interior_composite_of_gcd_gt_one`: if `M ≥ 1`, `t ≥ 1`, and `1 < Nat.gcd (a + j) M` for
   every `0 < j < 2 * k`, then every integer strictly between `M * t + a` and `M * t + a + 2 * k`
   is composite (it shares a proper divisor `g = Nat.gcd (a + j) M` with `1 < g < m`).
2. `exists_primeGap_eq_of_consecutive_primes`: any two primes `p < p + d` with no intermediate
   primes are consecutive primes `Nat.nth Nat.Prime n` and `Nat.nth Nat.Prime (n + 1)`, hence
   `primeGap n = d`.
3. `missing_even_gap_nonempty` and `two_mul_le_r_of_all_even_gaps_hit`: the set defining
   `Erdos853.r x` is always nonempty (witnessed by `2 * (max_{n ≤ x} primeGap n + 1)`), and
   hitting all even gaps `2, 4, …, 2 * K` by index `x` forces `2 * (K + 1) ≤ Erdos853.r x`.
4. `tendsto_r_of_all_even_gaps`: realizing every positive even gap implies `r x → ∞`.

This eliminates the consecutive-prime quantifier and the `sInf`/`Tendsto` machinery completely,
reducing `Erdos853.erdos_853.parts.i` to two independent number-theoretic steps:
* `H1` (Chinese Remainder Theorem composite-interior sieve): every even gap `2 * k` admits a
  modulus `M ≥ 1` and residue `a` coprime to `M` with `a + 2 * k` coprime to `M` such that
  every interior shift `a + j` (`0 < j < 2 * k`) shares a nontrivial factor with `M`.
* `H2` (Dickson 2-tuple prime pairs in coprime arithmetic progressions): for every `k ≥ 1`,
  `M ≥ 1`, and `a` with `Nat.Coprime a M` and `Nat.Coprime (a + 2 * k) M`, there exists
  `t ≥ 1` making both `M * t + a` and `M * t + a + 2 * k` prime.
-/

namespace OMA.R_Erdos853_erdos_853_parts_i_R2

open Filter Finset

/-- Composite-interior sieve: for every `k ≥ 1`, there exist `M ≥ 1` and `a` such that `a` and
`a + 2 * k` are coprime to `M`, while every interior offset `a + j` (`0 < j < 2 * k`) has a
nontrivial common divisor with `M`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ M a : ℕ, 1 ≤ M ∧ Nat.Coprime a M ∧ Nat.Coprime (a + 2 * k) M ∧
      ∀ j : ℕ, 0 < j → j < 2 * k → 1 < Nat.gcd (a + j) M

/-- Dickson 2-tuple prime pairs in coprime progressions: whenever `a` and `a + 2 * k` are
coprime to `M ≥ 1`, some positive shift `t ≥ 1` yields simultaneous primes `M * t + a` and
`M * t + a + 2 * k`. -/
def H2 : Prop :=
  ∀ k M a : ℕ, 1 ≤ k → 1 ≤ M → Nat.Coprime a M → Nat.Coprime (a + 2 * k) M →
    ∃ t : ℕ, 1 ≤ t ∧ Nat.Prime (M * t + a) ∧ Nat.Prime (M * t + a + 2 * k)

lemma interior_composite_of_gcd_gt_one {k M a t m : ℕ}
    (hM : 1 ≤ M) (ht : 1 ≤ t)
    (hsieve : ∀ j : ℕ, 0 < j → j < 2 * k → 1 < Nat.gcd (a + j) M)
    (hlo : M * t + a < m) (hhi : m < M * t + a + 2 * k) : ¬ m.Prime := by
  set j : ℕ := m - (M * t + a)
  have hj_pos : 0 < j := Nat.sub_pos_of_lt hlo
  have hj_lt : j < 2 * k := by omega
  have hm_eq : m = M * t + (a + j) := by omega
  set g : ℕ := Nat.gcd (a + j) M
  have hg_gt : 1 < g := hsieve j hj_pos hj_lt
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_right (a + j) M
  have hg_dvd_aj : g ∣ a + j := Nat.gcd_dvd_left (a + j) M
  have hg_dvd_m : g ∣ m := by
    rw [hm_eq]
    exact dvd_add (dvd_mul_of_dvd_left hg_dvd_M t) hg_dvd_aj
  have hg_le_M : g ≤ M := Nat.le_of_dvd (by omega) hg_dvd_M
  have hM_le_Mt : M ≤ M * t := Nat.le_mul_of_pos_right M (by omega)
  have hg_lt_m : g < m := by omega
  exact Nat.not_prime_of_dvd_of_lt hg_dvd_m hg_gt hg_lt_m

lemma exists_primeGap_eq_of_consecutive_primes {p d : ℕ}
    (hd : 0 < d) (hp : p.Prime) (hq : (p + d).Prime)
    (hno : ∀ m : ℕ, p < m → m < p + d → ¬ m.Prime) :
    ∃ n : ℕ, primeGap n = d := by
  let n : ℕ := Nat.count Nat.Prime p
  have hpn : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hnext_prime : (Nat.nth Nat.Prime (n + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)
  have hstrict : p < Nat.nth Nat.Prime (n + 1) := by
    rw [← hpn]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
  have hq_idx : Nat.nth Nat.Prime (Nat.count Nat.Prime (p + d)) = p + d := Nat.nth_count hq
  have hn_lt_q : n < Nat.count Nat.Prime (p + d) := by
    by_contra hle
    have hle' : Nat.count Nat.Prime (p + d) ≤ n := Nat.le_of_not_lt hle
    have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hle'
    rw [hq_idx, hpn] at hmono
    omega
  have hnext_le : Nat.nth Nat.Prime (n + 1) ≤ p + d := by
    rw [← hq_idx]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.succ_le_of_lt hn_lt_q)
  have hnext_eq : Nat.nth Nat.Prime (n + 1) = p + d := by
    rcases lt_or_eq_of_le hnext_le with hlt | heq
    · exact False.elim (hno _ hstrict hlt hnext_prime)
    · exact heq
  refine ⟨n, ?_⟩
  unfold primeGap
  rw [hnext_eq, hpn]
  omega

lemma missing_even_gap_nonempty (x : ℕ) :
    {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ ∃ n ≤ x, primeGap n = t}.Nonempty := by
  let M : ℕ := (Finset.range (x + 1)).sup primeGap
  refine ⟨2 * (M + 1), by omega, by omega, ?_⟩
  rintro ⟨n, hnx, hgap⟩
  have hn_mem : n ∈ Finset.range (x + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hnx)
  have hle : primeGap n ≤ M := Finset.le_sup (f := primeGap) hn_mem
  omega

lemma two_mul_le_r_of_all_even_gaps_hit {K x : ℕ}
    (hhit : ∀ k : ℕ, 1 ≤ k → k ≤ K → ∃ n ≤ x, primeGap n = 2 * k) :
    2 * (K + 1) ≤ Erdos853.r x := by
  have hmem : Erdos853.r x ∈ {t : ℕ | 0 < t ∧ t % 2 = 0 ∧ ¬ ∃ n ≤ x, primeGap n = t} :=
    Nat.sInf_mem (missing_even_gap_nonempty x)
  rcases hmem with ⟨hpos, heven, hnot⟩
  by_contra hlt
  have hlt' : Erdos853.r x < 2 * (K + 1) := Nat.lt_of_not_ge hlt
  set k : ℕ := Erdos853.r x / 2
  have hk_eq : 2 * k = Erdos853.r x := by omega
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k ≤ K := by omega
  obtain ⟨n, hnx, hgap⟩ := hhit k hk_lo hk_hi
  exact hnot ⟨n, hnx, hgap.trans hk_eq⟩

lemma tendsto_r_of_all_even_gaps
    (hall : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, primeGap n = 2 * k) :
    atTop.Tendsto Erdos853.r atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  choose idx hidx using hall
  let X : ℕ := (Finset.Icc 1 B).sup (fun k => if hk : 1 ≤ k then idx k hk else 0)
  refine ⟨X, fun x hx => ?_⟩
  have hhit : ∀ k : ℕ, 1 ≤ k → k ≤ B → ∃ n ≤ x, primeGap n = 2 * k := by
    intro k hk1 hkB
    refine ⟨idx k hk1, ?_, hidx k hk1⟩
    have hmem : k ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hk1, hkB⟩
    have hle : (if hk : 1 ≤ k then idx k hk else 0) ≤ X :=
      Finset.le_sup (f := fun k => if hk : 1 ≤ k then idx k hk else 0) hmem
    simp only [hk1, dite_true] at hle
    exact hle.trans hx
  have hbound : 2 * (B + 1) ≤ Erdos853.r x := two_mul_le_r_of_all_even_gaps_hit hhit
  omega

theorem main : H1 → H2 → type_of% @Erdos853.erdos_853.parts.i := by
  intro h1 h2
  apply tendsto_r_of_all_even_gaps
  intro k hk
  obtain ⟨M, a, hM, hca, hcak, hsieve⟩ := h1 k hk
  obtain ⟨t, ht, hp, hq⟩ := h2 k M a hk hM hca hcak
  refine exists_primeGap_eq_of_consecutive_primes (by omega) hp hq ?_
  intro m hlo hhi
  exact interior_composite_of_gcd_gt_one hM ht hsieve hlo hhi

end OMA.R_Erdos853_erdos_853_parts_i_R2
