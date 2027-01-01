import OMAStatements.S_oeis_a260197

-- Reduction oeis-a260197.R1 of A260197: Least prime p such that pi(p*n) = prime(q*n) for some prime q, where pi(x) denotes the number of primes not exceeding x.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a260197_R1

open Nat Finset

/- Write P for the one-based sequence of primes. J k is either kn or P(kn).
For a squarefree index k, W k counts prime multipliers in the half-open gap
[P(J k), P(J k + 1)) after scaling by n. The subtraction of one before
division includes a multiple at the lower endpoint and excludes the upper.

The two estimates use a finite Vaughan decomposition. Removing the small
divisors of log gives L = (Λ restricted to inputs above u) ∗ ζ. Convolving
with μ recovers the restricted Λ, and the squarefree weight removes powers.
The factor 2/3 simply separates a positive contribution from the allowed loss.
-/

lemma pc_le_iff (x k : ℕ) :
    Nat.primeCounting x ≤ k ↔ x < Nat.nth Nat.Prime k := by
  exact Nat.gc_count_nth Nat.infinite_setOfPred_prime (x+1) k

lemma pc_interval {j : ℕ} (hj : 1 ≤ j) (x : ℕ) :
    Nat.primeCounting x = j ↔
      Nat.nth Nat.Prime (j-1) ≤ x ∧ x < Nat.nth Nat.Prime j := by
  have lo := pc_le_iff x (j-1)
  have hi := pc_le_iff x j
  omega

-- The same rank identity is used in primeCounting_nth_prime in
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/mo-376217.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/2b01440ad327bb932201782f111f117a0d1d4803/proofs/oeis-a097144.R1.H2.lean
-- Here we derive it directly from the Galois connection.
lemma pc_rank (k : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime k) = k+1 := by
  rw [pc_interval (by omega), Nat.add_sub_cancel]
  exact ⟨le_rfl, (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (by omega)⟩

lemma indexed_iff {j m : ℕ} (hj : 1 ≤ j) :
    m = Nat.nth Nat.Prime (j-1) ↔ m.Prime ∧ Nat.primeCounting m = j := by
  constructor
  · rintro rfl
    exact ⟨Nat.prime_nth_prime _, (pc_rank _).trans (by omega)⟩
  · rintro ⟨hm, hmj⟩
    have h : Nat.nth Nat.Prime (Nat.count Nat.Prime m) = m := Nat.nth_count hm
    rw [← h] at hmj
    rw [pc_rank] at hmj
    rw [← h, show j - 1 = Nat.count Nat.Prime m by omega]

-- Take the first prime strictly above the lower integer cutoff.
lemma hit_of_rise {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j)
    (h : 0 < Nat.primeCounting ((Nat.nth Nat.Prime j - 1) / n) -
      Nat.primeCounting ((Nat.nth Nat.Prime (j-1) - 1) / n)) :
    ∃ p : ℕ, p.Prime ∧ Nat.primeCounting (p*n) = j := by
  let k := Nat.primeCounting ((Nat.nth Nat.Prime (j-1) - 1) / n)
  let p := Nat.nth Nat.Prime k
  have hlo : (Nat.nth Nat.Prime (j-1) - 1) / n < p := (pc_le_iff _ k).mp le_rfl
  have hhi : p ≤ (Nat.nth Nat.Prime j - 1) / n := by
    by_contra! he
    have hc := (pc_le_iff _ k).mpr he
    change Nat.primeCounting _ ≤ Nat.primeCounting ((Nat.nth Nat.Prime (j-1) - 1) / n) at hc
    omega
  refine ⟨p, Nat.prime_nth_prime _, (pc_interval hj _).mpr ⟨?_,?_⟩⟩
  · rw [Nat.div_lt_iff_lt_mul hn] at hlo
    omega
  · rw [Nat.le_div_iff_mul_le hn] at hhi
    have := (Nat.prime_nth_prime j).pos
    omega

open ArithmeticFunction

lemma tail_inversion (u k : ℕ) :
    (∑ e ∈ k.divisorsAntidiagonal, (Real.log (e.1 : ℝ) -
         ∑ r ∈ e.1.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r) *
        (ArithmeticFunction.moebius e.2 : ℝ)) =
      if u < k then ArithmeticFunction.vonMangoldt k else 0 := by
  let T : ArithmeticFunction ℝ :=
    ⟨fun i => if u < i then ArithmeticFunction.vonMangoldt i else 0, by simp⟩
  let Z := (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hL (m : ℕ) : Real.log (m : ℝ) -
        (∑ r ∈ m.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r) = (T * Z) m := by
    rw [← ArithmeticFunction.vonMangoldt_sum, ArithmeticFunction.coe_mul_zeta_apply]
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hu : i ≤ u
    · simp [hu, not_lt.mpr hu, T]
    · simp [hu, lt_of_not_ge hu, T]
  have hinv : (T * Z) * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = T := by
    rw [mul_comm, mul_comm T, ← mul_assoc, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  simp_rw [hL]
  change ((T * Z) * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) k = _
  rw [hinv]
  rfl

-- Reindex by the two factors, with no rectangular overcount at the boundary.
lemma sum_group_products (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ Ioc 0 X, ∑ e ∈ k.divisorsAntidiagonal, f e.1 e.2) =
      ∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X/d), f d m := by
  rw [Finset.sum_sigma' (Ioc 0 X) (fun k => k.divisorsAntidiagonal) (fun _ e => f e.1 e.2)]
  rw [Finset.sum_sigma' (Ioc 0 X) (fun d => Ioc 0 (X/d)) (fun d m => f d m)]
  refine Finset.sum_bij' (fun e _ => ⟨e.2.1,e.2.2⟩) (fun e _ => ⟨e.1*e.2,(e.1,e.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k,d,m⟩ h
    simp only [mem_sigma, mem_Ioc, mem_divisorsAntidiagonal] at h ⊢
    have hp : 0 < d*m := h.2.1.symm ▸ h.1.1
    have hd : 0 < d := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hp)
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hp)
    refine ⟨⟨hd, le_trans (Nat.le_mul_of_pos_right d hm) ?_⟩, hm, ?_⟩
    · exact h.2.1.trans_le h.1.2
    · rw [Nat.le_div_iff_mul_le hd, mul_comm]
      exact h.2.1.trans_le h.1.2
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Ioc, mem_divisorsAntidiagonal] at h ⊢
    have hp := Nat.mul_pos h.1.1 h.2.1
    exact ⟨⟨hp, (mul_comm d m).trans_le ((Nat.le_div_iff_mul_le h.1.1).mp h.2.2)⟩, trivial, ne_of_gt hp⟩
  · rintro ⟨k,d,m⟩ h
    simp only [mem_sigma, mem_Ioc, mem_divisorsAntidiagonal] at h
    simp only [h.2.1]
  · intros
    rfl
  · intros
    rfl

lemma split_weighted (X u : ℕ) (W : ℕ → ℝ) :
    let L := fun m : ℕ => Real.log (m : ℝ) -
      ∑ r ∈ m.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r
    (∑ k ∈ Ioc 0 X, (if u < k then ArithmeticFunction.vonMangoldt k else 0) * W k) =
      (∑ m ∈ Ioc 0 X, L m * ∑ d ∈ Ioc 0 (min u (X/m)), (ArithmeticFunction.moebius d : ℝ) * W (m*d)) +
      (∑ m ∈ Ioc 0 X, L m * ∑ d ∈ Ioc u (X/m), (ArithmeticFunction.moebius d : ℝ) * W (m*d)) := by
  intro L
  let f := fun m d : ℕ => L m * ((ArithmeticFunction.moebius d : ℝ) * W (m*d))
  trans ∑ k ∈ Ioc 0 X, ∑ e ∈ k.divisorsAntidiagonal, f e.1 e.2
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← tail_inversion, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    dsimp [f,L]
    rw [mul_assoc, (Nat.mem_divisorsAntidiagonal.mp he).1]
  rw [sum_group_products, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_add]
  dsimp [f]
  rw [← Finset.mul_sum]
  rcases le_total u (X/m) with h|h
  · rw [min_eq_left h, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) h]
  · rw [min_eq_right h, Ioc_eq_empty_of_le h, Finset.sum_empty, add_zero]

-- The von Mangoldt weight alone would also allow proper prime powers.
lemma isolate_prime (X u : ℕ) (w : ℕ → ℕ)
    (h : 0 < ∑ k ∈ Ioc 0 X, (if u < k then ArithmeticFunction.vonMangoldt k else 0) *
          ((ArithmeticFunction.moebius k : ℝ)^2 * (w k : ℝ))) :
    ∃ q : ℕ, q.Prime ∧ 0 < w q := by
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  refine ⟨k, ?_, ?_⟩
  · have hp : IsPrimePow k := by
      by_contra hnp
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp] at hne
      simp at hne
    by_contra hnk
    rw [ArithmeticFunction.moebius_apply_isPrimePow_not_prime hp hnk] at hne
    simp at hne
  · by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hne

lemma shorten (X u : ℕ) (g : ℕ → ℝ) (hg : ∀ m ≤ u, g m = 0) :
    ∑ m ∈ Ioc 0 X, g m = ∑ m ∈ Ioc u X, g m := by
  symm
  refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
  · simp only [mem_Ioc] at hm ⊢
    omega
  · simp only [mem_Ioc] at hm hnot
    exact hg m (by omega)

lemma swap_small (X u : ℕ) (L W : ℕ → ℝ) (hL : ∀ m ≤ u, L m = 0) :
    (∑ m ∈ Ioc 0 X, L m * ∑ d ∈ Ioc 0 (min u (X/m)), (ArithmeticFunction.moebius d : ℝ) * W (m*d)) =
      ∑ d ∈ Ioc 0 u, (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ Ioc u (X/d), L m * W (m*d) := by
  let f := fun m d : ℕ => L m * ((ArithmeticFunction.moebius d : ℝ) * W (m*d))
  trans ∑ d ∈ Ioc 0 u, ∑ m ∈ Ioc 0 (X/d), f m d
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (Ioc 0 X) (fun m => Ioc 0 (min u (X/m))) f]
    rw [Finset.sum_sigma' (Ioc 0 u) (fun d => Ioc 0 (X/d)) (fun d m => f m d)]
    refine Finset.sum_bij' (fun e _ => ⟨e.2,e.1⟩) (fun e _ => ⟨e.2,e.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m,d⟩ h
      simp only [mem_sigma,mem_Ioc,le_min_iff] at h ⊢
      refine ⟨⟨h.2.1,h.2.2.1⟩,h.1.1,?_⟩
      rw [Nat.le_div_iff_mul_le h.2.1, mul_comm]
      exact (Nat.le_div_iff_mul_le h.1.1).mp h.2.2.2
    · rintro ⟨d,m⟩ h
      simp only [mem_sigma,mem_Ioc,le_min_iff] at h ⊢
      refine ⟨⟨h.2.1, h.2.2.trans (Nat.div_le_self _ _)⟩,h.1.1,h.1.2,?_⟩
      rw [Nat.le_div_iff_mul_le h.2.1, mul_comm]
      exact (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    · intros
      rfl
    · intros
      rfl
    · intros
      rfl
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [shorten _ u _ (fun m hm => by simp [f,hL m hm]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => mul_left_comm _ _ _

lemma transfer_sieve (w : ℕ → ℕ) (X u n : ℕ)
    (h :
      let L := fun m : ℕ => Real.log (m : ℝ) -
        ∑ r ∈ m.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r
      let W := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)^2 * (w k : ℝ)
      (X : ℝ) * (2 / 3) < (n : ℝ) *
        (∑ d ∈ Ioc 0 u, (ArithmeticFunction.moebius d : ℝ) * ∑ m ∈ Ioc u (X/d), L m * W (m*d)) ∧
      -(X : ℝ) * (2 / 3) ≤ (n : ℝ) *
        (∑ m ∈ Ioc u X, L m * ∑ d ∈ Ioc u (X/m), (ArithmeticFunction.moebius d : ℝ) * W (m*d))) :
    ∃ q : ℕ, q.Prime ∧ 0 < w q := by
  apply isolate_prime X u
  let L := fun m : ℕ => Real.log (m : ℝ) -
      ∑ r ∈ m.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r
  have hL : ∀ m ≤ u, L m = 0 := by
    intro m hm
    have hd : (m.divisors.filter fun r => r ≤ u) = m.divisors := by
      apply Finset.filter_true_of_mem
      intro r hr
      obtain ⟨hdr,hne⟩ := Nat.mem_divisors.mp hr
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdr).trans hm
    dsimp [L]
    rw [hd, ArithmeticFunction.vonMangoldt_sum, sub_self]
  rw [split_weighted]
  dsimp only at h ⊢
  rw [swap_small X u L (fun k => (ArithmeticFunction.moebius k : ℝ)^2 * (w k : ℝ)) hL]
  rw [shorten X u (fun m => L m * ∑ d ∈ Ioc u (X/m), (ArithmeticFunction.moebius d : ℝ) *
      ((ArithmeticFunction.moebius (m*d) : ℝ)^2 * (w (m*d) : ℝ))) (fun m hm => by rw [hL m hm,zero_mul])]
  dsimp only [L]
  by_contra! hbad
  have hmul := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n) hbad
  rw [mul_add] at hmul
  linarith only [h.1, h.2, hmul]

-- Give the intermediate prime as a certificate and verify its rank by counting.
set_option maxHeartbeats 1500000 in
lemma initial_cases {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 8) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.primeCounting (p*n) = Nat.nth Nat.Prime (q*n-1)) ∧
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.primeCounting (p*n) = q*n) := by
  have cert (i p q r a b : ℕ)
      (h : 1 ≤ i ∧ p.Prime ∧ q.Prime ∧ Nat.primeCounting (p*i) = r ∧
           r.Prime ∧ Nat.primeCounting r = q*i ∧
           a.Prime ∧ b.Prime ∧ Nat.primeCounting (a*i) = b*i) :
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.primeCounting (p*i) = Nat.nth Nat.Prime (q*i-1)) ∧
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Nat.primeCounting (p*i) = q*i) := by
    rcases h with ⟨hi,hp,hq,hc,hr,hrc,ha,hb,he⟩
    refine ⟨⟨p,q,hp,hq,?_⟩,⟨a,b,ha,hb,he⟩⟩
    exact hc.trans ((indexed_iff (Nat.mul_pos hq.pos hi)).mpr ⟨hr,hrc⟩)
  interval_cases n
  · exact cert 1 5 2 3 3 2 (by decide +kernel)
  · exact cert 2 277 13 101 5 2 (by decide +kernel)
  · exact cert 3 29 3 23 5 2 (by decide +kernel)
  · exact cert 4 17 2 19 5 2 (by decide +kernel)
  · exact cert 5 43 3 47 127 23 (by decide +kernel)
  · exact cert 6 103 5 113 11 3 (by decide +kernel)
  · exact cert 7 53 3 73 11 3 (by decide +kernel)
  · exact cert 8 31 2 53 7 2 (by decide +kernel)

-- Short divisors. Expanding L gives sums over multiples with moduli at most u².
-- Composite indices such as products of two primes above u contribute here.
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∀ b : Bool, ∃ u : ℕ, n ≤ u ∧
    let X := u^3
    let J := fun k : ℕ => if b then Nat.nth Nat.Prime (k*n-1) else k*n
    let C := fun i : ℕ => Nat.primeCounting ((Nat.nth Nat.Prime i - 1) / n)
    let W := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)^2 *
      ((C (J k) - C (J k - 1) : ℕ) : ℝ)
    let L := fun m : ℕ => Real.log (m : ℝ) -
      ∑ r ∈ m.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r
    (X : ℝ) * (2 / 3) < (n : ℝ) *
      ∑ d ∈ Ioc 0 u, (ArithmeticFunction.moebius d : ℝ) *
        ∑ m ∈ Ioc u (X/d), L m * W (m*d)

-- Bilinear remainder. Both factors of every index exceed u.
-- Only a one-sided bound on the signed sum is needed.
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → ∀ b : Bool, ∀ u : ℕ, n ≤ u →
    let X := u^3
    let J := fun k : ℕ => if b then Nat.nth Nat.Prime (k*n-1) else k*n
    let C := fun i : ℕ => Nat.primeCounting ((Nat.nth Nat.Prime i - 1) / n)
    let W := fun k : ℕ => (ArithmeticFunction.moebius k : ℝ)^2 *
      ((C (J k) - C (J k - 1) : ℕ) : ℝ)
    let L := fun m : ℕ => Real.log (m : ℝ) -
      ∑ r ∈ m.divisors with r ≤ u, ArithmeticFunction.vonMangoldt r
    show Prop from -(X : ℝ) * (2 / 3) ≤ (n : ℝ) *
      ∑ m ∈ Ioc u X, L m * ∑ d ∈ Ioc u (X/m),
        (ArithmeticFunction.moebius d : ℝ) * W (m*d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260197.main := by
  intro h₁ h₂
  have large_case (n : ℕ) (hn : 9 ≤ n) (b : Bool) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
        Nat.primeCounting (p*n) = (if b then Nat.nth Nat.Prime (q*n-1) else q*n) := by
    let J := fun k : ℕ => if b then Nat.nth Nat.Prime (k*n-1) else k*n
    let C := fun i : ℕ => Nat.primeCounting ((Nat.nth Nat.Prime i - 1) / n)
    let w := fun k : ℕ => C (J k) - C (J k - 1)
    obtain ⟨u,hu,hh⟩ := h₁ n hn b
    obtain ⟨q,hq,hw⟩ := transfer_sieve w (u^3) u n ⟨hh, h₂ n hn b u hu⟩
    have hj : 1 ≤ J q := by
      dsimp [J]
      split
      · exact (Nat.prime_nth_prime _).pos
      · exact Nat.mul_pos hq.pos (by omega)
    obtain ⟨p,hp,he⟩ := hit_of_rise (by omega : 1 ≤ n) hj hw
    exact ⟨p,q,hp,hq,he⟩
  constructor
  · intro n hn
    by_cases h : n ≤ 8
    · exact (initial_cases hn h).1
    · exact large_case n (by omega) true
  · intro n hn
    by_cases h : n ≤ 8
    · exact (initial_cases hn h).2
    · exact large_case n (by omega) false

end OMA.R_oeis_a260197_R1
