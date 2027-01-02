import OMAStatements.S_oeis_a266952

-- Reduction oeis-a266952.R1 of A266952: Least prime p such that p-2 and 6n-p and 6n+2-p are also prime, or 0 if no such prime exists.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a266952_R1

/- Sift the four integers around 6k and 6(n-k) at the threshold (6n)^(2/5).
   There is always a surviving class in a complete period. H1 concerns the
   loss in passing to the middle third of [0,n]. On the remaining indices
   each integer has one or two prime factors counted with multiplicity.
   The three pair estimates use the three ways to partition four positions
   into pairs. Together they force at least 1/32 of the indices left by
   the sieve to have four primes, by a quadratic inequality. -/

-- Compare the density of sifted residues in the middle third with
-- their density in one complete period of the congruence system.
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let I := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  let P := (Finset.range (6 * n + 1)).filter fun p => p.Prime ∧ p^5 ≤ (6 * n)^2
  let M := ∏ p ∈ P, p
  let R := fun k : ℕ => ∀ p ∈ P,
    6 * (k : ZMod p) - 1 ≠ 0 ∧ 6 * (k : ZMod p) + 1 ≠ 0 ∧
    6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0
  I.card * ((Finset.range M).filter R).card ≤ 2 * (I.filter R).card * M

-- Fixed gap two. For signs +1 and -1 the weight B gives +4 on two primes,
-- -4 on a mixed pair and 0 on two semiprimes.
def H2 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let I := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  let S := I.filter fun k : ℕ =>
    (6 * n)^2 < (6 * k - 1).minFac^5 ∧ (6 * n)^2 < (6 * k + 1).minFac^5 ∧
    (6 * n)^2 < (6 * (n-k) - 1).minFac^5 ∧ (6 * n)^2 < (6 * (n-k) + 1).minFac^5
  let s := fun x : ℕ => -((-1 : ℤ) ^ x.primeFactorsList.length)
  let f := fun k : ℕ => s (6 * k - 1)
  let g := fun k : ℕ => s (6 * k + 1)
  let B := fun a b : ℤ => a + b + 3 * a * b - 1
  8 * (∑ k ∈ S, B (f k) (g k)) ≥ (S.card : ℤ)

-- Opposite signs of the shifts, with the two arguments summing to 6n.
def H3 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let I := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  let S := I.filter fun k : ℕ =>
    (6 * n)^2 < (6 * k - 1).minFac^5 ∧ (6 * n)^2 < (6 * k + 1).minFac^5 ∧
    (6 * n)^2 < (6 * (n-k) - 1).minFac^5 ∧ (6 * n)^2 < (6 * (n-k) + 1).minFac^5
  let s := fun x : ℕ => -((-1 : ℤ) ^ x.primeFactorsList.length)
  let f := fun k : ℕ => s (6 * k - 1)
  let g := fun k : ℕ => s (6 * k + 1)
  let B := fun a b : ℤ => a + b + 3 * a * b - 1
  8 * (∑ k ∈ S, B (f k) (g (n-k))) ≥ (S.card : ℤ)

-- Equal signs of the shifts, averaging over sums 6n-2 and 6n+2.
def H4 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
  let I := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  let S := I.filter fun k : ℕ =>
    (6 * n)^2 < (6 * k - 1).minFac^5 ∧ (6 * n)^2 < (6 * k + 1).minFac^5 ∧
    (6 * n)^2 < (6 * (n-k) - 1).minFac^5 ∧ (6 * n)^2 < (6 * (n-k) + 1).minFac^5
  let s := fun x : ℕ => -((-1 : ℤ) ^ x.primeFactorsList.length)
  let f := fun k : ℕ => s (6 * k - 1)
  let g := fun k : ℕ => s (6 * k + 1)
  let B := fun a b : ℤ => a + b + 3 * a * b - 1
  4 * (∑ k ∈ S, (B (f k) (f (n-k)) + B (g k) (g (n-k)))) ≥ (S.card : ℤ)

lemma forbidden_bound {p : ℕ} [NeZero p] (n : ℕ) :
    ({1, -1, 6 * (n : ZMod p) - 1, 6 * (n : ZMod p) + 1} : Finset (ZMod p)).card ≤ 4 := by
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (Finset.card_insert_le _ _)
  simp

lemma local_class (n p : ℕ) (hp : p.Prime) :
    ∃ k : ZMod p, 6 * k - 1 ≠ 0 ∧ 6 * k + 1 ≠ 0 ∧
      6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : 5 ≤ p
  · have h6 : (6 : ZMod p) ≠ 0 := by
      have hD : ¬p ∣ 6 := by
        intro hd
        have := Nat.le_of_dvd (by decide : 0 < 6) hd
        interval_cases p
        · exact (by decide : ¬ 5 ∣ 6) hd
        · exact (by decide : ¬ Nat.Prime 6) hp
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 6 p).mp hD
    have hb := lt_of_le_of_lt (forbidden_bound (p:=p) n) (show 4 < (Finset.univ : Finset (ZMod p)).card by
      rw [Finset.card_univ, ZMod.card]
      omega)
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    refine ⟨x / 6, ?_⟩
    rw [mul_sub, mul_div_cancel₀ _ h6]
    exact ⟨sub_ne_zero.mpr hx.1, fun h' => hx.2.1 (eq_neg_of_add_eq_zero_left h'),
      fun h' => hx.2.2.1 (by linear_combination -h'), fun h' => hx.2.2.2 (by linear_combination -h')⟩
  · have hd : p ∣ 6 := by
      have := hp.two_le
      interval_cases p
      · decide
      · decide
      · exact absurd hp (by decide)
    have h6 : (6 : ZMod p) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 6 p).mpr hd
    exact ⟨0, by simp [h6]⟩

-- CRT is used on the complete period, regardless of its size.
lemma period_pos (n : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    let M := ∏ p ∈ P, p
    let R := fun k : ℕ => ∀ p ∈ P,
      6 * (k : ZMod p) - 1 ≠ 0 ∧ 6 * (k : ZMod p) + 1 ≠ 0 ∧
      6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0
    0 < ((Finset.range M).filter R).card := by
  intro M R
  classical
  have hs : ∀ p ∈ P, ∃ t : ℕ,
      6 * (t : ZMod p) - 1 ≠ 0 ∧ 6 * (t : ZMod p) + 1 ≠ 0 ∧
      6 * ((n : ZMod p) - t) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - t) + 1 ≠ 0 := by
    intro p h
    let _ : NeZero p := ⟨(hp p h).ne_zero⟩
    obtain ⟨k,hk⟩ := local_class n p (hp p h)
    exact ⟨k.val, by simpa only [ZMod.natCast_zmod_val] using hk⟩
  choose! a ha using hs
  have hne : ∀ p ∈ P, p ≠ 0 := fun p h => (hp p h).ne_zero
  have hcop : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p h q g hne' => (Nat.coprime_primes (hp p h) (hp q g)).mpr hne'
  let t := Nat.chineseRemainderOfFinset a id P hne hcop
  refine Finset.card_pos.mpr ⟨t.val, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod a id hne hcop), ?_⟩⟩
  intro p h
  rw [(ZMod.natCast_eq_natCast_iff _ (a p) p).mpr (t.property p h)]
  exact ha p h

lemma cutoff {n x : ℕ} (hx : 2 ≤ x) (hx' : x ≤ 6 * n)
    (h : ∀ p ∈ ((Finset.range (6 * n + 1)).filter fun p => p.Prime ∧ p^5 ≤ (6 * n)^2), (x : ZMod p) ≠ 0) :
    (6 * n)^2 < x.minFac^5 := by
  by_contra! he
  have hm := Nat.minFac_le (by omega : 0 < x)
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  exact h x.minFac (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp,he⟩)
    ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.minFac_dvd x))

lemma interval_sifted {n : ℕ} (hn : 2 ≤ n) :
    let I := Finset.Icc ((n + 2) / 3) (2 * n / 3)
    let P := (Finset.range (6 * n + 1)).filter fun p => p.Prime ∧ p^5 ≤ (6 * n)^2
    let R := fun k : ℕ => ∀ p ∈ P,
      6 * (k : ZMod p) - 1 ≠ 0 ∧ 6 * (k : ZMod p) + 1 ≠ 0 ∧
      6 * ((n : ZMod p) - k) - 1 ≠ 0 ∧ 6 * ((n : ZMod p) - k) + 1 ≠ 0
    I.filter R ⊆ I.filter (fun k : ℕ =>
      (6 * n)^2 < (6 * k - 1).minFac^5 ∧ (6 * n)^2 < (6 * k + 1).minFac^5 ∧
      (6 * n)^2 < (6 * (n-k) - 1).minFac^5 ∧ (6 * n)^2 < (6 * (n-k) + 1).minFac^5) := by
  intro I P R k hk
  obtain ⟨hi,hr⟩ := Finset.mem_filter.mp hk
  have hb := Finset.mem_Icc.mp hi
  have hk' : 0 < k := by omega
  have hkn : k < n := by omega
  refine Finset.mem_filter.mpr ⟨hi, cutoff (by omega) (by omega) ?_,
    cutoff (by omega) (by omega) ?_, cutoff (by omega) (by omega) ?_,
    cutoff (by omega) (by omega) ?_⟩
  · intro p hp
    rw [Nat.cast_sub (by omega : 1 ≤ 6 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    exact (hr p hp).1
  · intro p hp
    push_cast
    exact (hr p hp).2.1
  · intro p hp
    rw [Nat.cast_sub (by omega : 1 ≤ 6 * (n-k)), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub hkn.le, Nat.cast_one]
    exact (hr p hp).2.2.1
  · intro p hp
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hkn.le, Nat.cast_one]
    exact (hr p hp).2.2.2

lemma rough_dichotomy {x : ℕ} (hx : 2 ≤ x) (h : x < x.minFac ^ 3) :
    (x.Prime ∧ x.primeFactorsList.length = 1) ∨
    (¬ x.Prime ∧ x.primeFactorsList.length = 2) := by
  by_cases hpx : x.Prime
  · exact Or.inl ⟨hpx, by simp [Nat.primeFactorsList_prime hpx]⟩
  right
  have hmin := Nat.minFac_prime (by omega : x ≠ 1)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd x
  have hq0 : q ≠ 0 := by
    intro e
    rw [e,mul_zero] at hq
    omega
  have hq1 : q ≠ 1 := by
    intro e
    rw [e,mul_one] at hq
    apply hpx
    exact hq.symm ▸ hmin
  have hqp : q.Prime := by
    by_contra hn
    have hf := Nat.minFac_prime hq1
    have hl := Nat.minFac_le_of_dvd hf.two_le
      (show q.minFac ∣ x by rw [hq]; exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _)
    have hs := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hq0) hn
    apply (not_le_of_gt h)
    calc
      x.minFac ^ 3 = x.minFac * x.minFac ^ 2 := by ring
      _ ≤ x.minFac * q := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl 2).trans hs)
      _ = x := hq.symm
  refine ⟨hpx, ?_⟩
  have hl := (Nat.perm_primeFactorsList_mul hmin.ne_zero hq0).length_eq
  rw [← hq, Nat.primeFactorsList_prime hmin, Nat.primeFactorsList_prime hqp] at hl
  exact hl

lemma rough_sign {x X : ℕ} (hx : 2 ≤ x) (hxX : x ≤ X) (ht : X^2 < x.minFac^5) :
    let s := fun x : ℕ => -((-1 : ℤ) ^ x.primeFactorsList.length)
    (s x = 1 ∧ x.Prime) ∨ s x = -1 := by
  have hc : x < x.minFac ^ 3 := by
    by_contra! he
    apply (not_le_of_gt ht)
    calc
      x.minFac ^ 5 ≤ x.minFac ^ 6 :=
        Nat.pow_le_pow_right (Nat.minFac_prime (by omega : x ≠ 1)).pos (by decide)
      _ = (x.minFac ^ 3)^2 := by ring
      _ ≤ X^2 := Nat.pow_le_pow_left (he.trans hxX) 2
  rcases rough_dichotomy hx hc with ⟨hp,h1⟩|⟨_,h2⟩
  · exact Or.inl ⟨by simp [h1],hp⟩
  · exact Or.inr (by simp [h2])

-- The total weight of the six unordered pairs is nonpositive unless
-- all four entries are +1. We retain a quantitative lower bound.
lemma pair_bound {n : ℕ} {S : Finset ℕ} {f g : ℕ → ℤ}
    (hS : ∀ k ∈ S, n-k ∈ S) (hkn : ∀ k ∈ S, k ≤ n)
    (hs : ∀ k ∈ S, (f k = 1 ∨ f k = -1) ∧ (g k = 1 ∨ g k = -1)) :
    let B := fun a b : ℤ => a + b + 3 * a * b - 1
    let L := fun k : ℕ => f k + g k + (f (n-k) + g (n-k))
    8 * (∑ k ∈ S, B (f k) (g k)) ≥ (S.card : ℤ) →
    8 * (∑ k ∈ S, B (f k) (g (n-k))) ≥ (S.card : ℤ) →
    4 * (∑ k ∈ S, (B (f k) (f (n-k)) + B (g k) (g (n-k)))) ≥ (S.card : ℤ) →
    (S.card : ℤ) ≤ 32 * ((S.filter fun k => L k = 4).card : ℤ) := by
  intro B L hU hV hW
  let U := fun k : ℕ => B (f k) (g k)
  let V := fun k : ℕ => B (f k) (g (n-k))
  let W := fun k : ℕ => B (f k) (f (n-k)) + B (g k) (g (n-k))
  let T := fun k : ℕ => U k + U (n-k) + (V k + V (n-k)) + W k
  have hi : ∀ k ∈ S, n-(n-k) = k := fun k hk => Nat.sub_sub_self (hkn k hk)
  have hr (a : ℕ → ℤ) : ∑ k ∈ S, a (n-k) = ∑ k ∈ S, a k :=
    Finset.sum_nbij' (n - ·) (n - ·) hS hS hi hi (fun _ _ => rfl)
  have ht : ∑ k ∈ S, T k =
      2 * (∑ k ∈ S, U k) + 2 * (∑ k ∈ S, V k) + ∑ k ∈ S, W k := by
    simp only [T, Finset.sum_add_distrib, hr, two_mul]
  have hsq (k : ℕ) (hk : k ∈ S) : (f k)^2 + (g k)^2 = 2 := by
    rcases hs k hk with ⟨a | a, b | b⟩ <;> norm_num [a,b]
  have hu : ∑ k ∈ S, T k ≤ ∑ k ∈ S, (if L k = 4 then (24 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro k hk
    have he : 2 * T k = 3 * (L k + 4) * (L k - 2) := by
      dsimp only [T, U, V, W, B, L]
      rw [hi k hk]
      linear_combination -3 * hsq k hk - 3 * hsq (n-k) (hS k hk)
    split_ifs with h
    · rw [h] at he
      omega
    · have hl : -4 ≤ L k ∧ L k ≤ 2 := by
        have h₁ := hs k hk
        have h₂ := hs _ (hS k hk)
        dsimp only [L] at h ⊢
        omega
      have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 * (L k + 4) by omega)
        (show L k - 2 ≤ 0 by omega)
      omega
  rw [ht, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hu
  change 8 * (∑ k ∈ S, U k) ≥ (S.card : ℤ) at hU
  change 8 * (∑ k ∈ S, V k) ≥ (S.card : ℤ) at hV
  change 4 * (∑ k ∈ S, W k) ≥ (S.card : ℤ) at hW
  linarith

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a266952.main := by
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ⟨N₃, h₃⟩ ⟨N₄, h₄⟩
  refine (Set.finite_Iio (N₁ + N₂ + N₃ + N₄ + 2)).subset ?_
  intro n hbad
  by_contra hsmall
  change ¬ n < _ at hsmall
  have hn : 2 ≤ n := by omega
  let I := Finset.Icc ((n + 2) / 3) (2 * n / 3)
  let S := I.filter fun k : ℕ =>
    (6 * n)^2 < (6 * k - 1).minFac^5 ∧ (6 * n)^2 < (6 * k + 1).minFac^5 ∧
    (6 * n)^2 < (6 * (n-k) - 1).minFac^5 ∧ (6 * n)^2 < (6 * (n-k) + 1).minFac^5
  let s := fun x : ℕ => -((-1 : ℤ) ^ x.primeFactorsList.length)
  let f := fun k : ℕ => s (6 * k - 1)
  let g := fun k : ℕ => s (6 * k + 1)
  let L := fun k : ℕ => f k + g k + (f (n-k) + g (n-k))
  have hpos : 0 < S.card := by
    let P := (Finset.range (6 * n + 1)).filter fun p => p.Prime ∧ p^5 ≤ (6 * n)^2
    have hp : ∀ p ∈ P, p.Prime := fun p h => (Finset.mem_filter.mp h).2.1
    have hI : 0 < I.card :=
      Finset.card_pos.mpr ⟨(n+2)/3, Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
    have h := lt_of_lt_of_le (Nat.mul_pos hI (period_pos n P hp)) (h₁ n (by omega))
    have hle := Finset.card_le_card (interval_sifted hn)
    exact lt_of_lt_of_le (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h)) hle
  have hb : ∀ k ∈ S, 0 < k ∧ k < n := by
    intro k hk
    have h := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    omega
  have hr : ∀ k ∈ S, n-k ∈ S := by
    intro k hk
    obtain ⟨hi,ha,hb',hc,hd⟩ := Finset.mem_filter.mp hk
    have hh := Finset.mem_Icc.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),hc,hd,?_⟩
    rw [Nat.sub_sub_self (hb k hk).2.le]
    exact ⟨ha,hb'⟩
  have hp (k : ℕ) (hk : k ∈ S) :
      ((f k = 1 ∧ (6*k-1).Prime) ∨ f k = -1) ∧
      ((g k = 1 ∧ (6*k+1).Prime) ∨ g k = -1) := by
    obtain ⟨hl,hu⟩ := hb k hk
    obtain ⟨_,ha,hc,_⟩ := Finset.mem_filter.mp hk
    exact ⟨rough_sign (by omega) (by omega) ha, rough_sign (by omega) (by omega) hc⟩
  have hs : ∀ k ∈ S, (f k = 1 ∨ f k = -1) ∧ (g k = 1 ∨ g k = -1) := by
    intro k hk
    have h := hp k hk
    omega
  have hcnt : (S.card : ℤ) ≤ 32 * ((S.filter fun k => L k = 4).card : ℤ) :=
    pair_bound (f:=f) (g:=g) hr (fun k hk => (hb k hk).2.le) hs
      (h₂ n (by omega)) (h₃ n (by omega)) (h₄ n (by omega))
  have hgood : 0 < (S.filter fun k => L k = 4).card := by omega
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hgood
  obtain ⟨hkS,hkL⟩ := Finset.mem_filter.mp hk
  have hkn := (hb k hkS).2
  have h := hp k hkS
  have h' := hp _ (hr k hkS)
  dsimp only [L] at hkL
  apply hbad
  refine ⟨6*k+1, ?_, ?_, ?_, ?_⟩
  · exact (h.2.resolve_right (by omega)).2
  · rw [show 6*k+1-2 = 6*k-1 by omega]
    exact (h.1.resolve_right (by omega)).2
  · rw [show 6*n-(6*k+1) = 6*(n-k)-1 by omega]
    exact (h'.1.resolve_right (by omega)).2
  · rw [show 6*n+2-(6*k+1) = 6*(n-k)+1 by omega]
    exact (h'.2.resolve_right (by omega)).2

end OMA.R_oeis_a266952_R1
