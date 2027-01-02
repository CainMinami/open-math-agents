import OMAReductions.R_Erdos1052_erdos_1052_R50_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Classification at valuations six through ten

The first comparison forces the block 3. The second forces 5, then 7 and 13.
For valuation eight the four known blocks leave a gain of 260/257 and a
total cost of two. One of the remaining bases must be 257.
-/

open OMA.R_Erdos1052_erdos_1052_R50_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R50_H2_R1

noncomputable section

open Classical

/-- The entire power of a prime in the factorization of n. -/
def block (n p : ℕ) : ℕ := p ^ n.factorization p

/-- The odd prime bases of the blocks. -/
def bases (n : ℕ) : Finset ℕ := n.primeFactors.erase 2

def cost (q : ℕ) : ℕ := (q + 1).factorization 2

def gain (q : ℕ) : ℚ := ((q : ℚ) + 1) / q

def target (a : ℕ) : ℚ := (2 : ℚ) ^ (a + 1) / (2 ^ a + 1)

def weight (L : ℚ) (q : ℕ) : ℚ := gain q / L ^ cost q

variable {n p : ℕ}

private theorem exponent_pos (hp : p ∈ n.primeFactors) : 0 < n.factorization p := by
  have h : p ∈ n.factorization.support := by
    rw [Nat.support_factorization]
    exact hp
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)

private theorem block_pos (hp : p ∈ n.primeFactors) : 0 < block n p :=
  pow_pos (Nat.pos_of_mem_primeFactors hp) _

private theorem block_support (hp : p ∈ n.primeFactors) :
    (block n p).primeFactors = {p} := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (exponent_pos hp).ne'
  rw [block, hk, Nat.primeFactors_pow_succ, (Nat.prime_of_mem_primeFactors hp).primeFactors]

private theorem subprod_pos {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    0 < ∏ p ∈ s, block n p :=
  Finset.prod_pos fun _ hp => block_pos (hs hp)

private theorem subprod_support {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, block n p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpn := hs (Finset.mem_insert_self p s)
    have hsn : s ⊆ n.primeFactors := fun _ h => hs (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert hp, Nat.primeFactors_mul (block_pos hpn).ne' (subprod_pos hsn).ne',
      block_support hpn, ih hsn, Finset.singleton_union]

private theorem mem_full (hn : 0 < n) {d : ℕ} :
    d ∈ insert n (Erdos1052.properUnitaryDivisors n) ↔ d ∣ n ∧ d.Coprime (n / d) := by
  simp only [Finset.mem_insert, Erdos1052.properUnitaryDivisors, Finset.mem_filter,
    Finset.mem_Ico]
  constructor
  · rintro (rfl | ⟨_, hd, hc⟩)
    · exact ⟨dvd_refl _, by simp [Nat.div_self hn]⟩
    · exact ⟨hd, hc⟩
  · rintro ⟨hd, hc⟩
    rcases (Nat.le_of_dvd hn hd).eq_or_lt with he | hl
    · exact Or.inl he
    · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn, hl⟩, hd, hc⟩

private theorem subprod_unitary (hn : 0 < n) {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, block n p) ∈ insert n (Erdos1052.properUnitaryDivisors n) := by
  have ht : n.primeFactors \ s ⊆ n.primeFactors := Finset.sdiff_subset
  have he : n = (∏ p ∈ s, block n p) * ∏ p ∈ n.primeFactors \ s, block n p := by
    rw [mul_comm, Finset.prod_sdiff hs]
    exact Nat.prod_primeFactors_pow_factorization hn.ne'
  apply (mem_full hn).mpr
  refine ⟨⟨_, he⟩, ?_⟩
  rw [Nat.div_eq_of_eq_mul_right (subprod_pos hs) he]
  apply Nat.coprime_of_dvd
  intro p hp hd hq
  have hps := Nat.mem_primeFactors.mpr ⟨hp, hd, (subprod_pos hs).ne'⟩
  have hpt := Nat.mem_primeFactors.mpr ⟨hp, hq, (subprod_pos ht).ne'⟩
  rw [subprod_support hs] at hps
  rw [subprod_support ht] at hpt
  exact (Finset.mem_sdiff.mp hpt).2 hps

private theorem unitary_subprod (hn : 0 < n) {d : ℕ}
    (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    (∏ p ∈ d.primeFactors, block n p) = d := by
  have hd0 := (Nat.pos_of_dvd_of_pos hd hn).ne'
  have he : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hq : n / d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hn.ne' he.symm
  have hf : n.factorization = d.factorization + (n / d).factorization :=
    (congrArg Nat.factorization he.symm).trans (Nat.factorization_mul hd0 hq)
  calc
    (∏ p ∈ d.primeFactors, block n p) = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hnd : ¬ p ∣ n / d := by
        intro h
        exact Finset.disjoint_left.mp hc.disjoint_primeFactors hp
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h, hq⟩)
      rw [block, hf, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm

/-- Expanding the product selects exactly the unitary divisors, including n. -/
theorem unitary_product (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (block n p + 1)) = 2 * n := by
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  calc
    (∏ p ∈ n.primeFactors, (block n p + 1)) =
        ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d := by
      rw [Finset.prod_add_one]
      refine Finset.sum_bij (fun s _ => ∏ p ∈ s, block n p) ?_ ?_ ?_ ?_
      · intro s hs
        exact subprod_unitary hn.2 (Finset.mem_powerset.mp hs)
      · intro s hs t ht he
        exact (subprod_support (Finset.mem_powerset.mp hs)).symm.trans
          ((congrArg Nat.primeFactors he).trans (subprod_support (Finset.mem_powerset.mp ht)))
      · intro d hd
        obtain ⟨hdv, hc⟩ := (mem_full hn.2).mp hd
        refine ⟨d.primeFactors, Finset.mem_powerset.mpr ?_, unitary_subprod hn.2 hdv hc⟩
        intro p hp
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hdv, hn.2.ne'⟩
      · intro s _
        rfl
    _ = 2 * n := by rw [Finset.sum_insert hnot, hn.1, two_mul]

theorem base_prime (hp : p ∈ bases n) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2

theorem base_ge_three (hp : p ∈ bases n) : 3 ≤ p :=
  Nat.succ_le_of_lt (lt_of_le_of_ne (base_prime hp).two_le (Finset.mem_erase.mp hp).1.symm)

theorem base_le_block (hp : p ∈ bases n) : p ≤ block n p := by
  have he : 1 ≤ n.factorization p := exponent_pos (Finset.mem_erase.mp hp).2
  simpa only [block, pow_one] using Nat.pow_le_pow_right (base_prime hp).pos he

theorem block_cases (hp : p ∈ bases n) : block n p = p ∨ p ^ 2 ≤ block n p := by
  have he : 1 ≤ n.factorization p := exponent_pos (Finset.mem_erase.mp hp).2
  rcases he.eq_or_lt with h | h
  · left
    rw [block, ← h, pow_one]
  · exact Or.inr (Nat.pow_le_pow_right (base_prime hp).pos h)

theorem cost_pos (hp : p ∈ bases n) : 1 ≤ cost (block n p) := by
  have hodd : ¬ 2 ∣ block n p := by
    intro hd
    unfold block at hd
    have h : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hd
    exact (Finset.mem_erase.mp hp).1
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (base_prime hp)).mp h).symm
  unfold cost
  have hz : block n p + 1 ≠ 0 := Nat.succ_ne_zero _
  apply (Nat.prime_two.pow_dvd_iff_le_factorization hz).mp
  rw [pow_one]
  omega

theorem cost_eq {q k : ℕ} (hl : 2 ^ k ∣ q + 1) (hu : ¬ 2 ^ (k + 1) ∣ q + 1) :
    cost q = k := by
  have hz : q + 1 ≠ 0 := Nat.succ_ne_zero q
  have hc : ∀ j : ℕ, 2 ^ j ∣ q + 1 ↔ j ≤ cost q :=
    fun _ => Nat.prime_two.pow_dvd_iff_le_factorization hz
  exact le_antisymm (Nat.le_of_not_lt fun h => hu ((hc _).mpr h)) ((hc k).mp hl)

theorem cost_three : cost 3 = 2 := cost_eq (by norm_num) (by norm_num)
theorem cost_five : cost 5 = 1 := cost_eq (by norm_num) (by norm_num)
theorem cost_seven : cost 7 = 3 := cost_eq (by norm_num) (by norm_num)
theorem cost_eleven : cost 11 = 2 := cost_eq (by norm_num) (by norm_num)
theorem cost_thirteen : cost 13 = 1 := cost_eq (by norm_num) (by norm_num)

private theorem cost_sum (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ p ∈ s, (f p + 1)).factorization 2 = ∑ p ∈ s, cost (f p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpos : 0 < ∏ i ∈ s, (f i + 1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hz : f p + 1 ≠ 0 := Nat.succ_ne_zero _
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      Nat.factorization_mul hz hpos.ne', Finsupp.add_apply, ih]
    rfl

/-- The two integer identities and their 2-adic and rational consequences. -/
structure Balance (n a : ℕ) : Prop where
  pos : 0 < n
  blocks : 2 ^ a * (∏ p ∈ bases n, block n p) = n
  shifts : (2 ^ a + 1) * (∏ p ∈ bases n, (block n p + 1)) = 2 * n
  costs : (∑ p ∈ bases n, cost (block n p)) = a + 1
  gains : (∏ p ∈ bases n, gain (block n p)) = target a

private theorem gains_of_products {a : ℕ}
    (hb : 2 ^ a * (∏ p ∈ bases n, block n p) = n)
    (hs : (2 ^ a + 1) * (∏ p ∈ bases n, (block n p + 1)) = 2 * n) :
    (∏ p ∈ bases n, gain (block n p)) = target a := by
  have hpos : 0 < ∏ p ∈ bases n, (block n p : ℚ) := by
    refine Finset.prod_pos ?_
    intro p hp
    exact_mod_cast block_pos (Finset.mem_erase.mp hp).2
  have he : ((2 : ℚ) ^ a + 1) * (∏ p ∈ bases n, ((block n p : ℚ) + 1)) =
      2 * (2 ^ a * ∏ p ∈ bases n, (block n p : ℚ)) := by
    exact_mod_cast hs.trans (congrArg (fun m : ℕ => 2 * m) hb.symm)
  have hz : (2 : ℚ) ^ a + 1 ≠ 0 := by positivity
  unfold gain target
  rw [Finset.prod_div_distrib, div_eq_div_iff hpos.ne' hz,
    mul_comm _ ((2 : ℚ) ^ a + 1), he, pow_succ]
  ring

theorem balance_of_perfect (hn : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    Balance n (n.factorization 2) := by
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact Nat.ne_of_gt ha
  have hb : 2 ^ n.factorization 2 * (∏ p ∈ bases n, block n p) = n :=
    (Finset.mul_prod_erase n.primeFactors (block n) htwo).trans
      (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hs : (2 ^ n.factorization 2 + 1) * (∏ p ∈ bases n, (block n p + 1)) = 2 * n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => block n p + 1) htwo).trans
      (unitary_product hn)
  refine ⟨hn.2, hb, hs, ?_, gains_of_products hb hs⟩
  have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (Nat.ne_of_gt ha)
  have hodd : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [Nat.dvd_add_right hd]
    decide
  have hpos : 0 < ∏ p ∈ bases n, (block n p + 1) :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hz : 2 ^ n.factorization 2 + 1 ≠ 0 := Nat.succ_ne_zero _
  calc
    (∑ p ∈ bases n, cost (block n p)) =
        ((2 ^ n.factorization 2 + 1) * (∏ p ∈ bases n, (block n p + 1))).factorization 2 := by
      rw [Nat.factorization_mul hz hpos.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hodd, zero_add, cost_sum]
    _ = (2 * n).factorization 2 := by rw [hs]
    _ = n.factorization 2 + 1 := by
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
        Nat.prime_two.factorization_self, add_comm]

theorem gain_anti {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) : gain y ≤ gain x := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast hx
  have hy' : (0 : ℚ) < y := by exact_mod_cast hx.trans_le hxy
  have hxy' : (x : ℚ) ≤ y := by exact_mod_cast hxy
  unfold gain
  apply (div_le_div_iff₀ hy' hx').mpr
  rw [add_mul, add_mul, one_mul, one_mul, mul_comm (y : ℚ) (x : ℚ)]
  exact add_le_add le_rfl hxy'

theorem one_le_gain {q : ℕ} (hq : 0 < q) : 1 ≤ gain q := by
  have h : (0 : ℚ) < q := by exact_mod_cast hq
  unfold gain
  rw [le_div_iff₀ h, one_mul]
  exact le_add_of_nonneg_right zero_le_one

theorem weight_le {L : ℚ} {k : ℕ} (hp : p ∈ bases n) (hL : 1 ≤ L)
    (hk : 0 < k) (hle : k ≤ block n p) :
    weight L (block n p) ≤ gain k / L := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hpow : L ≤ L ^ cost (block n p) := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (cost_pos hp)
  unfold weight
  apply (div_le_div_iff₀ (pow_pos hpos _) hpos).mpr
  exact mul_le_mul (gain_anti hk hle) hpow hpos.le (zero_le_one.trans (one_le_gain hk))

private theorem prod_on {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℚ) :
    (∏ p ∈ t, if p ∈ s then f p else 1) = ∏ p ∈ s, f p := by
  have he : t.filter (fun p => p ∈ s) = s := by
    ext p
    rw [Finset.mem_filter]
    exact ⟨And.right, fun hp => ⟨hst hp, hp⟩⟩
  rw [← Finset.prod_filter, he]

/-- Divide each gain by L raised to its cost. The comparison set may include
absent primes, since each of its factors is at least one. -/
theorem Balance.bound {a : ℕ} (b : Balance n a) {L : ℚ} (hL : 1 ≤ L)
    (e : Finset ℕ) (u : ℕ → ℕ)
    (h : ∀ p ∈ bases n, weight L (block n p) ≤ 1 ∨
      p ∈ e ∧ weight L (block n p) ≤ weight L (u p)) :
    target a / L ^ (a + 1) ≤ ∏ p ∈ e, max 1 (weight L (u p)) := by
  have hpos : 0 < L := zero_lt_one.trans_le hL
  calc
    target a / L ^ (a + 1) = ∏ p ∈ bases n, weight L (block n p) := by
      unfold weight
      rw [Finset.prod_div_distrib, b.gains, Finset.prod_pow_eq_pow_sum, b.costs]
    _ = ∏ p ∈ bases n ∪ e, if p ∈ bases n then weight L (block n p) else 1 :=
      (prod_on Finset.subset_union_left (fun p => weight L (block n p))).symm
    _ ≤ ∏ p ∈ bases n ∪ e, if p ∈ e then max 1 (weight L (u p)) else 1 := by
      refine Finset.prod_le_prod ?_ ?_
      · intro p _
        by_cases hp : p ∈ bases n
        · rw [if_pos hp, weight]
          have hq := (base_prime hp).pos.trans_le (base_le_block hp)
          exact div_nonneg (zero_le_one.trans (one_le_gain hq)) (pow_nonneg hpos.le _)
        · rw [if_neg hp]
          exact zero_le_one
      · intro p _
        by_cases hp : p ∈ bases n
        · rw [if_pos hp]
          rcases h p hp with h1 | ⟨he, hu⟩
          · split
            · exact h1.trans (le_max_left _ _)
            · exact h1
          · rw [if_pos he]
            exact hu.trans (le_max_right _ _)
        · rw [if_neg hp]
          split
          · exact le_max_left _ _
          · exact le_rfl
    _ = ∏ p ∈ e, max 1 (weight L (u p)) :=
      prod_on Finset.subset_union_right (fun p => max 1 (weight L (u p)))

end

end OMA.R_Erdos1052_erdos_1052_R50_H2_R1

noncomputable section

open Classical

variable {n a p q : ℕ}

private def SimpleBlock (n p : ℕ) : Prop := p ∈ bases n ∧ block n p = p

private theorem cost_nine : cost 9 = 1 := cost_eq (by norm_num) (by norm_num)
private theorem cost_seventeen : cost 17 = 1 := cost_eq (by norm_num) (by norm_num)
private theorem cost_nineteen : cost 19 = 2 := cost_eq (by norm_num) (by norm_num)
private theorem cost_twenty_three : cost 23 = 3 := cost_eq (by norm_num) (by norm_num)
private theorem cost_twenty_five : cost 25 = 1 := cost_eq (by norm_num) (by norm_num)
private theorem cost_twenty_nine : cost 29 = 1 := cost_eq (by norm_num) (by norm_num)
private theorem cost_thirty_one : cost 31 = 5 := cost_eq (by norm_num) (by norm_num)

private theorem primes_below_twenty_three (hp : Nat.Prime p) (hl : 3 ≤ p) (hu : p < 23) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  interval_cases p <;> norm_num at hp
  all_goals norm_num

private theorem primes_from_twenty_three (hp : Nat.Prime p) (hl : 23 ≤ p) (hu : p < 37) :
    p = 23 ∨ p = 29 ∨ p = 31 := by
  interval_cases p <;> norm_num at hp
  all_goals norm_num

private theorem small_square (hp : p ∈ bases n) (hsq : p ^ 2 ≤ block n p)
    (hu : block n p < 37) : p = 3 ∨ p = 5 := by
  have hlt : p < 7 := by
    by_contra h
    have hle := (Nat.pow_le_pow_left (le_of_not_gt h) 2).trans hsq
    exact (by decide : ¬ (7 : ℕ) ^ 2 < 37) (hle.trans_lt hu)
  have hprime := base_prime hp
  have hl := base_ge_three hp
  clear * - hprime hl hlt
  interval_cases p <;> norm_num at hprime
  all_goals norm_num

/- Divisibility in the product of the shifted blocks. -/

private theorem seed_dvd (b : Balance n a) : 2 ^ a + 1 ∣ 2 * n :=
  ⟨_, b.shifts.symm⟩

private theorem seed_shift_dvd (b : Balance n a) (hp : SimpleBlock n p) :
    (2 ^ a + 1) * (p + 1) ∣ 2 * n := by
  refine ⟨∏ i ∈ (bases n).erase p, (block n i + 1), ?_⟩
  rw [← b.shifts, ← Finset.mul_prod_erase (bases n) (fun i => block n i + 1) hp.1,
    hp.2, mul_assoc]

private theorem two_shifts_dvd (b : Balance n a) (hp : SimpleBlock n p) (hq : SimpleBlock n q)
    (hne : q ≠ p) : (p + 1) * (q + 1) ∣ 2 * n := by
  have hq' : q ∈ (bases n).erase p := Finset.mem_erase.mpr ⟨hne, hq.1⟩
  refine ⟨(2 ^ a + 1) * ∏ i ∈ ((bases n).erase p).erase q, (block n i + 1), ?_⟩
  rw [← b.shifts, ← Finset.mul_prod_erase (bases n) (fun i => block n i + 1) hp.1,
    ← Finset.mul_prod_erase _ (fun i => block n i + 1) hq', hp.2, hq.2]
  ac_rfl

private theorem power_le_block {k : ℕ} (b : Balance n a) (hp : Nat.Prime p)
    (hl : 3 ≤ p) (hd : p ^ k ∣ 2 * n) : p ^ k ≤ block n p := by
  have hnd : ¬ p ∣ 2 := by
    intro h
    exact (by decide : ¬ (3 : ℕ) ≤ 2) (hl.trans (Nat.le_of_dvd (by decide : 0 < 2) h))
  have hz : (2 : ℕ) ≠ 0 := by decide
  have hk : k ≤ (2 * n).factorization p :=
    (hp.pow_dvd_iff_le_factorization (mul_ne_zero hz b.pos.ne')).mp hd
  rw [Nat.factorization_mul hz b.pos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd, zero_add] at hk
  exact Nat.pow_le_pow_right hp.pos hk

private theorem no_square (b : Balance n a) (hp : SimpleBlock n p) : ¬ p ^ 2 ∣ 2 * n := by
  intro hd
  have hl := base_ge_three hp.1
  have h := power_le_block b (base_prime hp.1) hl hd
  rw [hp.2, pow_two] at h
  have hp' := base_prime hp.1
  have hlt := Nat.mul_lt_mul_of_pos_left (show 1 < p from hp'.two_le) hp'.pos
  rw [mul_one] at hlt
  exact not_lt_of_ge h hlt

private theorem no_seventeen (b : Balance n a) (h3 : SimpleBlock n 3) : ¬ SimpleBlock n 17 := by
  intro h17
  have hd := (Nat.dvd_mul_left (17 + 1) (2 ^ a + 1)).trans (seed_shift_dvd b h17)
  exact no_square b h3 ((by decide : (3 : ℕ) ^ 2 ∣ 17 + 1).trans hd)

private theorem no_other_shift (b : Balance n a) (h3 : SimpleBlock n 3) (h5 : SimpleBlock n 5)
    (hne : p ≠ 5) (hd : 3 ^ 2 ∣ (5 + 1) * (p + 1)) : ¬ SimpleBlock n p := by
  intro hp
  exact no_square b h3 (hd.trans (two_shifts_dvd b h5 hp hne))

private theorem ten_excludes_five (b : Balance n 10) : ¬ SimpleBlock n 5 := by
  intro h5
  exact no_square b h5 ((by decide : (5 : ℕ) ^ 2 ∣ 2 ^ 10 + 1).trans (seed_dvd b))

/- First comparison. The optional bases are 3 with the allowance of 9, and 5. -/

private theorem bound_at_twenty_three (b : Balance n a) (h3 : ¬ SimpleBlock n 3)
    (e : Finset ℕ) (a3 : 3 ∈ bases n → block n 3 < 23 → 3 ∈ e)
    (a5 : SimpleBlock n 5 → 5 ∈ e) :
    target a / (24 / 23) ^ (a + 1) ≤
      ∏ p ∈ insert 7 (insert 11 (insert 13 (insert 17 e))),
        max 1 (weight (24 / 23) (if p = 3 then 9 else p)) := by
  refine b.bound (L := 24 / 23) (by norm_num) _ (fun p => if p = 3 then 9 else p) ?_
  intro p hp
  by_cases hbig : 23 ≤ block n p
  · left
    exact (weight_le hp (L := 24 / 23) (by norm_num) (by decide : 0 < 23) hbig).trans
      (by norm_num [gain])
  have hu := lt_of_not_ge hbig
  rcases block_cases hp with he | hsq
  · have hs : SimpleBlock n p := ⟨hp, he⟩
    rw [he]
    rcases primes_below_twenty_three (base_prime hp) (base_ge_three hp)
      ((base_le_block hp).trans_lt hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h3 hs).elim
    · exact Or.inr ⟨by simp [a5 hs], by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inl (by norm_num [weight, gain, cost_nineteen])
  · rcases small_square hp hsq (hu.trans (by decide : 23 < 37)) with rfl | rfl
    · right
      refine ⟨by simp [a3 hp hu], ?_⟩
      exact (weight_le hp (L := 24 / 23) (by norm_num) (by decide : 0 < 9) hsq).trans
        (by norm_num [weight, gain, cost_nine])
    · exact ((by decide : ¬ (5 : ℕ) ^ 2 < 23) (hsq.trans_lt hu)).elim

private theorem three_through_eight (b : Balance n a) (hl : 6 ≤ a) (hu : a ≤ 8) :
    SimpleBlock n 3 := by
  by_contra h3
  have h := bound_at_twenty_three b h3 {3, 5} (by simp) (by simp)
  norm_num [Finset.prod_insert, max_def, weight, gain, cost_nine, cost_five, cost_seven,
    cost_eleven, cost_thirteen, cost_seventeen] at h
  interval_cases a <;> norm_num [target] at h

private theorem three_at_nine (b : Balance n 9) : SimpleBlock n 3 := by
  by_contra h3
  have hd : 3 ^ 3 ∣ 2 * n :=
    (by decide : (3 : ℕ) ^ 3 ∣ 2 ^ 9 + 1).trans (seed_dvd b)
  have h27 := power_le_block b (by norm_num : Nat.Prime 3) (by decide) hd
  have hx : ¬ block n 3 < 23 := fun h =>
    (by decide : ¬ (3 : ℕ) ^ 3 < 23) (h27.trans_lt h)
  have h := bound_at_twenty_three b h3 {5} (fun _ h => (hx h).elim) (by simp)
  norm_num [target, Finset.prod_insert, max_def, weight, gain, cost_five, cost_seven,
    cost_eleven, cost_thirteen, cost_seventeen] at h

private theorem three_at_ten (b : Balance n 10) : SimpleBlock n 3 := by
  by_contra h3
  have h := bound_at_twenty_three b h3 {3} (by simp)
    (fun h5 => (ten_excludes_five b h5).elim)
  norm_num [target, Finset.prod_insert, max_def, weight, gain, cost_nine, cost_seven,
    cost_eleven, cost_thirteen, cost_seventeen] at h

private theorem force_three (b : Balance n a) (hl : 6 ≤ a) (hu : a ≤ 10) : SimpleBlock n 3 := by
  by_cases h9 : a = 9
  · subst a
    exact three_at_nine b
  by_cases h10 : a = 10
  · subst a
    exact three_at_ten b
  exact three_through_eight b hl (by omega)

/- Second comparison. If 5 is absent or repeated we can even allow both
11 and 29. Once 5 is simple its shift excludes both of them. -/

private theorem bound_at_thirty_seven (b : Balance n a) (h3 : SimpleBlock n 3)
    (e : Finset ℕ) (u : ℕ → ℕ)
    (a3 : 3 ∈ e ∧ u 3 = 3)
    (a5 : 5 ∈ e ∧ (SimpleBlock n 5 → u 5 = 5) ∧ (¬ SimpleBlock n 5 → u 5 = 25))
    (a7 : SimpleBlock n 7 → 7 ∈ e ∧ u 7 = 7)
    (a11 : SimpleBlock n 11 → 11 ∈ e ∧ u 11 = 11)
    (a13 : SimpleBlock n 13 → 13 ∈ e ∧ u 13 = 13)
    (a29 : SimpleBlock n 29 → 29 ∈ e ∧ u 29 = 29) :
    target a / (38 / 37) ^ (a + 1) ≤ ∏ p ∈ e, max 1 (weight (38 / 37) (u p)) := by
  refine b.bound (L := 38 / 37) (by norm_num) e u ?_
  intro p hp
  by_cases hbig : 37 ≤ block n p
  · left
    exact (weight_le hp (L := 38 / 37) (by norm_num) (by decide : 0 < 37) hbig).trans
      (by norm_num [gain])
  have hu := lt_of_not_ge hbig
  rcases block_cases hp with he | hsq
  · have hs : SimpleBlock n p := ⟨hp, he⟩
    rw [he]
    suffices weight (38 / 37) p ≤ 1 ∨ p ∈ e ∧ u p = p by
      rcases this with h | ⟨hm, hu'⟩
      · exact Or.inl h
      · exact Or.inr ⟨hm, by rw [hu']⟩
    by_cases h23 : p < 23
    · rcases primes_below_twenty_three (base_prime hp) (base_ge_three hp) h23 with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr a3
      · exact Or.inr ⟨a5.1, a5.2.1 hs⟩
      · exact Or.inr (a7 hs)
      · exact Or.inr (a11 hs)
      · exact Or.inr (a13 hs)
      · exact (no_seventeen b h3 hs).elim
      · exact Or.inl (by norm_num [weight, gain, cost_nineteen])
    · rcases primes_from_twenty_three (base_prime hp) (le_of_not_gt h23)
        ((base_le_block hp).trans_lt hu) with rfl | rfl | rfl
      · exact Or.inl (by norm_num [weight, gain, cost_twenty_three])
      · exact Or.inr (a29 hs)
      · exact Or.inl (by norm_num [weight, gain, cost_thirty_one])
  · rcases small_square hp hsq hu with rfl | rfl
    · rw [h3.2] at hsq
      norm_num at hsq
    · have hn5 : ¬ SimpleBlock n 5 := by
        intro h5
        rw [h5.2] at hsq
        norm_num at hsq
      right
      refine ⟨a5.1, ?_⟩
      rw [a5.2.2 hn5]
      exact (weight_le hp (L := 38 / 37) (by norm_num) (by decide : 0 < 25) hsq).trans
        (by norm_num [weight, gain, cost_twenty_five])

private theorem force_five (b : Balance n a) (hl : 6 ≤ a) (hu : a ≤ 10)
    (h3 : SimpleBlock n 3) : SimpleBlock n 5 := by
  by_contra h5
  have h := bound_at_thirty_seven b h3 {3, 5, 7, 11, 13, 29}
    (fun p => if p = 5 then 25 else p)
    (by simp) (by simp [h5]) (by simp) (by simp) (by simp) (by simp)
  norm_num [Finset.prod_insert, max_def, weight, gain, cost_three, cost_twenty_five,
    cost_seven, cost_eleven, cost_thirteen, cost_twenty_nine] at h
  interval_cases a <;> norm_num [target] at h

private theorem remaining_valuations (b : Balance n a) (hl : 6 ≤ a) (hu : a ≤ 10)
    (h3 : SimpleBlock n 3) (h5 : SimpleBlock n 5) : a = 6 ∨ a = 8 := by
  have h7 : a ≠ 7 := by
    rintro rfl
    exact no_square b h3 ((by decide : (3 : ℕ) ^ 2 ∣ (2 ^ 7 + 1) * (5 + 1)).trans
      (seed_shift_dvd b h5))
  have h9 : a ≠ 9 := by
    rintro rfl
    exact no_square b h3 ((by decide : (3 : ℕ) ^ 2 ∣ 2 ^ 9 + 1).trans (seed_dvd b))
  have h10 : a ≠ 10 := by
    rintro rfl
    exact ten_excludes_five b h5
  omega

private theorem force_seven_thirteen (b : Balance n a) (ha : a = 6 ∨ a = 8)
    (h3 : SimpleBlock n 3) (h5 : SimpleBlock n 5) : SimpleBlock n 7 ∧ SimpleBlock n 13 := by
  have h11 := no_other_shift (p := 11) b h3 h5 (by decide) (by decide)
  have h29 := no_other_shift (p := 29) b h3 h5 (by decide) (by decide)
  constructor
  · by_contra h7
    have h := bound_at_thirty_seven b h3 {3, 5, 13} id
      (by simp) (by simp [h5]) (by simp [h7]) (by simp [h11]) (by simp) (by simp [h29])
    norm_num [Finset.prod_insert, max_def, weight, gain, cost_three, cost_five, cost_thirteen] at h
    rcases ha with rfl | rfl <;> norm_num [target] at h
  · by_contra h13
    have h := bound_at_thirty_seven b h3 {3, 5, 7} id
      (by simp) (by simp [h5]) (by simp) (by simp [h11]) (by simp [h13]) (by simp [h29])
    norm_num [Finset.prod_insert, max_def, weight, gain, cost_three, cost_five, cost_seven] at h
    rcases ha with rfl | rfl <;> norm_num [target] at h

/- The four forced blocks use exactly seven units of cost. -/

private def fourBases : Finset ℕ := {3, 5, 7, 13}

private def remainingBases (n : ℕ) : Finset ℕ := bases n \ fourBases

private theorem four_subset (h : ∀ p ∈ fourBases, SimpleBlock n p) : fourBases ⊆ bases n :=
  fun p hp => (h p hp).1

private theorem remaining_card (b : Balance n a) (h : ∀ p ∈ fourBases, SimpleBlock n p) :
    (remainingBases n).card + 7 ≤ a + 1 := by
  have hcost : (∑ p ∈ fourBases, cost (block n p)) = 7 := by
    calc
      _ = ∑ p ∈ fourBases, cost p :=
        Finset.sum_congr rfl fun p hp => congrArg cost (h p hp).2
      _ = 7 := by
        norm_num [fourBases, Finset.sum_insert, cost_three, cost_five, cost_seven, cost_thirteen]
  have hcard : (remainingBases n).card ≤ ∑ p ∈ remainingBases n, cost (block n p) := by
    calc
      _ = ∑ _p ∈ remainingBases n, 1 := by simp
      _ ≤ ∑ p ∈ remainingBases n, cost (block n p) := by
        refine Finset.sum_le_sum ?_
        intro p hp
        exact cost_pos (Finset.mem_sdiff.mp hp).1
  calc
    (remainingBases n).card + 7 ≤ (∑ p ∈ remainingBases n, cost (block n p)) + 7 :=
      Nat.add_le_add_right hcard _
    _ = (∑ p ∈ remainingBases n, cost (block n p)) +
        ∑ p ∈ fourBases, cost (block n p) := by rw [hcost]
    _ = ∑ p ∈ bases n, cost (block n p) := by
      rw [remainingBases, Finset.sum_sdiff (four_subset h)]
    _ = a + 1 := b.costs

private theorem classify_six (b : Balance n 6) (h : ∀ p ∈ fourBases, SimpleBlock n p) :
    n = 87360 := by
  have hc := remaining_card b h
  have hzero : (remainingBases n).card = 0 := by omega
  have hempty := Finset.card_eq_zero.mp hzero
  have hprod : (∏ p ∈ fourBases, block n p) = ∏ p ∈ fourBases, p :=
    Finset.prod_congr rfl fun p hp => (h p hp).2
  calc
    n = 2 ^ 6 * (∏ p ∈ bases n, block n p) := b.blocks.symm
    _ = 2 ^ 6 * ((∏ p ∈ remainingBases n, block n p) * ∏ p ∈ fourBases, block n p) := by
      rw [remainingBases, Finset.prod_sdiff (four_subset h)]
    _ = 87360 := by
      rw [hempty, hprod]
      norm_num [fourBases, Finset.prod_insert]

private theorem remaining_gain (b : Balance n 8) (h : ∀ p ∈ fourBases, SimpleBlock n p) :
    (∏ p ∈ remainingBases n, gain (block n p)) = 260 / 257 := by
  have hgain : (∏ p ∈ fourBases, gain (block n p)) = 128 / 65 := by
    calc
      _ = ∏ p ∈ fourBases, gain p :=
        Finset.prod_congr rfl fun p hp => congrArg gain (h p hp).2
      _ = 128 / 65 := by norm_num [fourBases, Finset.prod_insert, gain]
  have he := b.gains
  rw [← Finset.prod_sdiff (four_subset h), hgain] at he
  calc
    _ = target 8 / (128 / 65) := by
      unfold remainingBases
      exact (eq_div_iff (by norm_num : (128 / 65 : ℚ) ≠ 0)).mpr he
    _ = 260 / 257 := by norm_num [target]

/-- The prime 257 divides the seed. Its own shift would use a second factor of 3. -/
private theorem forced_large_block (b : Balance n 8) (h3 : SimpleBlock n 3) (h5 : SimpleBlock n 5) :
    257 ∈ remainingBases n ∧ 257 ^ 2 ≤ block n 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have hd : 257 ∣ 2 * n := (by decide : (257 : ℕ) ∣ 2 ^ 8 + 1).trans (seed_dvd b)
  have hn : 257 ∣ n := (hp.dvd_mul.mp hd).resolve_left (by decide)
  have hm : 257 ∈ bases n := Finset.mem_erase.mpr
    ⟨by decide, Nat.mem_primeFactors.mpr ⟨hp, hn, b.pos.ne'⟩⟩
  have hns := no_other_shift (p := 257) b h3 h5 (by decide) (by decide)
  exact ⟨Finset.mem_sdiff.mpr ⟨hm, by norm_num [fourBases]⟩,
    (block_cases hm).resolve_left (fun he => hns ⟨hm, he⟩)⟩

private theorem gain_gap {x y : ℕ} (hx : 257 ^ 2 ≤ x) (hy : 0 < y) :
    gain x * gain y ≠ 260 / 257 := by
  have lx := one_le_gain ((by decide : 0 < (257 : ℕ) ^ 2).trans_le hx)
  have ux := gain_anti (by decide : 0 < (257 : ℕ) ^ 2) hx
  intro he
  rcases le_or_gt y 85 with h | h
  · have hlt : (260 / 257 : ℚ) < gain x * gain y := by
      calc
        (260 / 257 : ℚ) < 1 * gain 85 := by norm_num [gain]
        _ ≤ gain x * gain y :=
          mul_le_mul lx (gain_anti hy h) (by norm_num [gain]) (zero_le_one.trans lx)
    exact hlt.ne he.symm
  · have hlt : gain x * gain y < 260 / 257 := by
      calc
        gain x * gain y ≤ gain (257 ^ 2) * gain 86 :=
          mul_le_mul ux (gain_anti (by decide : 0 < 86) h)
            (zero_le_one.trans (one_le_gain hy)) (by norm_num [gain])
        _ < 260 / 257 := by norm_num [gain]
    exact hlt.ne he

private theorem exclude_eight (b : Balance n 8) (h : ∀ p ∈ fourBases, SimpleBlock n p) :
    False := by
  obtain ⟨hm, hx⟩ := forced_large_block b (h 3 (by simp [fourBases])) (h 5 (by simp [fourBases]))
  have hc := remaining_card b h
  have hsize : ((remainingBases n).erase 257).card = 0 ∨
      ((remainingBases n).erase 257).card = 1 := by
    rw [Finset.card_erase_of_mem hm]
    omega
  have he := remaining_gain b h
  rw [← Finset.mul_prod_erase (remainingBases n) (fun p => gain (block n p)) hm] at he
  rcases hsize with hzero | hone
  · rw [Finset.card_eq_zero.mp hzero, Finset.prod_empty, mul_one] at he
    have hlt : gain (block n 257) < 260 / 257 :=
      (gain_anti (by decide : 0 < (257 : ℕ) ^ 2) hx).trans_lt (by norm_num [gain])
    exact hlt.ne he
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hone
    have hp' : p ∈ (remainingBases n).erase 257 := by simp [hp]
    have hbase : p ∈ bases n := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hp').2).1
    have hy : 0 < block n p := (base_prime hbase).pos.trans_le (base_le_block hbase)
    rw [hp, Finset.prod_singleton] at he
    exact gain_gap hx hy he

private theorem classify_middle (b : Balance n a) (hl : 6 ≤ a) (hu : a ≤ 10) :
    n = 87360 := by
  have h3 := force_three b hl hu
  have h5 := force_five b hl hu h3
  have ha := remaining_valuations b hl hu h3 h5
  obtain ⟨h7, h13⟩ := force_seven_thirteen b ha h3 h5
  have h : ∀ p ∈ fourBases, SimpleBlock n p := by
    intro p hp
    simp only [fourBases, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  rcases ha with rfl | rfl
  · exact classify_six b h
  · exact (exclude_eight b h).elim

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R50_H2_R1.H2 := by
  intro n hn hl hu
  exact classify_middle (balance_of_perfect hn (by omega)) hl hu
