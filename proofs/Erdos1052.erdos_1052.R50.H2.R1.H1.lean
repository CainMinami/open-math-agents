import OMAReductions.R_Erdos1052_erdos_1052_R50_H2_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Exclusion of the valuations three, four and five

At L = 18/17 the three allowances have total cost four. Writing a = 3 + t
keeps the exponent t nonnegative throughout the final comparison.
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

section

open Classical

private theorem primes_below_seventeen {p : ℕ} (hp : Nat.Prime p)
    (hl : 3 ≤ p) (hu : p < 17) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  interval_cases p <;> norm_num at hp
  all_goals norm_num

private theorem low_weight {n : ℕ} (p : ℕ) (hp : p ∈ bases n) :
    weight (18 / 17) (block n p) ≤ 1 ∨
      p ∈ ({3, 5, 13} : Finset ℕ) ∧ weight (18 / 17) (block n p) ≤ weight (18 / 17) p := by
  by_cases hbig : 17 ≤ block n p
  · left
    exact (weight_le hp (L := 18 / 17) (by norm_num) (by decide : 0 < 17) hbig).trans
      (by norm_num [gain])
  have hq := lt_of_not_ge hbig
  have hsmall := primes_below_seventeen (base_prime hp) (base_ge_three hp)
    ((base_le_block hp).trans_lt hq)
  rcases block_cases hp with he | hsq
  · rw [he]
    rcases hsmall with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by simp, le_rfl⟩
    · exact Or.inr ⟨by simp, le_rfl⟩
    · exact Or.inl (by norm_num [weight, gain, cost_seven])
    · exact Or.inl (by norm_num [weight, gain, cost_eleven])
    · exact Or.inr ⟨by simp, le_rfl⟩
  · have hlt := hsq.trans_lt hq
    rcases hsmall with rfl | rfl | rfl | rfl | rfl <;> norm_num at hlt
    -- A higher power of three uses at most the allowance for three.
    right
    refine ⟨by simp, ?_⟩
    exact (weight_le hp (L := 18 / 17) (by norm_num) (by decide : 0 < 9) hsq).trans
      (by norm_num [gain, weight, cost_three])

private theorem low_bound {n t : ℕ} (b : Balance n (3 + t)) :
    target (3 + t) ≤ (112 / 65 : ℚ) * (18 / 17) ^ t := by
  have h := b.bound (L := 18 / 17) (by norm_num) {3, 5, 13} id (low_weight (n := n))
  have he : (∏ p ∈ ({3, 5, 13} : Finset ℕ), max 1 (weight (18 / 17) (id p))) =
      (112 / 65 : ℚ) / (18 / 17) ^ 4 := by
    norm_num [Finset.prod_insert, max_def, weight, gain, cost_three, cost_five, cost_thirteen]
  have hpos : 0 < (18 / 17 : ℚ) ^ (3 + t + 1) := by positivity
  have hnz : (18 / 17 : ℚ) ^ 4 ≠ 0 := by norm_num
  rw [he, div_le_iff₀ hpos, show 3 + t + 1 = 4 + t by omega,
    pow_add (18 / 17 : ℚ) 4 t, ← mul_assoc, div_mul_cancel₀ _ hnz] at h
  exact h

private theorem exclude_low {n a : ℕ} (b : Balance n a) (hl : 3 ≤ a) (hu : a ≤ 5) : False := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
  have ht : t ≤ 2 := by omega
  have h := low_bound b
  interval_cases t <;> norm_num [target] at h

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R50_H2_R1.H1 := by
  intro n hn hl hu
  exact exclude_low (balance_of_perfect hn (by omega)) hl hu
