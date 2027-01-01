import OMAStatements.S_oeis_a298943

-- Reduction oeis-a298943.R1 of A298943: Lower of two consecutive Mersenne prime exponents with record first difference.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298943_R1

open scoped Classical

/-- Count odd primes p below 2^n that do not occur as the order of 2 modulo
any of the indicated primes q below 2^(p/3). The lower bound allows a fixed
additive loss. Survivors can be composite at the level of 2^p - 1, as for p = 11. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 * n ≤
    ((Finset.range (2 ^ n)).filter fun p : ℕ =>
        p.Prime ∧ 3 ≤ p ∧
          ∀ q : ℕ, q.Prime → 2 * p ∣ q - 1 → (q % 8 = 1 ∨ q % 8 = 7) →
            q ^ 3 < 2 ^ p → orderOf (2 : ZMod q) ≠ p).card + C

/-- The count of balanced products one below a power of two falls arbitrarily
far below 2n along a subsequence. Sieve the cofactor only up to the fourth root
of the product. For example, p = 29 is counted via 1103 * (233 * 2089). -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ n : ℕ,
    ((Finset.range (2 ^ n)).filter fun p : ℕ =>
        p.Prime ∧ 3 ≤ p ∧
          ∃ q r : ℕ, q.Prime ∧ q ≤ r ∧ r < q ^ 2 ∧
            q * r + 1 = 2 ^ p ∧ 2 ^ p ≤ r.minFac ^ 4).card + K ≤ 2 * n

-- A composite with all prime factors above its cube root has exactly two.
lemma rough_prime_or_pair {m : ℕ} (hm : 1 < m) (h : m < m.minFac ^ 3) :
    m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧ r < q ^ 2 ∧ m = q * r := by
  by_cases hp : m.Prime
  · exact Or.inl hp
  right
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨r, hr⟩ : q ∣ m := Nat.minFac_dvd m
  have hr2 : 1 < r := by
    rcases r with _ | _ | s
    · simp at hr
      omega
    · simp at hr
      exact (hp (hr.symm ▸ hq)).elim
    · omega
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hr2 ⟨q, hr.trans (Nat.mul_comm _ _)⟩
  have hlt : r < q ^ 2 := by
    have h1 : q * r < q * q ^ 2 := by rw [← hr, ← pow_succ']; exact h
    exact (Nat.mul_lt_mul_left hq.pos).mp h1
  refine ⟨q, r, hq, ?_, hqr, hlt, hr⟩
  by_contra hnp
  have hd : r.minFac ∣ m := dvd_trans (Nat.minFac_dvd r) ⟨q, hr.trans (Nat.mul_comm _ _)⟩
  have hmq : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).one_lt hd
  have hmin := Nat.minFac_sq_le_self (by omega : 0 < r) hnp
  exact (not_le.mpr hlt) ((Nat.pow_le_pow_left hmq 2).trans hmin)

-- For an odd prime exponent the order, progression and residue restrictions
-- together show why the lower estimate can ignore all other moduli.
lemma divisor_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) :
    orderOf (2 : ZMod q) = p := by
  have h1 : (2 : ZMod q) ^ p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr h1) with h | h
  · have h2 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
    have : Fact q.Prime := ⟨hq⟩
    have : (1 : ZMod q) = 0 := by
      calc
        (1 : ZMod q) = 2 - 1 := by ring
        _ = 0 := by rw [h2, sub_self]
    exact (one_ne_zero this).elim
  · exact h

lemma divisor_form {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) : ∃ k : ℕ, 0 < k ∧ q = 2 * p * k + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have ho := divisor_order hp hq hd
  have hz : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, orderOf_zero] at ho
    omega
  have hpd : p ∣ q - 1 := by
    rw [← ho]
    exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hz)
  have hq3 : 2 < q := by
    have := Nat.le_of_dvd (by have := hq.two_le; omega) hpd
    omega
  have h2d : 2 ∣ q - 1 := by
    have := hq.eq_two_or_odd.resolve_left (by omega)
    omega
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  obtain ⟨k, hk⟩ := hc.mul_dvd_of_dvd_of_dvd h2d hpd
  refine ⟨k, ?_, by omega⟩
  by_contra! hk'
  have : k = 0 := by omega
  rw [this, mul_zero] at hk
  omega

lemma divisor_residue {p q : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hq : q.Prime) (hd : q ∣ 2 ^ p - 1) : q % 8 = 1 ∨ q % 8 = 7 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, hk, hkq⟩ := divisor_form hp hp3 hq hd
  have hq2 : q ≠ 2 := by nlinarith
  apply (ZMod.exists_sq_eq_two_iff hq2).mp
  have hpow : (2 : ZMod q) ^ p = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq (divisor_order hp hq hd))
  refine ⟨(2 : ZMod q) ^ ((p + 1) / 2), ?_⟩
  have he : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by
    have := hp.eq_two_or_odd
    omega
  rw [← pow_add, he, pow_succ, hpow, one_mul]

-- Every composite survivor contributes to the upper count. The converse is
-- unnecessary, since the cofactor in the upper count can itself be composite.
lemma classify {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs : ∀ q : ℕ, q.Prime → 2 * p ∣ q - 1 → (q % 8 = 1 ∨ q % 8 = 7) →
            q ^ 3 < 2 ^ p → orderOf (2 : ZMod q) ≠ p) :
    (2 ^ p - 1 : ℕ).Prime ∨ ∃ q r : ℕ, q.Prime ∧ q ≤ r ∧ r < q ^ 2 ∧
            q * r + 1 = 2 ^ p ∧ 2 ^ p ≤ r.minFac ^ 4 := by
  have hm : 1 < 2 ^ p - 1 := one_lt_mersenne.mpr hp.one_lt
  have iden : 2 ^ p - 1 + 1 = (2 : ℕ) ^ p := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  let d : ℕ := (2 ^ p - 1 : ℕ).minFac
  have hd : d.Prime := Nat.minFac_prime (by omega)
  have hdvd : d ∣ 2 ^ p - 1 := Nat.minFac_dvd _
  have hsift : 2 ^ p - 1 < d ^ 3 := by
    by_contra! hsmall
    obtain ⟨k, hk, he⟩ := divisor_form hp hp3 hd hdvd
    have hk' : 2 * p ∣ d - 1 := ⟨k, by omega⟩
    exact hs d hd hk' (divisor_residue hp hp3 hd hdvd)
      (by omega) (divisor_order hp hd hdvd)
  rcases rough_prime_or_pair hm hsift with h | ⟨q, r, hq, hr, hqr, hlt, he⟩
  · exact Or.inl h
  right
  refine ⟨q, r, hq, hqr, hlt, by omega, ?_⟩
  have h1 : q * r < r ^ 3 :=
    calc q * r ≤ r * r := Nat.mul_le_mul_right _ hqr
         _ = r ^ 2 := (sq r).symm
         _ < r ^ 3 := Nat.pow_lt_pow_right hr.one_lt (by decide)
  have h2 : r ^ 3 < r ^ 4 := Nat.pow_lt_pow_right hr.one_lt (by decide)
  rw [hr.minFac_eq]
  omega

-- Choose a deficit larger than the fixed loss plus the entire initial segment.
lemma unbounded_exp (h₁ : H1) (h₂ : H2) : Set.Infinite {p : ℕ | (2 ^ p - 1 : ℕ).Prime} := by
  obtain ⟨C, lower⟩ := h₁
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  obtain ⟨n, upper⟩ := h₂ (C + a + 2)
  specialize lower n
  let U := (Finset.range (2 ^ n)).filter fun p : ℕ =>
        p.Prime ∧ 3 ≤ p ∧
          ∀ q : ℕ, q.Prime → 2 * p ∣ q - 1 → (q % 8 = 1 ∨ q % 8 = 7) →
            q ^ 3 < 2 ^ p → orderOf (2 : ZMod q) ≠ p
  let V := (Finset.range (2 ^ n)).filter fun p : ℕ =>
        p.Prime ∧ 3 ≤ p ∧
          ∃ q r : ℕ, q.Prime ∧ q ≤ r ∧ r < q ^ 2 ∧
            q * r + 1 = 2 ^ p ∧ 2 ^ p ≤ r.minFac ^ 4
  change 2 * n ≤ U.card + C at lower
  change V.card + (C + a + 2) ≤ 2 * n at upper
  by_contra h
  have sub : U ⊆ V ∪ Finset.range (a + 1) := by
    intro p hp
    obtain ⟨hpn, hpr, hp3, hs⟩ := Finset.mem_filter.mp hp
    rcases classify hpr hp3 hs with hprime | hprod
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_range.mpr
      by_contra! hle
      exact h ⟨p, hprime, hle⟩
    · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hpn, hpr, hp3, hprod⟩))
  have card := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at card
  omega

open OMA.S_oeis_a298943

-- The factorial block argument follows @perturbedmuffin's observation on A298943.
lemma prime_exp {p : ℕ} (hp : IsMersenneExp p) : p.Prime :=
  Nat.Prime.of_mersenne hp

lemma gap_block (a r : ℕ) (h : (a + 1).factorial + 1 < r)
    (h' : r ≤ (a + 1).factorial + 1 + a) : ¬ IsMersenneExp r := by
  intro hr
  let d := r - (a + 1).factorial
  have lo : 2 ≤ d := by unfold d; omega
  have hi : d ≤ a + 1 := by unfold d; omega
  have hd : d ∣ r := by
    have he : r = (a + 1).factorial + d := by unfold d; omega
    conv_rhs => rw [he]
    exact dvd_add (Nat.dvd_factorial (by omega) hi) (dvd_refl d)
  have hlt : d < r := by
    have := Nat.factorial_pos (a + 1)
    unfold d
    omega
  rcases (Nat.dvd_prime (prime_exp hr)).mp hd with he | he <;> omega

lemma long_gap (hE : Set.Infinite {p | IsMersenneExp p}) (a : ℕ) :
    ∃ p q, IsConsecMersenneExp p q ∧ a < q - p := by
  classical
  let t := (a + 1).factorial + 1
  have ht : 2 ≤ t := Nat.succ_le_succ (Nat.factorial_pos _)
  have h2 : IsMersenneExp 2 := by unfold IsMersenneExp; decide
  let p := Nat.findGreatest IsMersenneExp t
  have hp : IsMersenneExp p := Nat.findGreatest_spec ht h2
  have hp' : p ≤ t := Nat.findGreatest_le t
  have hex : ∃ q, IsMersenneExp q ∧ t < q := hE.exists_gt t
  let q := Nat.find hex
  obtain ⟨hq, hq'⟩ : IsMersenneExp q ∧ t < q := Nat.find_spec hex
  have hfar : t + a < q := by
    by_contra! h
    exact gap_block a q hq' h hq
  refine ⟨p, q, ⟨hp, hq, by omega, ?_⟩, by omega⟩
  intro r hpr hrq hr
  rcases le_or_gt r t with hrt | hrt
  · exact Nat.findGreatest_is_greatest hpr hrt hr
  · exact Nat.find_min hex hrq ⟨hr, hrt⟩

-- Take the first gap exceeding a given exponent a. If its lower endpoint
-- were below a, the pair would have a strictly between its endpoints.
lemma record_ge (hE : Set.Infinite {p | IsMersenneExp p})
    {a : ℕ} (ha : IsMersenneExp a) : ∃ p ∈ S, a ≤ p := by
  classical
  have hex := long_gap hE a
  let p := Nat.find hex
  obtain ⟨q, hc, hbig⟩ : ∃ q, IsConsecMersenneExp p q ∧ a < q - p := Nat.find_spec hex
  refine ⟨p, ⟨q, hc, ?_⟩, ?_⟩
  · intro r s hr hrs
    by_contra! h
    exact Nat.find_min hex hr ⟨s, hrs, lt_of_lt_of_le hbig h⟩
  · by_contra! h
    exact hc.2.2.2 a h (by omega) ha

lemma records_iff : Set.Infinite S ↔ Set.Infinite {p | IsMersenneExp p} := by
  constructor
  · intro hS
    apply hS.mono
    rintro p ⟨q, hc, _⟩
    exact hc.1
  · intro hE
    apply Set.infinite_iff_exists_gt.mpr
    intro n
    obtain ⟨a, ha, hna⟩ := hE.exists_gt n
    obtain ⟨p, hp, hap⟩ := record_ge hE ha
    exact ⟨p, hp, hna.trans_le hap⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298943.main := by
  intro lower upper
  exact records_iff.mpr (unbounded_exp lower upper)

end OMA.R_oeis_a298943_R1
