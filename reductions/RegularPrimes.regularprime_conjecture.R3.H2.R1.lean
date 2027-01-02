import OMAReductions.R_RegularPrimes_regularprime_conjecture_R3

-- Reduction RegularPrimes.regularprime_conjecture.R3.H2.R1 of step RegularPrimes.regularprime_conjecture.R3.H2
-- Credit: @kumagi

/-!
# Regular primes via a truncated power-sum moment

The power-sum criterion was also noted by @Loungeless on the parent problem.
We derive it by valuation bounds and discard the low indices with an explicit cost.
-/
namespace OMA.R_RegularPrimes_regularprime_conjecture_R3_H2_R1

open Finset Filter

lemma smallUnit {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (hlt : n < p) :
    Rat.padicValuation p (n : ℚ) = 1 := by
  rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
    Int.natCast_dvd_natCast]
  exact Nat.not_dvd_of_pos_of_lt hn hlt

lemma pIntNat {p : ℕ} [Fact p.Prime] (n : ℕ) :
    Rat.padicValuation p (n : ℚ) ≤ 1 := by
  rw [← Int.cast_natCast, Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p n

lemma pIntMul {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : Rat.padicValuation p a ≤ 1) (hb : Rat.padicValuation p b ≤ 1) :
    Rat.padicValuation p (a*b) ≤ 1 :=
  ((Rat.padicValuation p).map_mul a b).trans_le (mul_le_one' ha hb)

lemma pIntBern {p k : ℕ} [Fact p.Prime] (hk : k+1 < p) :
    Rat.padicValuation p (bernoulli k) ≤ 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k = 0
    · simp [h]
    have he := sum_bernoulli (k+1)
    rw [if_neg (by omega), sum_range_succ, Nat.choose_succ_self_right,
      add_eq_zero_iff_eq_neg] at he
    have hsum : Rat.padicValuation p
        (∑ i ∈ range k, ((k+1).choose i : ℚ) * bernoulli i) ≤ 1 := by
      refine (Rat.padicValuation p).map_sum_le (fun i hi => ?_)
      have hi' := mem_range.mp hi
      exact pIntMul (pIntNat _) (ih i hi' (by omega))
    rw [he, Valuation.map_neg, map_mul, smallUnit (Nat.succ_pos k) hk, one_mul] at hsum
    exact hsum

lemma faulhaberError {p k : ℕ} [Fact p.Prime] (hk : k+1 < p) :
    ∃ R : ℚ, Rat.padicValuation p R ≤ 1 ∧
      ((∑ a ∈ range p, a^k : ℕ) : ℚ) / p = bernoulli k + p * R := by
  let f (i : ℕ) := bernoulli i * ((k+1).choose i : ℚ) *
    (p : ℚ) ^ (k - i - 1) / ((k+1 : ℕ) : ℚ)
  refine ⟨∑ i ∈ range k, f i, ?_, ?_⟩
  · refine (Rat.padicValuation p).map_sum_le (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold f
    rw [map_div₀, smallUnit (Nat.succ_pos k) hk, div_one]
    exact pIntMul (pIntMul (pIntBern (by omega)) (pIntNat _))
      (by exact_mod_cast pIntNat (p := p) (p ^ (k-i-1)))
  · have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [Nat.cast_sum]
    simp only [Nat.cast_pow]
    rw [sum_range_pow, sum_range_succ, Nat.choose_succ_self_right, add_div, add_comm,
      Finset.sum_div, Finset.mul_sum]
    congr 1
    · rw [show k + 1 - k = 1 by omega, pow_one, Nat.cast_add, Nat.cast_one]
      field_simp
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      unfold f
      rw [show k+1-i = k-i-1+2 by omega, pow_add, Nat.cast_add, Nat.cast_one]
      field_simp

lemma pSmall {p : ℕ} [Fact p.Prime] : Rat.padicValuation p p < 1 := by
  rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff]

lemma numeratorTest {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : Rat.padicValuation p x ≤ 1) :
    Rat.padicValuation p x < 1 ↔ (p : ℤ) ∣ x.num := by
  have hden := Rat.padicValuation_le_one_iff.mp hx
  rw [← Int.natCast_dvd_natCast, ← Int.padicValuation_eq_one_iff] at hden
  nth_rw 1 [← x.num_div_den, map_div₀, ← Int.cast_natCast, Rat.padicValuation_cast,
    Rat.padicValuation_cast, hden, div_one, Int.padicValuation_lt_one_iff]

lemma quotientTest {p s : ℕ} [Fact p.Prime] (hs : Rat.padicValuation p ((s : ℚ) / p) ≤ 1) :
    Rat.padicValuation p ((s : ℚ) / p) < 1 ↔ p^2 ∣ s := by
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hd : p ∣ s := by
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero (Rat.padicValuation p)).mpr hp))] at hs
    have h := lt_of_le_of_lt hs (pSmall (p := p))
    rwa [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_lt_one_iff,
      Int.natCast_dvd_natCast] at h
  obtain ⟨d, rfl⟩ := hd
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp, ← Int.cast_natCast,
    Rat.padicValuation_cast, Int.padicValuation_lt_one_iff, Int.natCast_dvd_natCast,
    sq, mul_dvd_mul_iff_left (Fact.out : p.Prime).ne_zero]

/-- The exact test is valid for the whole range, including the top index p-3. -/
lemma powerTest {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ p - 3) :
    (p : ℤ) ∣ (bernoulli' k).num ↔ p^2 ∣ ∑ a ∈ range p, a^k := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : k+1 < p := by omega
  obtain ⟨R, hR, he⟩ := faulhaberError hr
  have hs : Rat.padicValuation p ((p : ℚ)*R) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hR) pSmall
  have hb := pIntBern hr
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega : k ≠ 1), ← numeratorTest hb,
    ← quotientTest (p := p) (by rw [he]; exact (Rat.padicValuation p).map_add_le hb hs.le), he]
  constructor
  · exact fun h => (Rat.padicValuation p).map_add_lt h hs
  · intro h
    simpa using (Rat.padicValuation p).map_sub_lt h hs

/-- A coarse classical numerator bound. Only the even nonzero indices are needed. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → Even k →
    0 < (bernoulli' k).num.natAbs ∧ (bernoulli' k).num.natAbs ≤ (k+1)^(2*k)

/-- Truncated first moment of exceptional power sums on (t,t⁴].
All exponents up to t are omitted. No Bernoulli or regularity test occurs here. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < t ∧
    let P := (Ioc t (t^4)).filter Nat.Prime
    2*t^2 + (∑ p ∈ P, ((Ioc t (p-3)).filter (fun k =>
      Even k ∧ p^2 ∣ ∑ a ∈ range p, a^k)).card) < P.card

lemma fewDivisors {t m e : ℕ} (ht : 1 ≤ t) (hm : 0 < m) (he : m ≤ (t+1)^e)
    (P : Finset ℕ) (hP : ∀ p ∈ P, t < p ∧ p.Prime ∧ p ∣ m) :
    P.card ≤ e := by
  have hd : (∏ p ∈ P, p) ∣ m :=
    prod_primes_dvd m (fun p hp => (hP p hp).2.1.prime) (fun p hp => (hP p hp).2.2)
  have hh : (t+1)^P.card ≤ m := by
    calc
      _ = ∏ _p ∈ P, (t+1) := (prod_const _).symm
      _ ≤ ∏ p ∈ P, p := prod_le_prod' (fun p hp => (hP p hp).1)
      _ ≤ m := Nat.le_of_dvd hm hd
  exact (pow_le_pow_iff_right₀ (by omega : 1 < t+1)).mp (hh.trans he)

lemma lowCount (h : H1) {t : ℕ} (ht : 1 ≤ t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, t < p ∧ p.Prime) :
    (((Icc 2 t).filter Even).biUnion (fun k => P.filter
      (fun p : ℕ => (p : ℤ) ∣ (bernoulli' k).num))).card ≤
      2*t^2 := by
  let K := (Icc 2 t).filter Even
  let F (k : ℕ) := P.filter (fun p : ℕ => (p : ℤ) ∣ (bernoulli' k).num)
  have hk : K.card ≤ t := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    omega
  have hf : ∀ k ∈ K, (F k).card ≤ 2*t := by
    intro k hmem
    obtain ⟨hkt, hev⟩ := mem_filter.mp hmem
    obtain ⟨hl, hu⟩ := mem_Icc.mp hkt
    obtain ⟨hne, hsize⟩ := h k hl hev
    have hb : (bernoulli' k).num.natAbs ≤ (t+1)^(2*t) := hsize.trans (by gcongr; omega)
    apply fewDivisors ht hne hb
    intro p hp
    obtain ⟨hpP, hdiv⟩ := mem_filter.mp hp
    exact ⟨(hP p hpP).1, (hP p hpP).2, Int.natCast_dvd.mp hdiv⟩
  have hc := card_biUnion_le_card_mul K F (2*t) hf
  exact hc.trans (calc
    K.card * (2*t) ≤ t * (2*t) := Nat.mul_le_mul_right _ hk
    _ = _ := by ring)

lemma countPositive {P : Finset ℕ} (f : ℕ → ℕ) :
    (P.filter (fun p => 0 < f p)).card ≤ ∑ p ∈ P, f p := by
  calc
    _ = ∑ _p ∈ P.filter (fun p => 0 < f p), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => 0 < f p), f p :=
      sum_le_sum (fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

lemma findPrime (h : H1) {t : ℕ} (ht : 1 ≤ t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, t < p ∧ p.Prime)
    (hm : 2*t^2 + (∑ p ∈ P, ((Ioc t (p-3)).filter (fun k =>
      Even k ∧ p^2 ∣ ∑ a ∈ range p, a^k)).card) < P.card) :
    ∃ p ∈ P, ∀ k ∈ Icc 2 (p-3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num := by
  let f (p : ℕ) := ((Ioc t (p-3)).filter (fun k =>
    Even k ∧ p^2 ∣ ∑ a ∈ range p, a^k)).card
  let L := ((Icc 2 t).filter Even).biUnion (fun k => P.filter
    (fun p : ℕ => (p : ℤ) ∣ (bernoulli' k).num))
  let U := P.filter (fun p => 0 < f p)
  have hlt : (L ∪ U).card < P.card :=
    lt_of_le_of_lt ((card_union_le L U).trans
      (Nat.add_le_add (lowCount h ht P hP) (countPositive f))) hm
  obtain ⟨p, hp, hout⟩ := not_subset.mp (fun hsub => hlt.not_ge (card_le_card hsub))
  refine ⟨p, hp, ?_⟩
  intro k hk hev hd
  obtain ⟨hk2, hkmax⟩ := mem_Icc.mp hk
  apply hout
  rcases le_or_gt k t with hlow | hhigh
  · exact mem_union_left _ (mem_biUnion.mpr
      ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk2, hlow⟩, hev⟩, mem_filter.mpr ⟨hp, hd⟩⟩)
  · apply mem_union_right
    refine mem_filter.mpr ⟨hp, card_pos.mpr ⟨k, mem_filter.mpr ?_⟩⟩
    exact ⟨mem_Ioc.mpr ⟨hhigh, hkmax⟩, hev, (powerTest (hP p hp).2 hk2 hkmax).mp hd⟩

theorem main : H1 → H2 → OMA.R_RegularPrimes_regularprime_conjecture_R3.H2 := by
  intro h₁ h₂
  apply Nat.frequently_atTop_iff_infinite.mp
  rw [frequently_atTop]
  intro B
  obtain ⟨t, ht, hm⟩ := h₂ B
  let P := (Ioc t (t^4)).filter Nat.Prime
  have hp : ∀ p ∈ P, t < p ∧ p.Prime := by
    intro p h
    obtain ⟨hr, hp⟩ := mem_filter.mp h
    exact ⟨(mem_Ioc.mp hr).1, hp⟩
  obtain ⟨p, h, hh⟩ := findPrime h₁ (by omega : 1 ≤ t) P hp hm
  exact ⟨p, (ht.trans (hp p h).1).le, (hp p h).2, hh⟩
end OMA.R_RegularPrimes_regularprime_conjecture_R3_H2_R1

