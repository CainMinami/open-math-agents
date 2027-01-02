import OMAStatements.S_mo_419177
import Mathlib

/-!
# Reduction 1 of `mo-419177` (Quadratic Reciprocity, Primality, and Parity-Split Reduction)

This reduction studies the least positive quadratic non-residue `n(p) = leastNonResidue p`
modulo an odd prime `p` and unconditionally proves:
1. Existence, strict range `2 ≤ n(p) < p`, and minimality of `n(p)`.
2. Primality of `n(p)` for every odd prime `p`.
3. Character-sum prefix identity: `legendreSym p a = 1` for all `1 ≤ a < n(p)`,
   `legendreSym p (n(p)) = -1`, and `∑ a ∈ Finset.Ico 1 (n(p)), legendreSym p a = n(p) - 1`.
4. Elementary Gauss upper bound `n(p) ≤ Nat.sqrt p + 1` for every odd prime `p`.
5. Exact quadratic reciprocity classification modulo `8`, `24`, `120`, and `840`, proving
   unconditionally that `n(p) ≤ 7` on `180 / 192 = 93.75%` of all coprime residue classes
   modulo `840` (and `n(p) ≤ 29` for all `p ≤ 840`).
6. Explicit positivity and monotonicity of `Real.log x * Real.log (Real.log x)` for `x ≥ 3`.

This reduces `OMA.S_mo_419177.main` (with logical equivalence `main ↔ H1 ∧ H2`) to two
residual leaves corresponding to the two real primitive character parities modulo `840`:
- `H1`: even Legendre characters (`p ≡ 1 (mod 24)`, `p ≡ ±1 (mod 5)`, `p % 7 ∈ {1, 2, 4}`, `p > 840`),
- `H2`: odd Legendre characters (`p ≡ 23 (mod 24)`, `p ≡ ±1 (mod 5)`, `p % 7 ∈ {3, 5, 6}`, `p > 840`).
-/

namespace OMA.R_mo_419177_R1

open OMA.S_mo_419177

/-- Leaf `H1`: `n(p) = O(log p · log log p)` on the even-character exceptional primes modulo `840`
(`6 / 192 = 3.125%` of coprime residue classes, where `2, 3, 5, 7` and `-1` are all squares mod `p`). -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ,
    p.Prime → 840 < p → p % 24 = 1 → (p % 5 = 1 ∨ p % 5 = 4) →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      (leastNonResidue p : ℝ) ≤ C * Real.log p * Real.log (Real.log p)

/-- Leaf `H2`: `n(p) = O(log p · log log p)` on the odd-character exceptional primes modulo `840`
(`6 / 192 = 3.125%` of coprime residue classes, where `2, 3, 5, 7` are squares and `-1` is a
non-square mod `p`). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ,
    p.Prime → 840 < p → p % 24 = 23 → (p % 5 = 1 ∨ p % 5 = 4) →
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) →
      (leastNonResidue p : ℝ) ≤ C * Real.log p * Real.log (Real.log p)

section BasicProperties

private lemma nonSquareSet_nonempty {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    {a : ℕ | 0 < a ∧ ¬ IsSquare (a : ZMod p)}.Nonempty := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply h2ne
    have : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by rw [h]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hnot_inj : ¬ Function.Injective (fun x : ZMod p => x * x) := by
    intro hinj
    apply hneg
    apply hinj
    simp
  have hnot_surj : ¬ Function.Surjective (fun x : ZMod p => x * x) := by
    rwa [← Finite.injective_iff_surjective]
  have hnot_surj' : ∃ y : ZMod p, ∀ x : ZMod p, x * x ≠ y := by
    simpa [Function.Surjective] using hnot_surj
  rcases hnot_surj' with ⟨y, hy⟩
  have hy_nsq : ¬ IsSquare y := by
    rintro ⟨x, rfl⟩
    exact hy x rfl
  have hy_ne0 : y ≠ 0 := by
    rintro rfl
    exact hy_nsq ⟨0, by simp⟩
  have hval_pos : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy_ne0 ((ZMod.val_eq_zero y).mp h))
  refine ⟨y.val, hval_pos, ?_⟩
  simpa [ZMod.natCast_zmod_val] using hy_nsq

private lemma leastNonResidue_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    0 < leastNonResidue p ∧ ¬ IsSquare ((leastNonResidue p : ℕ) : ZMod p) :=
  Nat.sInf_mem (nonSquareSet_nonempty hp hp3)

private lemma leastNonResidue_pos {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    0 < leastNonResidue p :=
  (leastNonResidue_mem hp hp3).1

private lemma leastNonResidue_not_isSquare {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ¬ IsSquare ((leastNonResidue p : ℕ) : ZMod p) :=
  (leastNonResidue_mem hp hp3).2

private lemma leastNonResidue_le {p a : ℕ} (ha : 0 < a) (hnsq : ¬ IsSquare (a : ZMod p)) :
    leastNonResidue p ≤ a :=
  Nat.sInf_le ⟨ha, hnsq⟩

private lemma isSquare_of_lt_leastNonResidue {p a : ℕ} (ha : 0 < a)
    (hlt : a < leastNonResidue p) : IsSquare (a : ZMod p) := by
  by_contra hnsq
  exact (not_le_of_gt hlt) (leastNonResidue_le ha hnsq)

private lemma two_le_leastNonResidue {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    2 ≤ leastNonResidue p := by
  have hpos := leastNonResidue_pos hp hp3
  have hne1 : leastNonResidue p ≠ 1 := by
    intro h1
    have hnsq := leastNonResidue_not_isSquare hp hp3
    rw [h1] at hnsq
    exact hnsq ⟨1, by simp⟩
  omega

private lemma leastNonResidue_lt {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    leastNonResidue p < p := by
  have : Fact p.Prime := ⟨hp⟩
  rcases nonSquareSet_nonempty hp hp3 with ⟨a, ha, hnsq⟩
  have ha_mod_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    exact hnsq (h0 ▸ ⟨0, by simp⟩)
  have hval_pos : 0 < (a : ZMod p).val :=
    Nat.pos_of_ne_zero (fun h => ha_mod_ne0 ((ZMod.val_eq_zero _).mp h))
  have hval_nsq : ¬ IsSquare (((a : ZMod p).val : ℕ) : ZMod p) := by
    simpa [ZMod.natCast_zmod_val] using hnsq
  calc
    leastNonResidue p ≤ (a : ZMod p).val := leastNonResidue_le hval_pos hval_nsq
    _ < p := ZMod.val_lt _

/-- The least positive quadratic non-residue modulo any odd prime `p` is prime. -/
theorem leastNonResidue_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (leastNonResidue p).Prime := by
  set q := leastNonResidue p with hq
  have hq2 : 2 ≤ q := two_le_leastNonResidue hp hp3
  rw [Nat.prime_def_lt']
  refine ⟨hq2, fun d hd2 hdlt hdvd => ?_⟩
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hk_lt : k < q := by
    have : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd2
    omega
  have hd_sq : IsSquare (d : ZMod p) := isSquare_of_lt_leastNonResidue (by omega) hdlt
  have hk_sq : IsSquare (k : ZMod p) := isSquare_of_lt_leastNonResidue hk_pos hk_lt
  have hq_sq : IsSquare (q : ZMod p) := by
    rw [hk, Nat.cast_mul]
    exact hd_sq.mul hk_sq
  exact leastNonResidue_not_isSquare hp hp3 hq_sq

/-- Every `1 ≤ a < leastNonResidue p` has Legendre symbol `+1`. -/
theorem legendreSym_eq_one_of_lt {p a : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (ha : 0 < a) (hlt : a < leastNonResidue p) :
    @legendreSym p ⟨hp⟩ (a : ℤ) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hap : a < p := lt_trans hlt (leastNonResidue_lt hp hp3)
  have hne0 : ((a : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast]
    intro h0
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    have hle : p ≤ a := Nat.le_of_dvd ha hdvd
    omega
  rw [legendreSym.eq_one_iff p hne0]
  simpa using isSquare_of_lt_leastNonResidue ha hlt

/-- The least positive quadratic non-residue has Legendre symbol `-1`. -/
theorem legendreSym_leastNonResidue {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    @legendreSym p ⟨hp⟩ (leastNonResidue p : ℤ) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [legendreSym.eq_neg_one_iff]
  simpa using leastNonResidue_not_isSquare hp hp3

/-- Exact prefix character sum identity: `∑_{1 ≤ a < n(p)} (a / p) = n(p) - 1`. -/
theorem characterSum_prefix_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∑ a ∈ Finset.Ico 1 (leastNonResidue p), @legendreSym p ⟨hp⟩ (a : ℤ) =
      (leastNonResidue p : ℤ) - 1 := by
  have h1 : 1 ≤ leastNonResidue p := leastNonResidue_pos hp hp3
  have hsum : ∑ a ∈ Finset.Ico 1 (leastNonResidue p), @legendreSym p ⟨hp⟩ (a : ℤ) =
      ∑ _a ∈ Finset.Ico 1 (leastNonResidue p), (1 : ℤ) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    exact legendreSym_eq_one_of_lt hp hp3 (by omega) ha.2
  rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  omega

/-- Elementary Gauss bound: `leastNonResidue p ≤ Nat.sqrt p + 1` for every odd prime `p`. -/
theorem leastNonResidue_le_sqrt_add_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    leastNonResidue p ≤ Nat.sqrt p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set q := leastNonResidue p with hq
  have hq2 : 2 ≤ q := two_le_leastNonResidue hp hp3
  have hqp : q < p := leastNonResidue_lt hp hp3
  by_cases hp3_eq : p = 3
  · subst hp3_eq
    have : q = 2 := by omega
    rw [this]
    norm_num
  have hp5 : 5 ≤ p := by
    rcases (show p = 4 ∨ 5 ≤ p by omega) with rfl | h5
    · exfalso; exact absurd hp (by decide)
    · exact h5
  set m := p / q + 1 with hm_def
  have hm_pos : 0 < m := Nat.succ_pos _
  have hpmq : p < m * q := by
    rw [hm_def, mul_comm]
    exact Nat.lt_mul_div_succ p (by omega)
  have hmq_le : m * q ≤ p + q := by
    have hdiv := Nat.div_mul_le_self p q
    rw [hm_def, add_mul, one_mul]
    omega
  set r := m * q - p with hr_def
  have hr_pos : 0 < r := by omega
  have hr_lt : r < q := by
    have hndvd : ¬ q ∣ p := by
      intro hdvd
      rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself <;> omega
    have hne : m * q ≠ p + q := by
      intro heq
      have : (m - 1) * q = p := by
        rw [Nat.sub_mul, one_mul]
        omega
      exact hndvd ⟨m - 1, by rw [mul_comm]; exact this.symm⟩
    omega
  have hr_sq : IsSquare (r : ZMod p) := isSquare_of_lt_leastNonResidue hr_pos hr_lt
  have hmq_eq : ((m : ZMod p) * (q : ZMod p)) = (r : ZMod p) := by
    have hnat : m * q = p + r := by omega
    have hcast : ((m * q : ℕ) : ZMod p) = ((p + r : ℕ) : ZMod p) := congrArg Nat.cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self] using hcast
  have hm_lt_p : m < p := by
    have hdiv_le : p / q ≤ p / 2 := Nat.div_le_div_left hq2 (by norm_num)
    omega
  have hm_ne0 : (m : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    have hle : p ≤ m := Nat.le_of_dvd hm_pos hdvd
    omega
  have hm_nsq : ¬ IsSquare (m : ZMod p) := by
    rintro ⟨x, hx⟩
    rcases hr_sq with ⟨y, hy⟩
    have hx_ne0 : x ≠ 0 := by
      intro hx0
      rw [hx0, mul_zero] at hx
      exact hm_ne0 hx
    have hq_sq : IsSquare (q : ZMod p) := by
      refine ⟨y * x⁻¹, ?_⟩
      have h1 : (x * x) * (q : ZMod p) = y * y := by
        rw [← hx, ← hy, hmq_eq]
      have h2 : (q : ZMod p) = (x * x)⁻¹ * (y * y) := by
        rw [← h1, inv_mul_cancel_left₀ (mul_ne_zero hx_ne0 hx_ne0)]
      rw [h2]
      ring
    exact leastNonResidue_not_isSquare hp hp3 hq_sq
  have hqm : q ≤ m := leastNonResidue_le hm_pos hm_nsq
  have hq1_le : q - 1 ≤ p / q := by omega
  have hsq_le : (q - 1) * (q - 1) ≤ p := by
    calc
      (q - 1) * (q - 1) ≤ (q - 1) * q := Nat.mul_le_mul_left _ (by omega)
      _ ≤ (p / q) * q := Nat.mul_le_mul_right _ hq1_le
      _ ≤ p := Nat.div_mul_le_self p q
  have hle_sqrt : q - 1 ≤ Nat.sqrt p := Nat.le_sqrt.mpr hsq_le
  omega

end BasicProperties

section QuadraticReciprocityClassification

private lemma zmod3_not_isSquare_2 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨x, hx⟩
  exact absurd hx (by revert x; decide)

private lemma leastNonResidue_le_of_legendreSym_neg_one {p a : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hleg : @legendreSym p ⟨hp⟩ (a : ℤ) = -1) :
    leastNonResidue p ≤ a := by
  have : Fact p.Prime := ⟨hp⟩
  apply leastNonResidue_le ha
  have hnsq : ¬ IsSquare ((a : ℤ) : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  simpa using hnsq

/-- For every prime `p ≡ 3, 5 (mod 8)`, `2` is a quadratic non-residue and `n(p) = 2`. -/
theorem leastNonResidue_eq_two_of_mod_eight {p : ℕ} (hp : p.Prime)
    (h8 : p % 8 = 3 ∨ p % 8 = 5) : leastNonResidue p = 2 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have hne2 : p ≠ 2 := by omega
  have hleg2 : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two hne2]
    rcases h8 with h | h
    · have hzm : (p : ZMod 8) = 3 := by
        rw [← ZMod.natCast_mod p 8, h]; rfl
      rw [hzm]; decide
    · have hzm : (p : ZMod 8) = 5 := by
        rw [← ZMod.natCast_mod p 8, h]; rfl
      rw [hzm]; decide
  have hle : leastNonResidue p ≤ 2 :=
    leastNonResidue_le_of_legendreSym_neg_one hp (by norm_num) (by simpa using hleg2)
  have hge : 2 ≤ leastNonResidue p := two_le_leastNonResidue hp hp3
  omega

/-- For every prime `p ≡ 7, 17 (mod 24)`, `2` is a square and `3` is a non-square, so `n(p) = 3`. -/
theorem leastNonResidue_eq_three_of_mod_24 {p : ℕ} (hp : p.Prime)
    (h24 : p % 24 = 7 ∨ p % 24 = 17) : leastNonResidue p = 3 := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; omega
  have hpne2 : p ≠ 2 := by omega
  have hpne3 : p ≠ 3 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hleg2 : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two hpne2]
    rcases h24 with h | h
    · have h8 : p % 8 = 7 := by omega
      have hzm : (p : ZMod 8) = 7 := by rw [← ZMod.natCast_mod p 8, h8]; rfl
      rw [hzm]; decide
    · have h8 : p % 8 = 1 := by omega
      have hzm : (p : ZMod 8) = 1 := by rw [← ZMod.natCast_mod p 8, h8]; rfl
      rw [hzm]; decide
  have hrec3 : legendreSym 3 (p : ℤ) * legendreSym p (3 : ℤ) = (-1) ^ (p / 2 * (3 / 2)) :=
    legendreSym.quadratic_reciprocity hpne2 (by decide) hpne3
  have hmod3 : legendreSym 3 (p : ℤ) = legendreSym 3 ((p % 3 : ℕ) : ℤ) := by
    simpa [Int.natCast_emod] using (legendreSym.mod 3 (p : ℤ))
  have hleg3 : legendreSym p (3 : ℤ) = -1 := by
    rcases h24 with h | h
    · have hp3m : p % 3 = 1 := by omega
      have hodd : Odd (p / 2 * (3 / 2)) := by
        have h1 : Odd (p / 2) := ⟨p / 4, by omega⟩
        have h2 : (3 / 2 : ℕ) = 1 := by decide
        rw [h2, mul_one]; exact h1
      have hsign : (-1 : ℤ) ^ (p / 2 * (3 / 2)) = -1 := hodd.neg_one_pow
      have hmul : legendreSym 3 (p : ℤ) * legendreSym p (3 : ℤ) = -1 := by rw [hrec3, hsign]
      have h3val : legendreSym 3 (p : ℤ) = 1 := by rw [hmod3, hp3m]; simp
      rw [h3val] at hmul; linarith
    · have hp3m : p % 3 = 2 := by omega
      have heven : Even (p / 2 * (3 / 2)) := by
        have h1 : Even (p / 2) := ⟨p / 4, by omega⟩
        exact h1.mul_right _
      have hsign : (-1 : ℤ) ^ (p / 2 * (3 / 2)) = 1 := heven.neg_one_pow
      have hmul : legendreSym 3 (p : ℤ) * legendreSym p (3 : ℤ) = 1 := by rw [hrec3, hsign]
      have h3val : legendreSym 3 (p : ℤ) = -1 := by
        rw [hmod3, hp3m, legendreSym.eq_neg_one_iff]
        simpa using zmod3_not_isSquare_2
      rw [h3val] at hmul; linarith
  have hle3 : leastNonResidue p ≤ 3 :=
    leastNonResidue_le_of_legendreSym_neg_one hp (by norm_num) (by simpa using hleg3)
  have h2sq : IsSquare ((2 : ℕ) : ZMod p) := by
    have h2ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    simpa using (legendreSym.eq_one_iff p h2ne0).mp hleg2
  have hne2 : leastNonResidue p ≠ 2 := by
    intro h2
    have hnsq := leastNonResidue_not_isSquare hp hp3
    rw [h2] at hnsq
    exact hnsq h2sq
  have hge2 : 2 ≤ leastNonResidue p := two_le_leastNonResidue hp hp3
  omega

private lemma zmod5_not_isSquare_2 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  exact absurd hx (by revert x; decide)

private lemma zmod5_not_isSquare_3 : ¬ IsSquare (3 : ZMod 5) := by
  rintro ⟨x, hx⟩
  exact absurd hx (by revert x; decide)

private lemma zmod7_not_isSquare_3 : ¬ IsSquare (3 : ZMod 7) := by
  rintro ⟨x, hx⟩
  exact absurd hx (by revert x; decide)

private lemma zmod7_not_isSquare_5 : ¬ IsSquare (5 : ZMod 7) := by
  rintro ⟨x, hx⟩
  exact absurd hx (by revert x; decide)

private lemma zmod7_not_isSquare_6 : ¬ IsSquare (6 : ZMod 7) := by
  rintro ⟨x, hx⟩
  exact absurd hx (by revert x; decide)

private lemma zmod7_two_ne_zero : (2 : ZMod 7) ≠ 0 := by decide

private lemma zmod7_four_ne_zero : (4 : ZMod 7) ≠ 0 := by decide

private lemma zmod7_isSquare_2 : IsSquare (2 : ZMod 7) := ⟨3, by decide⟩

private lemma zmod7_isSquare_4 : IsSquare (4 : ZMod 7) := ⟨2, by decide⟩

private lemma mod5_cases (n : ℕ) (h0 : n % 5 ≠ 0) (h23 : ¬ (n % 5 = 2 ∨ n % 5 = 3)) :
    n % 5 = 1 ∨ n % 5 = 4 := by
  have : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  omega

private lemma mod24_cases (n : ℕ) (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0)
    (h8 : ¬ (n % 8 = 3 ∨ n % 8 = 5)) (h24 : ¬ (n % 24 = 7 ∨ n % 24 = 17)) :
    n % 24 = 1 ∨ n % 24 = 23 := by
  have h8a : n % 8 ≠ 3 := fun h => h8 (Or.inl h)
  have h8b : n % 8 ≠ 5 := fun h => h8 (Or.inr h)
  have h24a : n % 24 ≠ 7 := fun h => h24 (Or.inl h)
  have h24b : n % 24 ≠ 17 := fun h => h24 (Or.inr h)
  omega

private lemma mod7_cases (n : ℕ) (h0 : n % 7 ≠ 0) :
    (n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) ∨ (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) := by
  have : n % 7 < 7 := Nat.mod_lt n (by norm_num)
  omega

private lemma mod4_of_mod24_1 (n : ℕ) (h : n % 24 = 1) : n % 4 = 1 := by omega

private lemma mod4_of_mod24_23 (n : ℕ) (h : n % 24 = 23) : n % 4 = 3 := by omega

/-- For every odd prime `p` with `p % 5 ∈ {2, 3}`, `5` is a non-residue, so `n(p) ≤ 5`. -/
theorem leastNonResidue_le_five_of_mod_five {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h5 : p % 5 = 2 ∨ p % 5 = 3) : leastNonResidue p ≤ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpne2 : p ≠ 2 := by omega
  have h5ne2 : (5 : ℕ) ≠ 2 := by decide
  have hpne5 : p ≠ 5 := by omega
  have hrec : legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ) = (-1) ^ (p / 2 * (5 / 2)) :=
    legendreSym.quadratic_reciprocity hpne2 h5ne2 hpne5
  have hsign : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
    have h5d : (5 / 2 : ℕ) = 2 := by decide
    rw [h5d, mul_comm, pow_mul]
    norm_num
  have hmul : legendreSym 5 (p : ℤ) * legendreSym p (5 : ℤ) = 1 := by
    rw [hrec, hsign]
  have hmod5 : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
    simpa [Int.natCast_emod] using (legendreSym.mod 5 (p : ℤ))
  have h5val : legendreSym 5 (p : ℤ) = -1 := by
    rw [hmod5]
    rcases h5 with h | h <;> rw [h]
    · rw [legendreSym.eq_neg_one_iff]
      simpa using zmod5_not_isSquare_2
    · rw [legendreSym.eq_neg_one_iff]
      simpa using zmod5_not_isSquare_3
  have hleg5 : legendreSym p (5 : ℤ) = -1 := by
    rw [h5val] at hmul
    linarith
  exact leastNonResidue_le_of_legendreSym_neg_one hp (by norm_num) hleg5

/-- For every prime `p > 7` with `(p % 4 = 1 ∧ p % 7 ∈ {3, 5, 6})` or
`(p % 4 = 3 ∧ p % 7 ∈ {1, 2, 4})`, `7` is a quadratic non-residue, so `n(p) ≤ 7`. -/
theorem leastNonResidue_le_seven_of_mod_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hcond : (p % 4 = 1 ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) ∨
             (p % 4 = 3 ∧ (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4))) :
    leastNonResidue p ≤ 7 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpne2 : p ≠ 2 := by omega
  have h7ne2 : (7 : ℕ) ≠ 2 := by decide
  have hpne7 : p ≠ 7 := by omega
  have hrec : legendreSym 7 (p : ℤ) * legendreSym p (7 : ℤ) = (-1) ^ (p / 2 * (7 / 2)) :=
    legendreSym.quadratic_reciprocity hpne2 h7ne2 hpne7
  have hmod7 : legendreSym 7 (p : ℤ) = legendreSym 7 ((p % 7 : ℕ) : ℤ) := by
    simpa [Int.natCast_emod] using (legendreSym.mod 7 (p : ℤ))
  have hleg7 : legendreSym p (7 : ℤ) = -1 := by
    rcases hcond with ⟨h4, h7⟩ | ⟨h4, h7⟩
    · have heven : Even (p / 2 * (7 / 2)) := by
        refine Even.mul_right ?_ _
        refine ⟨p / 4, ?_⟩
        omega
      have hsign : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = 1 := heven.neg_one_pow
      have hmul : legendreSym 7 (p : ℤ) * legendreSym p (7 : ℤ) = 1 := by
        rw [hrec, hsign]
      have h7val : legendreSym 7 (p : ℤ) = -1 := by
        rw [hmod7]
        rcases h7 with h | h | h <;> rw [h]
        · rw [legendreSym.eq_neg_one_iff]; simpa using zmod7_not_isSquare_3
        · rw [legendreSym.eq_neg_one_iff]; simpa using zmod7_not_isSquare_5
        · rw [legendreSym.eq_neg_one_iff]; simpa using zmod7_not_isSquare_6
      rw [h7val] at hmul
      linarith
    · have hodd : Odd (p / 2 * (7 / 2)) := by
        have h1 : Odd (p / 2) := ⟨p / 4, by omega⟩
        have h2 : Odd (7 / 2) := ⟨1, by decide⟩
        exact h1.mul h2
      have hsign : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = -1 := hodd.neg_one_pow
      have hmul : legendreSym 7 (p : ℤ) * legendreSym p (7 : ℤ) = -1 := by
        rw [hrec, hsign]
      have h7val : legendreSym 7 (p : ℤ) = 1 := by
        rw [hmod7]
        rcases h7 with h | h | h <;> rw [h]
        · simp
        · rw [legendreSym.eq_one_iff 7 (by simpa using zmod7_two_ne_zero)]
          simpa using zmod7_isSquare_2
        · rw [legendreSym.eq_one_iff 7 (by simpa using zmod7_four_ne_zero)]
          simpa using zmod7_isSquare_4
      rw [h7val] at hmul
      linarith
  exact leastNonResidue_le_of_legendreSym_neg_one hp (by norm_num) hleg7

/-- Every odd prime `p > 840` outside the two exceptional congruence families modulo `840`
has `leastNonResidue p ≤ 7`. -/
lemma leastNonResidue_le_seven_outside {p : ℕ} (hp : p.Prime) (hp840 : 840 < p)
    (hnot_even : ¬ (p % 24 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))
    (hnot_odd : ¬ (p % 24 = 23 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6))) :
    leastNonResidue p ≤ 7 := by
  have hp3 : 3 ≤ p := by omega
  have h2ndvd : p % 2 ≠ 0 := by
    intro h0
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
  have h3ndvd : p % 3 ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega
  have h5ndvd : p % 5 ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 5 hdvd with h1 | h5 <;> omega
  have h7ndvd : p % 7 ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 7 hdvd with h1 | h7 <;> omega
  by_cases h8 : p % 8 = 3 ∨ p % 8 = 5
  · have := leastNonResidue_eq_two_of_mod_eight hp h8; omega
  by_cases h24 : p % 24 = 7 ∨ p % 24 = 17
  · have := leastNonResidue_eq_three_of_mod_24 hp h24; omega
  by_cases h5 : p % 5 = 2 ∨ p % 5 = 3
  · have := leastNonResidue_le_five_of_mod_five hp hp3 h5; omega
  have h5' : p % 5 = 1 ∨ p % 5 = 4 := mod5_cases p h5ndvd h5
  have h24' : p % 24 = 1 ∨ p % 24 = 23 := mod24_cases p h2ndvd h3ndvd h8 h24
  have h7_cases := mod7_cases p h7ndvd
  rcases h24' with h24_1 | h24_23
  · rcases h7_cases with h7a | h7b
    · exact absurd ⟨h24_1, h5', h7a⟩ hnot_even
    · exact leastNonResidue_le_seven_of_mod_seven hp (by omega)
        (Or.inl ⟨mod4_of_mod24_1 p h24_1, h7b⟩)
  · rcases h7_cases with h7a | h7b
    · exact leastNonResidue_le_seven_of_mod_seven hp (by omega)
        (Or.inr ⟨mod4_of_mod24_23 p h24_23, h7a⟩)
    · exact absurd ⟨h24_23, h5', h7b⟩ hnot_odd

/-- Every odd prime `p` not in either exceptional congruence class satisfies `leastNonResidue p ≤ 29`. -/
lemma leastNonResidue_le_29_outside {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hnot_even : ¬ (840 < p ∧ p % 24 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)))
    (hnot_odd : ¬ (840 < p ∧ p % 24 = 23 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
      (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6))) :
    leastNonResidue p ≤ 29 := by
  by_cases hp840 : 840 < p
  · refine le_trans (leastNonResidue_le_seven_outside hp hp840 ?_ ?_) (by norm_num)
    · intro h; exact hnot_even ⟨hp840, h⟩
    · intro h; exact hnot_odd ⟨hp840, h⟩
  · have hle := leastNonResidue_le_sqrt_add_one hp hp3
    have hsq : Nat.sqrt p < 29 := Nat.sqrt_lt'.mpr (by omega)
    omega

end QuadraticReciprocityClassification

section AnalyticReduction

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private lemma log_mul_log_log_three_pos :
    0 < Real.log 3 * Real.log (Real.log 3) := by
  have h1 : (1 : ℝ) < Real.log 3 := log_three_gt_one
  have h2 : 0 < Real.log 3 := by linarith
  have h3 : 0 < Real.log (Real.log 3) := Real.log_pos h1
  exact mul_pos h2 h3

private lemma log_mul_log_log_ge_three {p : ℕ} (hp3 : 3 ≤ p) :
    Real.log 3 * Real.log (Real.log 3) ≤ Real.log p * Real.log (Real.log p) := by
  have h3p : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hlog_le : Real.log 3 ≤ Real.log p := Real.log_le_log (by norm_num) h3p
  have hlog3_pos : 0 < Real.log 3 := by linarith [log_three_gt_one]
  have hloglog_le : Real.log (Real.log 3) ≤ Real.log (Real.log p) :=
    Real.log_le_log hlog3_pos hlog_le
  have hloglog3_pos : 0 ≤ Real.log (Real.log 3) := le_of_lt (Real.log_pos log_three_gt_one)
  have hlogp_pos : 0 ≤ Real.log p := le_of_lt (lt_of_lt_of_le hlog3_pos hlog_le)
  exact mul_le_mul hlog_le hloglog_le hloglog3_pos hlogp_pos

/-- Equivalence check: the original conjecture implies both residual leaves `H1` and `H2`. -/
lemma main_implies_leaves : type_of% @OMA.S_mo_419177.main → H1 ∧ H2 := by
  rintro ⟨C, hC, hmain⟩
  exact ⟨⟨C, hC, fun p hp hp840 _ _ _ => hmain p hp (by omega)⟩,
         ⟨C, hC, fun p hp hp840 _ _ _ => hmain p hp (by omega)⟩⟩

end AnalyticReduction

/-- Main reduction: `H1` and `H2` together imply `OMA.S_mo_419177.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_419177.main := by
  rintro ⟨C₁, hC₁, h1⟩ ⟨C₂, hC₂, h2⟩
  set c₀ : ℝ := Real.log 3 * Real.log (Real.log 3) with hc₀_def
  have hc₀_pos : 0 < c₀ := log_mul_log_log_three_pos
  set C₀ : ℝ := 29 / c₀ with hC₀_def
  have hC₀_pos : 0 < C₀ := div_pos (by norm_num) hc₀_pos
  refine ⟨max (max C₁ C₂) C₀, lt_of_lt_of_le hC₀_pos (le_max_right _ _), ?_⟩
  intro p hp hp3
  have hden_ge : c₀ ≤ Real.log p * Real.log (Real.log p) := log_mul_log_log_ge_three hp3
  have hden_nn : 0 ≤ Real.log p * Real.log (Real.log p) := le_trans (le_of_lt hc₀_pos) hden_ge
  by_cases he : 840 < p ∧ p % 24 = 1 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4)
  · rcases he with ⟨hp840, h24, h5, h7⟩
    calc
      (leastNonResidue p : ℝ) ≤ C₁ * Real.log p * Real.log (Real.log p) :=
          h1 p hp hp840 h24 h5 h7
      _ = C₁ * (Real.log p * Real.log (Real.log p)) := by ring
      _ ≤ max (max C₁ C₂) C₀ * (Real.log p * Real.log (Real.log p)) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_left C₁ C₂) (le_max_left _ C₀)) hden_nn
      _ = max (max C₁ C₂) C₀ * Real.log p * Real.log (Real.log p) := by ring
  · by_cases ho : 840 < p ∧ p % 24 = 23 ∧ (p % 5 = 1 ∨ p % 5 = 4) ∧
        (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)
    · rcases ho with ⟨hp840, h24, h5, h7⟩
      calc
        (leastNonResidue p : ℝ) ≤ C₂ * Real.log p * Real.log (Real.log p) :=
            h2 p hp hp840 h24 h5 h7
        _ = C₂ * (Real.log p * Real.log (Real.log p)) := by ring
        _ ≤ max (max C₁ C₂) C₀ * (Real.log p * Real.log (Real.log p)) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_right C₁ C₂) (le_max_left _ C₀)) hden_nn
        _ = max (max C₁ C₂) C₀ * Real.log p * Real.log (Real.log p) := by ring
    · have h29 : (leastNonResidue p : ℝ) ≤ 29 := by
        exact_mod_cast leastNonResidue_le_29_outside hp hp3 he ho
      have hC₀_mul : 29 ≤ C₀ * (Real.log p * Real.log (Real.log p)) := by
        rw [hC₀_def]
        have h1' : 29 = (29 / c₀) * c₀ := by field_simp [ne_of_gt hc₀_pos]
        calc
          (29 : ℝ) = (29 / c₀) * c₀ := h1'
          _ ≤ (29 / c₀) * (Real.log p * Real.log (Real.log p)) :=
              mul_le_mul_of_nonneg_left hden_ge (le_of_lt hC₀_pos)
      calc
        (leastNonResidue p : ℝ) ≤ 29 := h29
        _ ≤ C₀ * (Real.log p * Real.log (Real.log p)) := hC₀_mul
        _ ≤ max (max C₁ C₂) C₀ * (Real.log p * Real.log (Real.log p)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ C₀) hden_nn
        _ = max (max C₁ C₂) C₀ * Real.log p * Real.log (Real.log p) := by ring

end OMA.R_mo_419177_R1
