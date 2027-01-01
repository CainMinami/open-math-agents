import OMAStatements.S_mo_503764_c2
import Mathlib

namespace W6c
open OMA.S_mo_503764_c2

lemma sum_field (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : i ≠ 0) :
    ∑ x : ZMod p, x ^ i = if p - 1 ∣ i then -1 else 0 := by
  have h := FiniteField.sum_pow_units (ZMod p) i
  rw [ZMod.card] at h
  rw [← h]
  symm
  refine Finset.sum_of_injOn (fun u : (ZMod p)ˣ => (u : ZMod p)) Units.val_injective.injOn
    (by simp) (fun x _ hx => ?_) (fun _ _ => rfl)
  have : x = 0 := by
    by_contra h0
    exact hx ⟨Units.mk0 x h0, by simp, rfl⟩
  rw [this, zero_pow hi]

lemma sum_period (p : ℕ) [Fact p.Prime] (f : ZMod p → ZMod p) (m : ℕ) :
    ∑ k ∈ Finset.range (p * m), f (k : ZMod p) = m * ∑ x : ZMod p, f x := by
  have h1 : ∑ k ∈ Finset.range p, f (k : ZMod p) = ∑ x : ZMod p, f x := by
    refine Finset.sum_bij' (fun k _ => (k : ZMod p)) (fun x _ => x.val) (by simp)
      (fun x _ => by simpa using ZMod.val_lt x) (fun k hk => ?_) (fun x _ => by simp) (fun _ _ => rfl)
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    simp only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_add, h1]
    push_cast; ring

lemma prime_iff {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n) :
    p ∣ 1 + ∑ k ∈ Finset.Ico 1 n, k ^ (n - 1) ↔ p ∣ n / p - 1 ∧ (p - 1) ∣ n / p - 1 := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left _ hp.pos]
  have hS : ((∑ k ∈ Finset.Ico 1 (p * m), k ^ (p * m - 1) : ℕ) : ZMod p)
      = m * (if p - 1 ∣ p * m - 1 then -1 else 0) := by
    have h0 : ∑ k ∈ Finset.Ico 1 (p * m), k ^ (p * m - 1)
        = ∑ k ∈ Finset.range (p * m), k ^ (p * m - 1) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < p * m by omega),
        zero_pow (show p * m - 1 ≠ 0 by omega), zero_add]
    rw [← sum_field p _ (by omega), ← sum_period, h0]
    push_cast; rfl
  have hdv : p - 1 ∣ p * m - 1 ↔ p - 1 ∣ m - 1 := by
    have : p * m - 1 = (p - 1) * m + (m - 1) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
      simp only [Nat.add_sub_cancel, add_mul, one_mul]; omega
    rw [this]; exact (Nat.dvd_add_right (Dvd.intro _ rfl))
  rw [← (ZMod.natCast_eq_zero_iff _ p), Nat.cast_add, hS]
  simp only [hdv]
  have hm1 : p ∣ m - 1 ↔ (m : ZMod p) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hm, sub_eq_zero, Nat.cast_one]
  rw [hm1]
  by_cases h : p - 1 ∣ m - 1
  · simp only [h, if_true, and_true, Nat.cast_one]
    constructor
    · intro h'; linear_combination -h'
    · intro h'; rw [h']; ring
  · simp [h]

lemma sqf {n : ℕ} (hn : 2 ≤ n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1) : Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨m, rfl⟩
  have h1 := h p hp ⟨p * m, by ring⟩
  rw [mul_assoc, Nat.mul_div_cancel_left _ hp.pos] at h1
  have hpos : 0 < p * m := Nat.pos_of_ne_zero (by intro h0; rw [mul_assoc, h0] at hn; simp at hn)
  have h2 := (Nat.dvd_sub (Dvd.intro m rfl) h1)
  rw [Nat.sub_sub_self hpos] at h2
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

lemma dvd_of_sqf {n a : ℕ} (hn : Squarefree n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ a) : n ∣ a := by
  rw [← Nat.prod_primeFactors_of_squarefree hn]
  exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma crit {n : ℕ} (hn : 2 ≤ n) :
    GiugaSum n ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 ∧ (p - 1) ∣ n / p - 1 := by
  constructor
  · intro h p hp hd
    exact (prime_iff hn hp hd).1 (hd.trans h)
  · intro h
    exact dvd_of_sqf (sqf hn fun p hp hd => (h p hp hd).1) fun p hp hd =>
      (prime_iff hn hp hd).2 (h p hp hd)

lemma sub_iff {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime) (hd : p ∣ n) :
    p - 1 ∣ n - 1 ↔ p - 1 ∣ n / p - 1 := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left _ hp.pos]
  have : p * m - 1 = (p - 1) * m + (m - 1) := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    simp only [Nat.add_sub_cancel, add_mul, one_mul]; omega
  rw [this]; exact (Nat.dvd_add_right (Dvd.intro _ rfl))

lemma exp_iff {n : ℕ} (hn : 2 ≤ n) (hs : Squarefree n) :
    Monoid.exponent (ZMod n)ˣ ∣ n - 1 ↔ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h p hp hd
    have := Fact.mk hp
    have h1 := MonoidHom.exponent_dvd (ZMod.unitsMap_surjective hd)
    rw [IsCyclic.exponent_eq_card (α := (ZMod p)ˣ), Nat.card_eq_fintype_card, ZMod.card_units] at h1
    exact h1.trans h
  · intro h
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro u
    have hz : ((n : ℤ)) ∣ ((u : ZMod n).val : ℤ) ^ (n - 1) - 1 := by
      refine Int.natCast_dvd.2 (dvd_of_sqf hs fun p hp hd => Int.natCast_dvd.1 ?_)
      have := Fact.mk hp
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hu : (((u : ZMod n).val : ℕ) : ZMod p) = (ZMod.unitsMap hd u : (ZMod p)ˣ) := by
        rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
      obtain ⟨c, hc⟩ := h p hp hd
      push_cast
      rw [hu, hc, pow_mul, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one]
      simp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    ext
    push_cast at hz ⊢
    rw [ZMod.natCast_zmod_val] at hz
    exact sub_eq_zero.1 hz

lemma group_iff {n : ℕ} (hn : 2 ≤ n) : GiugaSum n ↔ GroupForm n := by
  rw [crit hn]
  constructor
  · intro h
    have hs := sqf hn fun p hp hd => (h p hp hd).1
    exact ⟨(exp_iff hn hs).2 fun p hp hd => (sub_iff hn hp hd).2 (h p hp hd).2,
      fun p hp hd => (h p hp hd).1⟩
  · rintro ⟨h1, h2⟩ p hp hd
    exact ⟨h2 p hp hd, (sub_iff hn hp hd).1 ((exp_iff hn (sqf hn h2)).1 h1 p hp hd)⟩

end W6c

theorem OMA.solution : type_of% @OMA.S_mo_503764_c2.main := by
  refine ⟨fun n hn => ⟨W6c.group_iff hn, W6c.crit hn, fun h =>
    W6c.sqf hn fun p hp hd => ((W6c.crit hn).1 h p hp hd).1⟩, ?_⟩
  exact forall_congr' fun n => forall_congr' fun hn => by rw [W6c.group_iff hn]
