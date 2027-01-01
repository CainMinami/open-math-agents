import OMAStatements.S_oeis_a206824
import Mathlib

open OMA.S_oeis_a206824 Finset

theorem Z (n : ℕ) (h : 0 < n) : Nat.card {x : ZMod n // x * (x + 1) = 0} = 2 ^ A001221 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n q e =>
    have : Fact p.Prime := ⟨q⟩
    rw [A001221, Nat.primeFactors_prime_pow e.ne' q, card_singleton, pow_one, Nat.card_eq_two_iff]
    have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow e.ne' q.one_lt⟩
    refine ⟨⟨0, by simp⟩, ⟨-1, by simp⟩, by simp, Set.eq_univ_of_forall fun ⟨x, g⟩ => ?_⟩
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
    replace g : p ^ n ∣ k * (k + 1) := (ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast g)
    obtain u | u := (Nat.Coprime.isPrimePow_dvd_mul (by simp) (q.isPrimePow.pow e.ne')).1 g
    · simp [(ZMod.natCast_eq_zero_iff _ _).2 u]
    · have := (ZMod.natCast_eq_zero_iff _ _).2 u
      simp [eq_neg_of_add_eq_zero_left (by simpa using this)]
  | zero => simp at h
  | one =>
    rw [A001221, Nat.primeFactors_one]
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => Subsingleton.elim _ _⟩, ⟨0, by simp⟩⟩
  | coprime a b ha hb c i j =>
    rw [A001221, c.primeFactors_mul, card_union_of_disjoint c.disjoint_primeFactors, pow_add, ← A001221, ← A001221, ← i (by lia), ← j (by lia), ← Nat.card_prod]
    refine Nat.card_congr (((ZMod.chineseRemainder c).toEquiv.subtypeEquiv fun x => ?_).trans (Equiv.subtypeProdEquivProd (p := fun x : ZMod a => x * (x + 1) = 0) (q := fun x : ZMod b => x * (x + 1) = 0)))
    rw [← (ZMod.chineseRemainder c).map_eq_zero_iff, map_mul, map_add, map_one, Prod.ext_iff]
    rfl

theorem Y (n : ℕ) (h : 0 < n) : #{k ∈ range n | n ∣ k * (k + 1)} = 2 ^ A001221 n := by
  have : NeZero n := ⟨h.ne'⟩
  rw [← Z n h, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_nbij' (fun k => (k : ZMod n)) ZMod.val ?_ ?_ ?_ ?_
  · intro k g
    simp at g ⊢
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 g.2
  · intro x g
    simp only [coe_filter, Set.mem_setOf, mem_univ, true_and, mem_range, ZMod.val_lt] at g ⊢
    rw [← ZMod.natCast_eq_zero_iff]
    simpa using g
  · intro k g
    simp at g
    exact ZMod.val_cast_of_lt g.1
  · intro x _
    simp

theorem e k : 2 * s k = k * (k + 1) := Nat.mul_div_cancel' k.even_mul_succ_self.two_dvd

theorem K (n : ℕ) (h : 0 < n) : 2 * (a n + n % 2) = 2 ^ A001221 (2 * n) := by
  have t (k j : ℕ) (g : k + j + 1 = 2 * n) : 2 * n ∣ j * (j + 1) → 2 * n ∣ k * (k + 1) := by
    intro ⟨u, i⟩
    zify at *
    exact ⟨u + (k - j), by linear_combination i + (k - j) * g⟩
  have c (k : ℕ) : s k ≡ s n [MOD n] ↔ 2 * n ∣ (n + k) * (n + k + 1) := by
    rw [show (n + k) * (n + k + 1) = 2 * (s n + s k + n * k) by grind [e k, e n], Nat.mul_dvd_mul_iff_left two_pos, Nat.dvd_add_left ⟨k, rfl⟩, Nat.modEq_iff_dvd, ← Int.natCast_dvd_natCast]
    push_cast
    rw [show (s n + s k : ℤ) = n * (n + 1) - (s n - s k) by grind [e n], dvd_sub_right ⟨_, rfl⟩]
  have d : a n + n % 2 = ∑ k ∈ range n, if 2 * n ∣ (n + k) * (n + k + 1) then 1 else 0 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot h, a, card_filter]
    have : 2 * n ∣ (n + 0) * (n + 0 + 1) ↔ n % 2 = 1 := by
      rw [mul_comm 2, add_zero, Nat.mul_dvd_mul_iff_left h]
      lia
    simp only [c, this]
    grind
  rw [← Y _ (by lia), card_filter, two_mul n, sum_range_add, ← sum_range_reflect, two_mul (a n + _), d, ← two_mul n]
  congr 1
  refine sum_congr rfl fun k g => if_congr ⟨t _ _ ?_, t _ _ ?_⟩ rfl rfl <;> grind

theorem o (n) (h : 0 < n) (g : Odd n) : a n = 2 ^ A001221 n - 1 := by
  have := K n h
  rw [A001221, Nat.primeFactors_mul two_ne_zero h.ne', Nat.prime_two.primeFactors, singleton_union, card_insert_of_notMem (by simp [g.not_two_dvd_nat]), pow_succ, Nat.odd_iff.1 g] at this
  rw [A001221]
  lia

theorem p (n) (h : 2 ≤ n) (g : Even n) : a n = 2 ^ (A001221 n - 1) := by
  have := K n (by lia)
  have j : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, g.two_dvd, by lia⟩
  rw [A001221, Nat.primeFactors_mul two_ne_zero (by lia), Nat.prime_two.primeFactors, singleton_union, insert_eq_of_mem j, Nat.even_iff.1 g] at this
  exact Nat.mul_left_cancel two_pos (by rw [A001221, mul_pow_sub_one (card_ne_zero_of_mem j), ← this, add_zero])

theorem OMA.solution : type_of% @OMA.S_oeis_a206824.main := by
  have w (f : ℕ → ℕ) (h : ∀ i, (f i).Prime) (g : f.Injective) n : A001221 (∏ i ∈ range n, f i) = n := by
    rw [A001221, ← prod_image (f := fun x => x) (s := range n) g.injOn, Nat.primeFactors_prod (by simp [h]), card_image_of_injective _ g, card_range]
  have q := Nat.nth_injective Nat.infinite_setOf_prime
  have r := Nat.prime_nth_prime
  refine ⟨fun x e h g => ?_, fun n h => ?_, p, fun n h => o n (by lia)⟩
  · have : A001221 (x ^ e) = 1 := by rw [A001221, Nat.primeFactors_prime_pow g.ne' h, card_singleton]
    obtain i | i := (x ^ e).even_or_odd
    · simp [p _ (Nat.one_lt_pow g.ne' h.one_lt) i, this]
    · simp [o _ i.pos i, this]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have e : A002110 (m + 1) = (∏ i ∈ range m, Nat.nth Nat.Prime (i + 1)) * 2 := by rw [A002110, prod_range_succ', Nat.nth_prime_zero_eq_two]
    have j : Odd (∏ i ∈ range m, Nat.nth Nat.Prime (i + 1)) := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun i _ => (r _).odd_of_ne_two fun h => by simpa using q (h.trans Nat.nth_prime_zero_eq_two.symm)
    constructor
    · rw [p _ (by grind [j.pos]) (by simp [e]), A002110, w _ r q]
    · rw [e, Nat.mul_div_cancel _ two_pos, o _ j.pos j, w _ (fun i => r _) (q.comp (add_left_injective 1)), Nat.add_sub_cancel]
