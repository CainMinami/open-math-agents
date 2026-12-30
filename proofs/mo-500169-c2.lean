import OMAStatements.S_mo_500169_c2

-- Upstream: lefttosolve statements/mo-500169-c2.lean (declaration OMA.S_mo_500169_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof (character sum over F_p): with m = (p-1)/2 and g_t(x) = (x(x-1)(x-t))^m, the coefficient
-- of x^(p-1) in g_t is (-1)^m H_p(t). Since deg g_t = 3m < 2(p-1), the sum of g_t(x) over x in F_p
-- equals minus that coefficient (power sums of F_p). The substitution x -> 1 - x gives
-- g_t(1-x) = (-1)^m g_(1-t)(x), so the two sums differ by (-1)^m, which is the identity.

namespace OMA.S_mo_500169_c2.Pf

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_pow (k : ℕ) (hk : k < 2 * (p - 1)) :
    ∑ x : ZMod p, x ^ k = if k = p - 1 then -1 else 0 := by
  have hq : Fintype.card (ZMod p) = p := ZMod.card p
  have hp2 : 2 ≤ p := hp.out.two_le
  split_ifs with h
  · subst h
    have hx : ∀ x : ZMod p, x ^ (p - 1) = 1 - (if x = 0 then 1 else 0) := by
      intro x
      by_cases hx : x = 0
      · subst hx; rw [zero_pow (by omega)]; simp
      · rw [ZMod.pow_card_sub_one_eq_one hx]; simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => hx x), Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [Finset.card_univ, hq]
  · rcases lt_or_ge k (p - 1) with h1 | h1
    · exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) k (by rw [hq]; exact h1)
    · have h2 : p - 1 < k := lt_of_le_of_ne h1 (Ne.symm h)
      have hx : ∀ x : ZMod p, x ^ k = x ^ (k - (p - 1)) := by
        intro x
        by_cases hx : x = 0
        · subst hx; rw [zero_pow (by omega), zero_pow (by omega)]
        · calc x ^ k = x ^ ((k - (p - 1)) + (p - 1)) := by rw [Nat.sub_add_cancel h1]
            _ = x ^ (k - (p - 1)) := by rw [pow_add, ZMod.pow_card_sub_one_eq_one hx, mul_one]
      rw [Finset.sum_congr rfl (fun x _ => hx x)]
      exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) _ (by rw [hq]; omega)

lemma sum_eval (g : (ZMod p)[X]) (hg : g.natDegree < 2 * (p - 1)) :
    ∑ x : ZMod p, g.eval x = - g.coeff (p - 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  simp_rw [eval_eq_sum_range' hg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k hk => by rw [sum_pow k (Finset.mem_range.1 hk)])]
  simp only [mul_ite, mul_neg, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.2 (by omega))]

/-- The cubic power whose coefficient at `x^(p-1)` is `±H_p(t)`. -/
noncomputable def g (m : ℕ) (t : ZMod p) : (ZMod p)[X] := (X * (X - C 1) * (X - C t)) ^ m

lemma g_natDegree (m : ℕ) (t : ZMod p) : (g m t).natDegree ≤ 3 * m := by
  unfold g
  refine (natDegree_pow_le).trans ?_
  have : (X * (X - C 1) * (X - C t) : (ZMod p)[X]).natDegree ≤ 3 := by
    refine (natDegree_mul_le).trans ?_
    have h1 := (natDegree_mul_le (p := (X : (ZMod p)[X])) (q := X - C 1))
    rw [natDegree_X, natDegree_X_sub_C] at h1
    rw [natDegree_X_sub_C]; omega
  calc m * _ ≤ m * 3 := Nat.mul_le_mul_left m this
    _ = 3 * m := by ring

lemma coeff_sub_pow (a : ZMod p) (m k : ℕ) :
    ((X - C a) ^ m).coeff k = (-a) ^ (m - k) * (m.choose k : ZMod p) := by
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]

lemma g_coeff (m : ℕ) (t : ZMod p) :
    (g m t).coeff (m + m) = (-1) ^ m *
      ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : ZMod p) ^ 2 * t ^ i := by
  unfold g
  rw [mul_pow, mul_pow, mul_assoc, coeff_X_pow_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  simp only [coeff_sub_pow]
  rw [Nat.sub_sub_self him, Nat.choose_symm him, neg_pow t, mul_comm ((-1 : ZMod p) ^ i)]
  have : (-1 : ZMod p) ^ m = (-1) ^ (m - i) * (-1) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel him]
  rw [this]
  ring

lemma eval_reflect (m : ℕ) (t x : ZMod p) :
    (g m t).eval (1 - x) = (-1) ^ m * (g m (1 - t)).eval x := by
  unfold g
  simp only [eval_pow, eval_mul, eval_X, eval_sub, eval_C]
  rw [← mul_pow]
  congr 1
  ring

end OMA.S_mo_500169_c2.Pf

open OMA.S_mo_500169_c2.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_500169_c2.main := by
  intro p hpr hp2 t
  have : Fact p.Prime := ⟨hpr⟩
  have hodd : p % 2 = 1 := (hpr.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd (he.two_dvd) h
    · exact Nat.odd_iff.1 ho)
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  set m := (p - 1) / 2 with hm
  have hpm : p - 1 = m + m := by omega
  have hdeg : ∀ s : ZMod p, (g m s).natDegree < 2 * (p - 1) := fun s =>
    lt_of_le_of_lt (g_natDegree m s) (by omega)
  have E1 := sum_eval (g m t) (hdeg t)
  have E2 := sum_eval (g m (1 - t)) (hdeg (1 - t))
  rw [hpm, g_coeff] at E1 E2
  have E3 : ∑ x : ZMod p, (g m t).eval x = (-1) ^ m * ∑ x : ZMod p, (g m (1 - t)).eval x := by
    rw [Finset.mul_sum, ← (Equiv.subLeft (1 : ZMod p)).sum_comp]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact eval_reflect m t x
  rw [E1, E2] at E3
  have hs : ((-1 : ZMod p) ^ m) * (-1) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  unfold OMA.S_mo_500169_c2.H
  rw [← hm]
  linear_combination (-((-1 : ZMod p) ^ m)) * E3 +
    ((-1) ^ m * (∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : ZMod p) ^ 2 * (1 - t) ^ i) -
      ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : ZMod p) ^ 2 * t ^ i) * hs
