import OMAStatements.S_oeis_a357560
import Mathlib

/-!
# OEIS A357560: `a(p-1) == 0 (mod p^4)` for every prime `p >= 7` (conjecture of Peter Bala, 2022)

Write `H(m) = Sum_{i=1..m} 1/i`. Modulo `p^2` one has `C(p+m,m) = 1 + p H(m)` and
`(-1)^k C(p-1,k) = 1 - p H(k)`, and `C(p-1+k,k) = p e_k` with `e_k k = 1 + p H(k-1)`. So each term of
`s(p-1) (p-1)!` is `p^2` times an integer which is `(p-1)! (1/k^3 - p/k^4 + p H(k-1)/k^3)` modulo
`p^2`, and these add to `0` by the reflection `k -> p-k` and the vanishing of power sums modulo `p`.
-/

section
open Finset

/-- `Hm n m = Sum_{i=1..m} 1/i` in `ZMod n`. -/
private def Hm (n m : ℕ) : ZMod n := ∑ i ∈ Ico 1 (m + 1), (i : ZMod n)⁻¹

private lemma Hm_succ (n m : ℕ) : Hm n (m + 1) = Hm n m + ((m + 1 : ℕ) : ZMod n)⁻¹ :=
  sum_Ico_succ_top m.succ_pos _

private lemma inv_k {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (hkp : k < p) :
    (k : ZMod (p * p)) * (k : ZMod (p * p))⁻¹ = 1 :=
  have h := (Nat.coprime_of_lt_prime hk hkp hp).symm
  ZMod.coe_mul_inv_eq_one k (h.mul_right h)

private lemma psq (p : ℕ) : (p : ZMod (p * p)) * p = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_self]

private lemma choose_add_z {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m < p) :
    (((p + m).choose m : ℕ) : ZMod (p * p)) = 1 + p * Hm (p * p) m := by
  induction m with
  | zero => simp [Hm]
  | succ m ih =>
    have hinv := inv_k hp m.succ_ne_zero hm
    have hc := congrArg (Nat.cast (R := ZMod (p * p))) (Nat.add_one_mul_choose_eq (p + m) m)
    apply (IsUnit.of_mul_eq_one _ hinv).mul_right_cancel
    rw [Hm_succ, ← add_assoc]
    push_cast at hc hinv ⊢
    rw [← hc, ih (by omega)]
    linear_combination Hm (p * p) m * psq p - p * hinv

private lemma neg_choose_z {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : k < p) :
    (-1 : ZMod (p * p)) ^ k * (((p - 1).choose k : ℕ) : ZMod (p * p)) = 1 - p * Hm (p * p) k := by
  induction k with
  | zero => simp [Hm]
  | succ k ih =>
    have hinv := inv_k hp k.succ_ne_zero hk
    have hc := congrArg (Nat.cast (R := ZMod (p * p))) (Nat.choose_succ_right_eq (p - 1) k)
    apply (IsUnit.of_mul_eq_one _ hinv).mul_right_cancel
    rw [Hm_succ, pow_succ]
    rw [Nat.sub_sub, add_comm 1] at hc
    push_cast [Nat.cast_sub hk.le] at hc hinv ⊢
    linear_combination (-(-1) ^ k) * hc - (p - (k + 1)) * ih (by omega) + p * hinv +
      Hm (p * p) k * psq p

private lemma key_e {p : ℕ} (hp : p.Prime) (m : ℕ) (hm : m + 1 < p) :
    ∃ e : ℕ, (p + m).choose (m + 1) = p * e ∧
      (e : ZMod (p * p)) * ((m + 1 : ℕ) : ZMod (p * p)) = 1 + p * Hm (p * p) m := by
  have hN := Nat.choose_succ_right_eq (p + m) m
  rw [Nat.add_sub_cancel] at hN
  obtain ⟨e, he⟩ : p ∣ (p + m).choose (m + 1) := by
    convert hp.dvd_choose_add hm (b := p - 1) (by omega) (by omega) using 2
    omega
  refine ⟨e, he, ?_⟩
  rw [← choose_add_z hp m (by omega), ← Nat.cast_mul]
  exact congrArg _ (Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← mul_assoc, ← he, hN, mul_comm]))

private lemma sum_inv_pow_p (p j : ℕ) [Fact p.Prime] (hj0 : j ≠ 0) (hj : j < p - 1) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ j = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
  have h : ∑ x : ZMod (n + 1), x⁻¹ ^ j = 0 :=
    (Equiv.sum_comp (Equiv.inv _) (· ^ j)).trans
      (FiniteField.sum_pow_lt_card_sub_one _ j (by rwa [ZMod.card]))
  have h' := Fin.sum_univ_eq_sum_range (fun k => ((k : ZMod (n + 1))⁻¹) ^ j) (n + 1)
  rw [sum_range_eq_add_Ico _ n.succ_pos, Nat.cast_zero, inv_zero, zero_pow hj0, zero_add] at h'
  rw [← h', ← h]
  exact sum_congr rfl fun x _ => congrArg (·⁻¹ ^ j : ZMod (n + 1) → _)
    (Fin.cast_val_eq_self x)

private lemma p_mul_sum_z {p : ℕ} [Fact p.Prime] {f : ℕ → ZMod (p * p)} {g : ℕ → ZMod p}
    (h : ∀ k ∈ Ico 1 p, ZMod.castHom (dvd_mul_right p p) (ZMod p) (f k) = g k)
    (hg : ∑ k ∈ Ico 1 p, g k = 0) : (p : ZMod (p * p)) * ∑ k ∈ Ico 1 p, f k = 0 := by
  rw [← sum_congr rfl h, ← map_sum] at hg
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (∑ k ∈ Ico 1 p, f k)
  rw [← hn, map_natCast, ZMod.natCast_eq_zero_iff] at hg
  rw [← hn, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact mul_dvd_mul_left p hg

private lemma cast_inv_z {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0) (hkp : k < p) :
    ZMod.castHom (dvd_mul_right p p) (ZMod p) (k : ZMod (p * p))⁻¹ = (k : ZMod p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← map_natCast (ZMod.castHom (dvd_mul_right p p) (ZMod p)), ← map_mul,
    inv_k Fact.out hk hkp, map_one]

private lemma refl_Ico {M : Type*} [AddCommMonoid M] (p : ℕ) (F : ℕ → M) :
    ∑ k ∈ Ico 1 p, F (p - k) = ∑ k ∈ Ico 1 p, F k := by
  simpa using sum_Ico_reflect F 1 p.le_succ

private lemma sum3H {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, ((k : ZMod p)⁻¹) ^ 3 * Hm p (k - 1) = 0 := by
  have hH : Hm p (p - 1) = 0 := by
    rw [Hm, Nat.sub_add_cancel (show 1 ≤ p by omega)]
    simpa using sum_inv_pow_p p 1 one_ne_zero (by omega)
  have hG : ∀ m < p, Hm p (p - 1 - m) = Hm p m := by
    intro m hm
    induction m with
    | zero => simpa [Hm] using hH
    | succ m ih =>
      rw [Hm_succ p m, ← ih (by omega), show p - 1 - m = p - 1 - (m + 1) + 1 by omega,
        Hm_succ p (p - 1 - (m + 1)), show p - 1 - (m + 1) + 1 = p - (m + 1) by omega,
        Nat.cast_sub hm.le, ZMod.natCast_self, zero_sub, inv_neg, neg_add_cancel_right]
  apply (mul_eq_zero.mp _).resolve_left
    (Ring.two_ne_zero (R := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega))
  rw [two_mul]
  nth_rw 1 [← refl_Ico]
  rw [← sum_add_distrib, ← neg_eq_zero.mpr (sum_inv_pow_p p 4 (by omega) (by omega)),
    ← sum_neg_distrib]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show p - (j + 1) - 1 = p - 1 - (j + 1) by omega, hG _ hk.2, Nat.cast_sub hk.2.le,
    ZMod.natCast_self, zero_sub, inv_neg, Hm_succ, Nat.add_sub_cancel]
  ring

private lemma sum_terms {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∑ k ∈ Ico 1 p, (((k : ZMod (p * p))⁻¹) ^ 3 - p * ((k : ZMod (p * p))⁻¹) ^ 4 +
      p * (((k : ZMod (p * p))⁻¹) ^ 3 * Hm (p * p) (k - 1))) = 0 := by
  have hp : p.Prime := Fact.out
  have hF : (p : ZMod (p * p)) * ∑ k ∈ Ico 1 p, ((k : ZMod (p * p))⁻¹) ^ 4 = 0 :=
    p_mul_sum_z (fun k hk => by rw [mem_Ico] at hk; rw [map_pow, cast_inv_z (by omega) hk.2])
      (sum_inv_pow_p p 4 (by omega) (by omega))
  have hG : (p : ZMod (p * p)) *
      ∑ k ∈ Ico 1 p, ((k : ZMod (p * p))⁻¹) ^ 3 * Hm (p * p) (k - 1) = 0 :=
    p_mul_sum_z (fun k hk => by
      rw [mem_Ico] at hk
      rw [map_mul, map_pow, cast_inv_z (by omega) hk.2, Hm, Hm, map_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [mem_Ico] at hi
      exact cast_inv_z (by omega) (by omega)) (sum3H hp7)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hF, hG, sub_zero, add_zero]
  apply (IsUnit.of_mul_eq_one _ (inv_k hp two_ne_zero (show 2 < p by omega))).mul_right_eq_zero.mp
  rw [Nat.cast_two, two_mul]
  nth_rw 2 [← refl_Ico]
  rw [← sum_add_distrib, ← mul_zero (-3 : ZMod (p * p)), ← hF, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  have h1 := inv_k hp (k := k) (by omega) hk.2
  generalize (k : ZMod (p * p))⁻¹ = u at h1 ⊢
  have hv : ((p - k : ℕ) : ZMod (p * p))⁻¹ = -u - p * u ^ 2 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by
      rw [Nat.cast_sub hk.2.le]
      linear_combination (1 + p * u) * h1 - u ^ 2 * psq p)
  rw [hv]
  linear_combination (-(3 * u ^ 5 + p * u ^ 6)) * psq p

private lemma num_dvd_z {p D : ℕ} (q : ℚ) (N : ℤ) (hD : p.Coprime D)
    (hq : q * D = (p : ℚ) ^ 4 * N) : (p : ℤ) ^ 4 ∣ q.num := by
  have h : q.num * D = (p : ℤ) ^ 4 * (N * q.den) := by
    rw [← @Int.cast_inj ℚ]
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination (q.den : ℚ) * hq
  exact (Nat.isCoprime_iff_coprime.mpr hD).pow_left.dvd_of_dvd_mul_right ⟨_, h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a357560.main := by
  intro p hp hp7
  have : Fact p.Prime := ⟨hp⟩
  -- each term of `s (p-1) * (p-1)!` is `p^2` times an integer `t`, known modulo `p^2`
  have key : ∀ k ∈ Ico 1 p, ∃ t : ℤ,
      (t : ZMod (p * p)) = (p - 1).factorial * (((k : ZMod (p * p))⁻¹) ^ 3 -
        p * ((k : ZMod (p * p))⁻¹) ^ 4 + p * (((k : ZMod (p * p))⁻¹) ^ 3 * Hm (p * p) (k - 1))) ∧
      (-1 : ℚ) ^ (p - 1 + k) * (1 / (k : ℚ)) * ((p - 1).choose k : ℚ) *
        ((p - 1 + k).choose k : ℚ) ^ 2 * (p - 1).factorial = (p : ℚ) ^ 2 * t := by
    intro k hk
    rw [mem_Ico] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨e, he, he'⟩ := key_e hp m hk.2
    obtain ⟨c, hc⟩ := Nat.dvd_factorial m.succ_pos (show m + 1 ≤ p - 1 by omega)
    refine ⟨c * ((-1) ^ (p - 1 + (m + 1)) * (p - 1).choose (m + 1)) * e ^ 2, ?_, ?_⟩
    · have h1 := inv_k hp m.succ_ne_zero hk.2
      have h3 := neg_choose_z hp (m + 1) hk.2
      rw [Hm_succ] at h3
      rw [Nat.add_sub_cancel, hc]
      push_cast [-Nat.cast_add, -Nat.cast_succ]
      rw [pow_add, (hp.even_sub_one (by omega)).neg_one_pow, one_mul, h3]
      generalize ((m + 1 : ℕ) : ZMod (p * p))⁻¹ = u at h1 ⊢
      rw [show (e : ZMod (p * p)) = u * (1 + p * Hm (p * p) m) by
        linear_combination u * he' - (e : ZMod (p * p)) * h1]
      generalize Hm (p * p) m = w
      linear_combination (-(c * u ^ 2 * (w ^ 2 + 2 * w * u + p * w ^ 3 + p * w ^ 2 * u))) * psq p -
        c * (u ^ 2 - p * u ^ 3 + p * u ^ 2 * w) * h1
    · rw [show p - 1 + (m + 1) = p + m by omega, he, hc]
      push_cast
      field_simp
  choose! t h1 h2 using key
  obtain ⟨N, hN⟩ : ((p * p : ℕ) : ℤ) ∣ ∑ k ∈ Ico 1 p, t k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum, sum_congr rfl h1, ← mul_sum,
      sum_terms hp7, mul_zero]
  refine num_dvd_z _ N (hp.coprime_factorial_of_lt (show p - 1 < p by omega)) ?_
  show (∑ k ∈ Ico 1 p, _) * _ = _
  rw [sum_mul, sum_congr rfl h2, ← mul_sum, ← Int.cast_sum, hN]
  push_cast
  ring

end
