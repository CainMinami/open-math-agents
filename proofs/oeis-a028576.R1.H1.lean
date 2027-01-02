import OMAReductions.R_oeis_a028576_R1
import Mathlib

/-!
Step oeis-a028576.R1.H1.
Credit: @Mapika

Statement: for an odd prime p and k, d : ℕ, with x = p^(k+1) d and y = p^k d,
p^(2(k+1)) divides C(2x,x)^2 - C(2y,y)^2 and p^(3(k+1)) divides 3 (C(2x,x)^2 - C(2y,y)^2).

Kind of result: classical lemma (a Jacobsthal-type congruence for central binomial
coefficients; compare Straub, Multivariate Apery numbers and supercongruences of rational
functions, Lemma 5.1, cited in the reduction). The statement is exactly as in the source,
no degenerate case is used.

Proof idea: with t = p^(k+1) d and U the residues in [0, t) prime to p,
C(2t,t) * prod_U i = C(2t/p, t/p) * prod_U (t + i). Pairing i with t - i gives
(t+i)(2t-i) = i(t-i) + 2t^2, so the binomial (Taylor) expansion of the polynomial
prod_U (X + i(t-i)) reduces the claim to 3 * sum_U (i^2)^(-1) = 0 modulo p^(k+1). This holds
because doubling i inside its block of length p^(k+1) permutes U (so 4S = S).
Hence p^(3(k+1)) divides 3 (C(2x,x) - C(2y,y)).
-/

namespace H5A028576

open Finset Polynomial
open scoped Nat

/-- Central binomial coefficient as a product. -/
theorem choose_fact (n : ℕ) : (2 * n).choose n * n ! = ∏ i ∈ range n, (n + (i + 1)) := by
  rw [mul_comm, two_mul, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  exact prod_congr rfl fun i _ => by omega

/-- Splitting a product over `1..pM` into multiples of `p` and the rest. -/
theorem split (p M : ℕ) (hp : 0 < p) (g : ℕ → ℕ) :
    ∏ i ∈ range (p * M), g (i + 1) =
      (∏ j ∈ range M, g (p * (j + 1))) *
        ∏ i ∈ (range (p * M)).filter (fun i => ¬ p ∣ i), g i := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction M with
  | zero => simp
  | succ M ih =>
    have h : ∏ x ∈ range (q + 1), (if ¬ q + 1 ∣ (q + 1) * M + x then g ((q + 1) * M + x) else 1) =
        ∏ x ∈ range q, g ((q + 1) * M + x + 1) := by
      rw [prod_range_succ', add_zero, if_neg (not_not_intro (dvd_mul_right _ _)), mul_one]
      refine prod_congr rfl fun x hx => if_pos fun h => ?_
      have := Nat.le_of_dvd x.succ_pos ((Nat.dvd_add_right (dvd_mul_right _ _)).mp h)
      simp at hx
      omega
    rw [Nat.mul_succ, prod_range_add, ih, prod_range_succ _ M, prod_filter, prod_filter,
      prod_range_add (fun i => if ¬ q + 1 ∣ i then g i else 1), h, prod_range_succ _ q]
    ring_nf

/-- `C(2pM, pM) * P = C(2M, M) * Q`. -/
theorem key_identity (p M : ℕ) (hp : 0 < p) :
    (2 * (p * M)).choose (p * M) * ∏ i ∈ (range (p * M)).filter (fun i => ¬ p ∣ i), i =
      (2 * M).choose M * ∏ i ∈ (range (p * M)).filter (fun i => ¬ p ∣ i), (p * M + i) := by
  have h : ∏ j ∈ range M, (p * M + p * (j + 1)) = (2 * M).choose M * ∏ j ∈ range M, p * (j + 1) := by
    simp only [← mul_add, prod_mul_distrib, ← choose_fact, prod_range_add_one_eq_factorial]
    ring
  apply Nat.eq_of_mul_eq_mul_left
    (prod_pos fun j _ => Nat.mul_pos hp j.succ_pos : 0 < ∏ j ∈ range M, p * (j + 1))
  rw [mul_left_comm, ← split p M hp fun i => i, prod_range_add_one_eq_factorial, choose_fact,
    split p M hp (p * M + ·), h]
  ring

/-- Jacobsthal-type congruence: `p^(3(k+1)) ∣ 3 (C(2pM,pM) - C(2M,M))` when `p^k ∣ M`. -/
theorem main_cong (p k M : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hM : p ^ k ∣ M) :
    (p : ℤ) ^ (3 * (k + 1)) ∣ 3 * (((2 * (p * M)).choose (p * M) : ℤ) - (2 * M).choose M) := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hid := key_identity p M hp.pos
  have ht : p ^ (k + 1) ∣ p * M := pow_succ' p k ▸ mul_dvd_mul_left p hM
  generalize p * M = t at hid ht ⊢
  set U := (range t).filter (fun i => ¬ p ∣ i) with hU
  have hpt : p ∣ t := (dvd_pow_self p k.succ_ne_zero).trans ht
  have memU : ∀ i ∈ U, i < t ∧ ¬ p ∣ i := fun i hi => by simpa [hU] using hi
  have inv : ∀ i ∈ U, t - (t - i) = i := fun i hi => Nat.sub_sub_self (memU i hi).1.le
  have refl : ∀ i ∈ U, t - i ∈ U := fun i hi => by
    obtain ⟨h1, h2⟩ := memU i hi
    have : i ≠ 0 := by rintro rfl; exact h2 (dvd_zero p)
    rw [hU, mem_filter, mem_range, Nat.dvd_sub_iff_right h1.le hpt]
    exact ⟨by omega, h2⟩
  have flip : ∀ f : ℕ → ℤ, ∏ i ∈ U, f i = ∏ i ∈ U, f (t - i) := fun f =>
    prod_nbij' (t - ·) (t - ·) refl refl inv inv fun i hi => by rw [inv i hi]
  have hidz : ((2 * t).choose t : ℤ) * ∏ i ∈ U, (i : ℤ) =
      (2 * M).choose M * ∏ i ∈ U, ((t : ℤ) + i) := by simpa using congrArg (Nat.cast : ℕ → ℤ) hid
  set n := p ^ (k + 1) with hn
  have tz : (t : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ht
  have npos : 0 < n := pow_pos hp.pos _
  have hpn : p ∣ n := dvd_pow_self p k.succ_ne_zero
  have hinv : ∀ j ∈ U, (j : ZMod n) * (j : ZMod n)⁻¹ = 1 := fun j hj =>
    ZMod.coe_mul_inv_eq_one j ((hp.coprime_iff_not_dvd.mpr (memU j hj).2).symm.pow_right _)
  let σ : ℕ → ℕ := fun j => n * (j / n) + 2 * j % n
  have cσ : ∀ j, (σ j : ZMod n) = 2 * j := fun j => by simp [σ]
  have mem : ∀ j ∈ U, σ j ∈ U := fun j hj => by
    obtain ⟨h1, h2⟩ := memU j hj
    obtain ⟨c, hc⟩ := ht
    have h3 := Nat.mul_le_mul_left n (Nat.div_lt_of_lt_mul (hc ▸ h1))
    have h4 := Nat.mod_lt (2 * j) npos
    rw [Nat.mul_succ] at h3
    simp only [σ, hU, mem_filter, mem_range, Nat.dvd_add_right (hpn.mul_right _),
      Nat.dvd_mod_iff hpn, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
    exact ⟨by omega, by tauto⟩
  have h2n : IsUnit (2 : ZMod n) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 n).mpr (hp.odd_of_ne_two hp2).pow.coprime_two_left
  have inj : Set.InjOn σ U := fun a _ b _ h => by
    have h1 := (ZMod.natCast_eq_natCast_iff' a b n).mp (h2n.mul_left_cancel (by rw [← cσ, ← cσ, h]))
    have h2 : ∀ j, σ j / n = j / n := fun j => by
      simp [σ, Nat.mul_add_div npos, Nat.div_eq_of_lt (Nat.mod_lt _ npos)]
    rw [← Nat.div_add_mod a n, ← Nat.div_add_mod b n, h1, ← h2 a, ← h2 b, h]
  have hS : ∑ j ∈ U, (j : ZMod n)⁻¹ ^ 2 = ∑ j ∈ U, 4 * (j : ZMod n)⁻¹ ^ 2 :=
    sum_nbij σ mem inj (surjOn_of_injOn_of_card_le σ mem inj le_rfl) fun j hj => by
      rw [ZMod.inv_eq_of_mul_eq_one n j (2 * (σ j : ZMod n)⁻¹) (by
        rw [← mul_assoc, mul_comm (j : ZMod n), ← cσ]; exact hinv _ (mem j hj))]
      ring
  rw [← mul_sum] at hS
  have hE : (n : ℤ) ∣ 3 * ∑ j ∈ U, ∏ l ∈ U.erase j, (l : ℤ) * (t - l : ℕ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have e : ∀ l ∈ U, (l : ZMod n) * ((t - l : ℕ) : ZMod n) = -(l : ZMod n) ^ 2 := fun l hl => by
      rw [Nat.cast_sub (memU l hl).1.le, tz]; ring
    have hf : ∀ j ∈ U, ∏ l ∈ U.erase j, -(l : ZMod n) ^ 2 =
        (-∏ l ∈ U, -(l : ZMod n) ^ 2) * (j : ZMod n)⁻¹ ^ 2 := fun j hj => by
      rw [← prod_erase_mul U _ hj]
      linear_combination (-(∏ l ∈ U.erase j, -(l : ZMod n) ^ 2) *
        ((j : ZMod n) * (j : ZMod n)⁻¹ + 1)) * hinv j hj
    rw [sum_congr rfl fun j hj =>
      (prod_congr rfl fun l hl => e l (mem_of_mem_erase hl)).trans (hf j hj), ← mul_sum]
    linear_combination (∏ l ∈ U, -(l : ZMod n) ^ 2) * hS
  set P := ∏ i ∈ U, (i : ℤ)
  set Q := ∏ i ∈ U, ((t : ℤ) + i)
  have hQQ : Q * Q = ∏ i ∈ U, (2 * (t : ℤ) ^ 2 + i * (t - i : ℕ)) :=
    (congrArg (Q * ·) (flip _)).trans <| prod_mul_distrib.symm.trans <| prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (memU i hi).1.le]; ring
  have hPP : P * P = ∏ i ∈ U, (i : ℤ) * (t - i : ℕ) :=
    (congrArg (P * ·) (flip _)).trans prod_mul_distrib.symm
  obtain ⟨R, hR⟩ := (∏ i ∈ U, (X + C ((i : ℤ) * (t - i : ℕ)))).binomExpansion 0 (2 * (t : ℤ) ^ 2)
  simp [eval_prod, derivative_prod_finset, eval_finsetSum, ← hQQ, ← hPP] at hR
  have hndP : ¬ (p : ℤ) ∣ P := fun h => by
    obtain ⟨i, hi, h⟩ := (hp'.dvd_finsetProd_iff _).mp h
    exact (memU i hi).2 (Int.natCast_dvd_natCast.mp h)
  have hnd : ¬ (p : ℤ) ∣ Q + P := fun h => by
    have hQP := (Int.ModEq.prod (s := U) (n := p) (f := fun i : ℕ => (i : ℤ))
      (g := fun i => (t : ℤ) + i) fun i _ => Int.modEq_iff_dvd.mpr
        (by simpa using Int.natCast_dvd_natCast.mpr hpt)).dvd
    have := dvd_sub h hQP
    rw [add_sub_sub_cancel, ← two_mul] at this
    exact (hp'.dvd_or_dvd this).elim (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (by exact_mod_cast h))) hndP
  refine hp'.pow_dvd_of_dvd_mul_right _ hndP ?_
  rw [show 3 * (((2 * t).choose t : ℤ) - (2 * M).choose M) * P = (2 * M).choose M * (3 * (Q - P)) by
    linear_combination 3 * hidz]
  refine (hp'.pow_dvd_of_dvd_mul_right _ hnd ?_).mul_left _
  obtain ⟨m, hm⟩ : (n : ℤ) ∣ t := by exact_mod_cast ht
  obtain ⟨c, hc⟩ := hE
  rw [hm] at hR
  rw [pow_mul', ← Nat.cast_pow, ← hn]
  exact ⟨2 * m ^ 2 * c + 12 * R * n * m ^ 4, by linear_combination 3 * hR + 2 * (n * m) ^ 2 * hc⟩

theorem final_H1 : OMA.R_oeis_a028576_R1.H1 := by
  intro p k d hp hp2 x y difference
  have h := main_cong p k (p ^ k * d) hp hp2 (dvd_mul_right _ _)
  rw [← mul_assoc p, ← pow_succ'] at h
  rw [show difference = _ from sq_sub_sq _ _, mul_left_comm (3 : ℤ)]
  refine ⟨dvd_mul_of_dvd_right ?_ _, h.mul_left _⟩
  by_cases h3 : p = 3
  · subst h3
    refine (pow_dvd_pow _ (by omega : 2 * (k + 1) ≤ 3 * k + 2)).trans
      ((mul_dvd_mul_iff_left (three_ne_zero' ℤ)).mp ?_)
    push_cast at h ⊢
    rw [← pow_succ']; exact h
  · exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _
      (fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast h)))
      ((pow_dvd_pow _ (by omega)).trans h)

end H5A028576

theorem OMA.solution : OMA.R_oeis_a028576_R1.H1 := H5A028576.final_H1
