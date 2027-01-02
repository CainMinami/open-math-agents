import OMAStatements.S_mse_141308
import Mathlib

-- Problem: Primality test for specific class of 3 * 2 ^ n + 1 (mse-141308)
-- The seeds are t ^ 3 - 3 * t for t = 37, 32, 12, 28.
--  * prime => test passes: t + 2 and t - 2 are quadratic non-residues modulo N (quadratic reciprocity),
--    so b + 1 / b = t has a root b in ZMod N that is not a square, and Euler's criterion gives
--    b ^ ((N - 1) / 2) = -1, which is the test for a = b ^ 3.
--  * test passes => prime: in an algebraic closure of ZMod q, for a prime factor q of N, a root of
--    X ^ 2 - s X + 1 has order 2 ^ n and Frobenius maps it to itself or to its inverse, so 2 ^ n divides
--    q - 1 or q + 1; this is impossible for the least prime factor of a composite N.

namespace OMA.P141308

open OMA.S_mse_141308 Polynomial


lemma S_eq {R : Type*} [CommRing R] {N s : ℕ} (f : ZMod N →+* R) {a b : R}
    (hab : a * b = 1) (hs : a + b = (s : R)) (i : ℕ) :
    f (S N s i) = a ^ 2 ^ i + b ^ 2 ^ i := by
  induction i with
  | zero => simp [S, hs]
  | succ i ih =>
    rw [S, map_sub, map_pow, ih, map_ofNat, pow_succ 2 i, pow_mul, pow_mul]
    linear_combination 2 * pow_mul_pow_eq_one (2 ^ i) hab

/-- A prime factor `q` of `N` for which the test passes satisfies `2 ^ n ≤ q + 1`. -/
lemma two_pow_le {N q n s : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) (hqN : q ∣ N) (hn : 2 ≤ n)
    (h0 : S N s (n - 2) = 0) : 2 ^ n ≤ q + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp at h0
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (-(s : AlgebraicClosure (ZMod q))) * X + C 1)
    (by rw [degree_quadratic one_ne_zero]; decide)
  simp at hα
  have hab : α * (s - α) = 1 := by linear_combination -hα
  have hS := S_eq (ZMod.castHom hqN _) hab (add_sub_cancel α _) m
  rw [h0, map_zero] at hS
  have hk : α ^ 2 ^ (m + 1) = -1 := by
    rw [pow_succ, pow_mul]
    linear_combination α ^ 2 ^ m * hS.symm - pow_mul_pow_eq_one (2 ^ m) hab
  have hord : orderOf α = 2 ^ (m + 2) := orderOf_eq_prime_pow
    (hk ▸ Ring.neg_one_ne_one_of_char_ne_two (by rwa [ringChar.eq _ q]))
    (by rw [pow_succ, pow_mul, hk, neg_one_sq])
  have hfrob := congrArg (frobenius _ q) hα
  simp at hfrob
  rw [frobenius_def] at hfrob
  have h : (α ^ q - α) * (α ^ q - (s - α)) = 0 := by linear_combination hfrob + hab
  have := hq.out.two_le
  rcases mul_eq_zero.mp h with h | h <;> rw [sub_eq_zero] at h
  · have : α ^ (q - 1) = 1 := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hab)
      (by rw [pow_sub_one_mul hq.out.ne_zero, h, one_mul])
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one this)
    omega
  · exact Nat.le_of_dvd (by omega)
      (hord ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_succ, h, mul_comm, hab]))

/-- Sufficiency. -/
lemma prime_of_S_zero {n s : ℕ} (hn : 3 ≤ n) (h0 : S (3 * 2 ^ n + 1) s (n - 2) = 0) :
    (3 * 2 ^ n + 1).Prime := by
  by_contra hNp
  have hT : 8 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
  have : Fact (3 * 2 ^ n + 1).minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hqq := Nat.minFac_sq_le_self (by omega) hNp
  have he := mul_pow_sub_one (by omega : n ≠ 0) 2
  have hle := two_pow_le (q := (3 * 2 ^ n + 1).minFac)
    (by rw [Ne, Nat.minFac_eq_two_iff]; omega) (Nat.minFac_dvd _) (by omega) h0
  nlinarith

/-- Necessity, given the two non-residues `t + 2` and `t - 2`. -/
lemma S_zero_aux {N n s : ℕ} [Fact N.Prime] (hN : N = 3 * 2 ^ n + 1) (hn : 2 ≤ n) (t : ℤ)
    (hs : (s : ZMod N) = t ^ 3 - 3 * t)
    (hu : jacobiSym (t + 2) N = -1) (hw : jacobiSym (t - 2) N = -1) :
    S N s (n - 2) = 0 := by
  have h2ne : (2 : ZMod N) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  obtain ⟨d, hd⟩ := ZMod.isSquare_of_jacobiSym_eq_one (p := N) (a := (t + 2) * (t - 2))
    (by simp [jacobiSym.mul_left, hu, hw])
  push_cast at hd
  have hββ : (t + d) / 2 * (t - (t + d) / 2) = (1 : ZMod N) := by
    field_simp
    linear_combination hd
  generalize (t + d) / 2 = β at hββ
  have hβ0 := left_ne_zero_of_mul_eq_one hββ
  have hE : β ^ (N / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one N hβ0).resolve_left <| mt (ZMod.euler_criterion N hβ0).mpr
      fun ⟨γ, hγ⟩ => ZMod.nonsquare_of_jacobiSym_eq_neg_one hu ⟨γ * (1 + t - β), by
        push_cast; linear_combination (1 + t - β) ^ 2 * hγ - (2 + t - β) * hββ⟩
  have hαα := pow_mul_pow_eq_one 3 hββ
  have hS := S_eq (RingHom.id _) hαα (s := s) (by rw [hs]; linear_combination -3 * t * hββ) (n - 2)
  have hx2 : ((β ^ 3) ^ 2 ^ (n - 2)) ^ 2 = -1 := by
    rw [← pow_mul, ← pow_mul, ← hE]
    have := pow_mul_pow_sub 2 hn
    congr 1; omega
  refine hS.trans ?_
  linear_combination ((t - β) ^ 3) ^ 2 ^ (n - 2) * hx2 -
    (β ^ 3) ^ 2 ^ (n - 2) * pow_mul_pow_eq_one (2 ^ (n - 2)) hαα

/-- Necessity. -/
lemma S_zero_of_prime {n : ℕ} (hn : 2 < n)
    (hres : n % 12 = 2 ∨ n % 12 = 6 ∨ n % 12 = 8 ∨ n % 12 = 10 ∨ n % 4 = 1)
    (hp : (3 * 2 ^ n + 1).Prime) : S (3 * 2 ^ n + 1) (seed n) (n - 2) = 0 := by
  have : Fact (3 * 2 ^ n + 1).Prime := ⟨hp⟩
  have he := pow_mul_pow_sub 2 (by omega : 3 ≤ n)
  have h2 : jacobiSym 2 (3 * 2 ^ n + 1) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_mod_eight,
      show (3 * 2 ^ n + 1) % 8 = 1 by omega]
    rfl
  -- the symbol of `2 ^ k * b`, with `b` odd and `d` a period of 2 modulo `b`
  have L (k b d r : ℕ) (h : n % d = r := by omega) (hb : Odd b := by decide)
      (hd : 2 ^ d ≡ 1 [MOD b] := by decide)
      (hc : jacobiSym (3 * 2 ^ r + 1 : ℕ) b = -1 := by norm_num) :
      jacobiSym (2 ^ k * b) (3 * 2 ^ n + 1) = -1 := by
    subst h
    have h' := (hd.pow (n / d)).mul_right (2 ^ (n % d))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h'
    rw [jacobiSym.mul_left, jacobiSym.pow_left, h2, one_pow, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hb (by omega)]
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr ((h'.mul_left 3).add_right 1))).trans hc
  unfold seed
  split_ifs with hA hB hC
  · exact S_zero_aux rfl (by omega) 37 (by norm_num) (L 0 39 12 8) (L 0 35 12 8)
  · rcases (by omega : n % 8 = 1 ∨ n % 8 = 5) with h | h <;>
      exact S_zero_aux rfl (by omega) 32 (by norm_num) (L 1 17 8 _ h) (L 1 15 4 1)
  · exact S_zero_aux rfl (by omega) 12 (by norm_num) (L 1 7 3 2) (L 1 5 4 2)
  · rcases (by omega : n % 12 = 6 ∨ n % 12 = 10) with h | h <;>
      exact S_zero_aux rfl (by omega) 28 (by norm_num) (L 1 15 4 2) (L 1 13 12 _ h)

end OMA.P141308

theorem OMA.solution : type_of% @OMA.S_mse_141308.main :=
  fun _ hn hres => ⟨OMA.P141308.S_zero_of_prime hn hres, OMA.P141308.prime_of_S_zero (by omega)⟩
