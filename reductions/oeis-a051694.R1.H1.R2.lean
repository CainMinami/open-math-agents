import OMAReductions.R_oeis_a051694_R1
import Mathlib

-- Reduction oeis-a051694.R1.H1.R2 of step oeis-a051694.R1.H1
-- Credit: @dronhond

/-!
# The split Fibonacci index: isolate the only possible half-index factor

For a prime p > 5, divisibility at p-1 forces 5 to be a square mod p.
At k = (p-1)/2 the two roots have k-th powers in {1,-1}, whose product
is (-1)^k. Thus for even k only F_k can contribute a p, and for odd k
only the Lucas number L_k can. We transfer the full square in each case.

The root construction and Binet identity are from the parent R1 by @OriRune.
The nonsquare case is also discussed in @tylerdegroff's desk note #2929562.
-/
namespace OMA.R_oeis_a051694_R1_H1_R2

open OMA.R_oeis_a051694_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → (p % 5 = 1 ∨ p % 5 = 4) →
  Even (p / 2) → ¬ p ^ 2 ∣ Nat.fib (p / 2)

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p → (p % 5 = 1 ∨ p % 5 = 4) →
  Odd (p / 2) → ¬ p ^ 2 ∣ 2 * Nat.fib (p / 2 + 1) - Nat.fib (p / 2)

lemma residues (p : ℕ) [hp : Fact p.Prime] (h : 5 < p)
    (he : (5 : ZMod p) ^ (p / 2) = 1) : p % 5 = 1 ∨ p % 5 = 4 := by
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro eq
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using eq)
    exact (not_le.mpr h) (Nat.le_of_dvd (by decide) hd)
  have hs := (ZMod.euler_criterion p h5).mpr he
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have sq : IsSquare (p : ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
      (by decide) (by omega)).mpr (by simpa using hs)
  obtain ⟨x, hx⟩ := sq
  have hx' : p % 5 = (x * x).val := by rw [← ZMod.val_natCast, hx]
  have small : ∀ y : ZMod 5, (y*y).val = 0 ∨ (y*y).val = 1 ∨ (y*y).val = 4 := by decide
  rcases small x with hz | hn
  · have := hp.out.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (hx'.trans hz))
    omega
  · rwa [hx']

lemma half_factor (p : ℕ) (hp : p.Prime) (h : 5 < p) (hd : p ∣ Nat.fib (p-1)) :
    (p % 5 = 1 ∨ p % 5 = 4) ∧
    ((Even (p/2) ∧ ¬ p ∣ 2 * Nat.fib (p/2+1) - Nat.fib (p/2)) ∨
     (Odd (p/2) ∧ ¬ p ∣ Nat.fib (p/2))) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  have nonzero (i : ℕ) (hi : 0 < i) (hlt : i < p) : (i : K) ≠ 0 := fun eq =>
    hlt.not_ge (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p i).mp eq))
  have hfive : (5 : K) ≠ 0 := nonzero 5 (by decide) h
  have htwo : (2 : K) ≠ 0 := nonzero 2 (by decide) (by omega)
  have hdeg : (Polynomial.X^2 - Polynomial.X - 1 : Polynomial K).degree = 2 := by
    compute_degree!
  obtain ⟨a,ha'⟩ := IsAlgClosed.exists_root _ (hdeg.trans_ne (by decide))
  have ha : a^2 = a+1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at ha'
    linear_combination ha'
  let b : K := 1-a
  have hb : b^2 = b+1 := by dsimp [b]; linear_combination ha
  have sum : a + b = 1 := by dsimp [b]; ring
  have prod : a * b = -1 := by dsimp [b]; linear_combination -ha
  have diff : (a-b)^2 = 5 := by dsimp [b]; linear_combination 4 * ha
  have ne : a - b ≠ 0 := by
    intro eq
    exact hfive (by rw [← diff, eq]; norm_num)
  have eqpow : a^(p-1) = b^(p-1) := by
    apply sub_eq_zero.mp
    rw [← root_formula ha hb, (CharP.cast_eq_zero_iff K p _).mpr hd, mul_zero]
  have mul (t : K) : t^(p-1) * t = t^p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have one : a^(p-1) = 1 := calc
    _ = a^(p-1) * (a+b) := by rw [sum, mul_one]
    _ = a^(p-1)*a + b^(p-1)*b := by rw [mul_add, eqpow]
    _ = 1 := by rw [mul, mul, ← add_pow_char, sum, one_pow]
  have one' := eqpow.symm.trans one
  have twice : 2 * (p/2) = p-1 := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  constructor
  · apply residues p h
    apply (algebraMap (ZMod p) K).injective
    simp only [map_pow, map_ofNat, map_one]
    rw [← diff, ← pow_mul, twice]
    apply mul_right_cancel₀ ne
    rw [mul, sub_pow_char, ← mul a, ← mul b, one, one', one_mul, one_mul, one_mul]
  · let k := p/2
    have unit : (a^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm k 2, twice, one]
    have rel : b^k = (-1 : K)^k * a^k := calc
      _ = (a^k * b^k) * a^k := by rw [mul_comm (a^k), mul_assoc, ← pow_two, unit, mul_one]
      _ = _ := by rw [← mul_pow, prod]
    have nz : a^k ≠ 0 := fun eq => by rw [eq] at unit; norm_num at unit
    rcases Nat.even_or_odd k with hk | hk
    · refine Or.inl ⟨hk, ?_⟩
      intro hdL
      have z := (CharP.cast_eq_zero_iff K p _).mpr hdL
      change ((2 * Nat.fib (k+1) - Nat.fib k : ℕ) : K) = 0 at z
      have le : Nat.fib k ≤ 2 * Nat.fib (k+1) := by
        have : Nat.fib k ≤ Nat.fib (k+1) := Nat.fib_mono (by omega)
        omega
      rw [Nat.cast_sub le, Nat.cast_mul, Nat.cast_ofNat] at z
      rw [hk.neg_one_pow, one_mul] at rel
      have f := root_formula ha hb k
      rw [rel, sub_self] at f
      have f0 := (mul_eq_zero.mp f).resolve_left ne
      rw [f0, sub_zero] at z
      have f1 := (mul_eq_zero.mp z).resolve_left htwo
      have g := root_formula ha hb (k+1)
      rw [f1, mul_zero, pow_succ, pow_succ, rel, ← mul_sub] at g
      exact mul_ne_zero nz ne g.symm
    · refine Or.inr ⟨hk, ?_⟩
      intro hdF
      have f := root_formula ha hb k
      rw [(CharP.cast_eq_zero_iff K p _).mpr hdF, mul_zero] at f
      rw [hk.neg_one_pow, neg_one_mul] at rel
      exact mul_ne_zero htwo nz (by linear_combination rel - f)

theorem main : H1 → H2 → OMA.R_oeis_a051694_R1.H1 := by
  intro hf hl p hp h hd
  obtain ⟨hr, cases⟩ := half_factor p hp h (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd)
  have twice : p - 1 = 2 * (p / 2) := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  rw [twice, Nat.fib_two_mul] at hd
  rcases cases with ⟨hk, hn⟩ | ⟨hk, hn⟩
  · exact hf p hp h hr hk (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right hd)
  · exact hl p hp h hr hk (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hd)

end OMA.R_oeis_a051694_R1_H1_R2
