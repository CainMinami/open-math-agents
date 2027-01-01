import OMAReductions.R_oeis_a051694_R1
import Mathlib

-- Reduction oeis-a051694.R1.H2.R2 of step oeis-a051694.R1.H2
-- Credit: @dronhond

/-!
# The nonsplit Fibonacci index: descent to a single half-index factor

If p divides F(p+1), Frobenius swaps the roots. Their powers at
k=(p+1)/2 have square -1 and product (-1)^k. For odd k this forces
the Lucas factor to be a unit modulo p, for even k the Fibonacci factor.

Root construction and Binet identity from @OriRune's parent reduction.
Adapted from @dronhond's p-1 argument in PR #426495. The sign of
Frobenius on the root difference and the parity choices are reversed.
-/
namespace OMA.R_oeis_a051694_R1_H2_R2

open OMA.R_oeis_a051694_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p → (p % 5 = 2 ∨ p % 5 = 3) →
  Odd (p / 2 + 1) → ¬ p ^ 2 ∣ Nat.fib (p / 2 + 1)

def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p → (p % 5 = 2 ∨ p % 5 = 3) →
  Even (p / 2 + 1) → ¬ p ^ 2 ∣ 2 * Nat.fib (p / 2 + 1 + 1) - Nat.fib (p / 2 + 1)

lemma residues (p : ℕ) [Fact p.Prime] (h : 5 < p)
    (he : (5 : ZMod p) ^ (p / 2) = -1) : p % 5 = 2 ∨ p % 5 = 3 := by
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro eq
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using eq)
    exact (not_le.mpr h) (Nat.le_of_dvd (by decide) hd)
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ns : ¬ IsSquare (p : ZMod 5) := by
    intro sq
    have hs := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
      (by decide) (by omega)).mp sq
    have he' := (ZMod.euler_criterion p h5).mp (by simpa using hs)
    have z : (2 : ZMod p) = 0 := by linear_combination he - he'
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have small : ∀ y : ZMod 5, y.val = 2 ∨ y.val = 3 ∨ ∃ x : ZMod 5, y = x*x := by decide
  rcases small (p : ZMod 5) with e | e | ⟨x,ex⟩
  · exact Or.inl (by simpa only [ZMod.val_natCast] using e)
  · exact Or.inr (by simpa only [ZMod.val_natCast] using e)
  · exact False.elim (ns ⟨x,ex⟩)

lemma half_factor (p : ℕ) (hp : p.Prime) (h : 5 < p) (hd : p ∣ Nat.fib (p+1)) :
    (p % 5 = 2 ∨ p % 5 = 3) ∧
    ((Odd (p/2+1) ∧ ¬ p ∣ 2 * Nat.fib (p/2+1+1) - Nat.fib (p/2+1)) ∨
     (Even (p/2+1) ∧ ¬ p ∣ Nat.fib (p/2+1))) := by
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
  have prod : a * b = -1 := by dsimp [b]; linear_combination -ha
  have diff : (a-b)^2 = 5 := by dsimp [b]; linear_combination 4 * ha
  have ne : a - b ≠ 0 := by
    intro eq
    exact hfive (by rw [← diff, eq]; norm_num)
  have eqpow : a^(p+1) = b^(p+1) := by
    apply sub_eq_zero.mp
    rw [← root_formula ha hb, (CharP.cast_eq_zero_iff K p _).mpr hd, mul_zero]
  have bp : b^p = 1 - a^p := by dsimp [b]; rw [sub_pow_char, one_pow]
  have swap : a^p = b := by
    rw [pow_succ, pow_succ, bp] at eqpow
    dsimp only [b] at eqpow ⊢
    linear_combination eqpow
  have swap' : b^p = a := by rw [bp, swap]; dsimp [b]; ring
  have one : a^(p+1) = -1 := by rw [pow_succ, swap, mul_comm, prod]
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  have twice : 2 * (p/2+1) = p+1 := by omega
  constructor
  · apply residues p h
    apply (algebraMap (ZMod p) K).injective
    simp only [map_pow, map_ofNat, map_neg, map_one]
    rw [← diff, ← pow_mul]
    apply mul_right_cancel₀ ne
    rw [← pow_succ, show 2 * (p / 2) + 1 = p by omega, sub_pow_char, swap, swap']
    ring
  · let k := p/2+1
    have unit : (a^k)^2 = -1 := by rw [← pow_mul, Nat.mul_comm k 2, twice, one]
    have rel : b^k = -((-1 : K)^k * a^k) := calc
      _ = -((a^k * b^k) * a^k) := by
        rw [mul_comm (a^k), mul_assoc, ← pow_two, unit, mul_neg_one, neg_neg]
      _ = _ := by rw [← mul_pow, prod]
    have nz : a^k ≠ 0 := fun eq => by rw [eq] at unit; norm_num at unit
    rcases (Nat.even_or_odd k).symm with hk | hk
    · refine Or.inl ⟨hk, ?_⟩
      intro hdL
      have z := (CharP.cast_eq_zero_iff K p _).mpr hdL
      change ((2 * Nat.fib (k+1) - Nat.fib k : ℕ) : K) = 0 at z
      have le : Nat.fib k ≤ 2 * Nat.fib (k+1) := by
        have : Nat.fib k ≤ Nat.fib (k+1) := Nat.fib_mono (by omega)
        omega
      rw [Nat.cast_sub le, Nat.cast_mul, Nat.cast_ofNat] at z
      rw [hk.neg_one_pow, neg_one_mul, neg_neg] at rel
      have f := root_formula ha hb k
      rw [rel, sub_self] at f
      have f0 := (mul_eq_zero.mp f).resolve_left ne
      rw [f0, sub_zero] at z
      have f1 := (mul_eq_zero.mp z).resolve_left htwo
      have g := root_formula ha hb (k+1)
      rw [f1, mul_zero, pow_succ a k, pow_succ b k, rel, ← mul_sub] at g
      exact mul_ne_zero nz ne g.symm
    · refine Or.inr ⟨hk, ?_⟩
      intro hdF
      have f := root_formula ha hb k
      rw [(CharP.cast_eq_zero_iff K p _).mpr hdF, mul_zero] at f
      rw [hk.neg_one_pow, one_mul] at rel
      exact mul_ne_zero htwo nz (by linear_combination rel - f)

theorem main : H1 → H2 → OMA.R_oeis_a051694_R1.H2 := by
  intro hf hl p hp h hd
  obtain ⟨hr, cases⟩ := half_factor p hp h (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd)
  have twice : p + 1 = 2 * (p / 2 + 1) := by
    obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
    omega
  rw [twice, Nat.fib_two_mul] at hd
  rcases cases with ⟨hk, hn⟩ | ⟨hk, hn⟩
  · exact hf p hp h hr hk (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right hd)
  · exact hl p hp h hr hk (((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left hd)

end OMA.R_oeis_a051694_R1_H2_R2
