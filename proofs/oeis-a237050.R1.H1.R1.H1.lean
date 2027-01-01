import OMAReductions.R_oeis_a237050_R1_H1_R1
import Mathlib

/-!
Pigeonhole on a square of side floor(sqrt p) + 1. A collision yields a
nonzero multiple of p strictly between -p and 2p, hence exactly p.
-/

namespace SplitTwo

private lemma descent (x y : ℕ) (he : x^2 = 2*y^2) : x = 0 ∧ y = 0 := by
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hz : y = 0
    · simp [hz] at he
      exact ⟨he, hz⟩
    have hd : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (he.symm ▸ dvd_mul_right 2 (y^2))
    obtain ⟨k,rfl⟩ := hd
    have h' : y^2 = 2*k^2 := by nlinarith
    have hk : k < y := by
      by_contra! h
      have hy : 0 < y := Nat.pos_of_ne_zero hz
      nlinarith [Nat.pow_le_pow_left h 2]
    exact (hz (ih k hk y h').1).elim

private lemma small_sq {p : ℕ} (hp : p.Prime) {z : ℤ}
    (hz : -(p.sqrt : ℤ) ≤ z ∧ z ≤ p.sqrt) : z^2 < (p : ℤ) := by
  have hs : p.sqrt^2 < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le' _) ?_
    intro he
    have hdiv : p.sqrt ∣ p := ⟨p.sqrt, by rw [← sq]; exact he.symm⟩
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · rw [h] at he
      exact hp.ne_one (by simpa using he.symm)
    · rw [h] at he
      nlinarith [hp.one_lt]
  have h' : (p.sqrt : ℤ)^2 < p := by exact_mod_cast hs
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ (p.sqrt : ℤ)+z by omega)]

end SplitTwo

theorem OMA.solution : OMA.R_oeis_a237050_R1_H1_R1.H1 := by
  intro p hp hgt hr
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mpr hr
  let grid := Fin (p.sqrt + 1) × Fin (p.sqrt + 1)
  let f (q : grid) : ZMod p := (q.1.val : ZMod p) - r*q.2.val
  have hc : Fintype.card (ZMod p) < Fintype.card grid := by
    simpa [grid, sq] using Nat.lt_succ_sqrt' p
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x^2 < (p : ℤ) := SplitTwo.small_sq hp (by dsimp [x]; omega)
  have hy : y^2 < (p : ℤ) := SplitTwo.small_sq hp (by dsimp [y]; omega)
  have hf : (x : ZMod p) = r * (y : ZMod p) := by
    dsimp [x,y]
    push_cast
    dsimp [f] at he
    linear_combination he
  have hd : (p : ℤ) ∣ 2*y^2 - x^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hf, mul_pow, sq r, ← hr, sub_self]
  obtain ⟨k,hk⟩ := hd
  have hkp : k = 1 := by
    have h₁ : -1 < k := by
      by_contra! h
      nlinarith [sq_nonneg y, show (0 : ℤ) < p by omega]
    have h₂ : k < 2 := by
      by_contra! h
      nlinarith [sq_nonneg x, show (0 : ℤ) < p by omega]
    by_contra hn
    rw [show k = 0 by omega, mul_zero] at hk
    have hz : (x.natAbs : ℤ)^2 = 2*(y.natAbs : ℤ)^2 := by rw [Int.natAbs_sq, Int.natAbs_sq]; omega
    have h := SplitTwo.descent x.natAbs y.natAbs (by exact_mod_cast hz)
    simp only [Int.natAbs_eq_zero, x, y] at h
    exact hne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  rw [hkp, mul_one] at hk
  have heq : p + x.natAbs^2 = 2*y.natAbs^2 := by
    have h : (p : ℤ) + (x.natAbs : ℤ)^2 = 2*(y.natAbs : ℤ)^2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      omega
    exact_mod_cast h
  have hu : 0 < x.natAbs := by
    by_contra! h
    rw [show x.natAbs = 0 by omega] at heq
    have hod := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    norm_num at heq
    omega
  have hy' : y.natAbs^2 < p := by
    have hl : (y.natAbs : ℤ)^2 < p := by rwa [Int.natAbs_sq]
    exact_mod_cast hl
  have hlt : x.natAbs < y.natAbs := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_lt hlt
  refine ⟨x.natAbs, v+1, hu, by omega, ?_⟩
  rw [hv] at heq
  nlinarith
