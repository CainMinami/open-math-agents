import OMAReductions.R_oeis_a344620_R2_H1_R2

-- Reduction oeis-a344620.R2.H1.R2.H1.R1 of step oeis-a344620.R2.H1.R2.H1
-- Credit: @thatoneguy006

namespace OMA.R_oeis_a344620_R2_H1_R2_H1_R1

-- Source: https://oeis.org/A344620 (Zhi-Wei Sun).
-- The two finite tables cover 1833 of 2048 joint sign assignments.
-- Each coordinate is a square times at most three factors through 41.
-- A bit t q is true for a negative sign. The unit pads short products.
-- The coefficient 3 has negative sign throughout this branch.
-- With p > 828 the largest candidate gives 57^2 + 1 = 3250 < 4*p.

open OMA.SmallResidueTriples

-- The bit order, starting at the least significant bit, is [2, 5, 7, 11, 13, 17, 19, 29].
-- The 57 set bits mark assignments left over by a = [4, 5, 8, 12, 13, 17, 18, 21, 57].
def H1 : Prop :=
  ∀ t : ℕ → Bool, t 1 = false → t 3 = true →
    Nat.testBit 0x312100003133a82011413c3411130000116100000022a8881161b49400200000
      (1 * (t 2).toNat + 2 * (t 5).toNat + 4 * (t 7).toNat + 8 * (t 11).toNat + 16 * (t 13).toNat + 32 * (t 17).toNat + 64 * (t 19).toNat + 128 * (t 29).toNat) = true ∨
    (xor (xor (t 2) (t 1)) (t 1) = false ∧ xor (xor (t 3) (t 5)) (t 1) = false ∧ xor (xor (t 17) (t 1)) (t 1) = false) ∨
    (xor (xor (t 2) (t 5)) (t 1) = false ∧ xor (xor (t 2) (t 3)) (t 1) = false ∧ xor (xor (t 2) (t 13)) (t 1) = false) ∨
    (xor (xor (t 1) (t 1)) (t 1) = false ∧ xor (xor (t 7) (t 1)) (t 1) = false ∧ xor (xor (t 5) (t 13)) (t 1) = false) ∨
    (xor (xor (t 2) (t 3)) (t 1) = false ∧ xor (xor (t 11) (t 13)) (t 1) = false ∧ xor (xor (t 5) (t 29)) (t 1) = false) ∨
    (xor (xor (t 2) (t 13)) (t 1) = false ∧ xor (xor (t 2) (t 3)) (t 7) = false ∧ xor (xor (t 2) (t 5)) (t 17) = false) ∨
    (xor (xor (t 2) (t 17)) (t 1) = false ∧ xor (xor (t 2) (t 1)) (t 1) = false ∧ xor (xor (t 2) (t 5)) (t 29) = false) ∨
    (xor (xor (t 1) (t 1)) (t 1) = false ∧ xor (xor (t 17) (t 19)) (t 1) = false ∧ xor (xor (t 13) (t 1)) (t 1) = false) ∨
    (xor (xor (t 2) (t 3)) (t 7) = false ∧ xor (xor (t 2) (t 5)) (t 11) = false ∧ xor (xor (t 2) (t 13)) (t 17) = false) ∨
    (xor (xor (t 2) (t 3)) (t 19) = false ∧ xor (xor (t 7) (t 29)) (t 1) = false ∧ xor (xor (t 2) (t 5)) (t 13) = false)

-- The bit order, starting at the least significant bit, is [2, 5, 7, 11, 13, 19, 31, 37, 41].
-- The 252 set bits mark assignments left over by a = [9, 31, 32, 38, 41].
def H2 : Prop :=
  ∀ t : ℕ → Bool, t 1 = false → t 3 = true →
    Nat.testBit 0xffff7777ffff4444bbbbffffbbbbcccc7777ffff4444ffffffffbbbbccccbbbbea006200ea00400000aa00ea00aa00c86200ea004000ea0000ea00aa00c800aa
      (1 * (t 2).toNat + 2 * (t 5).toNat + 4 * (t 7).toNat + 8 * (t 11).toNat + 16 * (t 13).toNat + 32 * (t 19).toNat + 64 * (t 31).toNat + 128 * (t 37).toNat + 256 * (t 41).toNat) = true ∨
    (xor (xor (t 2) (t 1)) (t 1) = false ∧ xor (xor (t 5) (t 1)) (t 1) = false ∧ xor (xor (t 2) (t 41)) (t 1) = false) ∨
    (xor (xor (t 2) (t 31)) (t 1) = false ∧ xor (xor (t 3) (t 5)) (t 1) = false ∧ xor (xor (t 2) (t 13)) (t 37) = false) ∨
    (xor (xor (t 1) (t 1)) (t 1) = false ∧ xor (xor (t 3) (t 11)) (t 31) = false ∧ xor (xor (t 41) (t 1)) (t 1) = false) ∨
    (xor (xor (t 19) (t 1)) (t 1) = false ∧ xor (xor (t 3) (t 13)) (t 37) = false ∧ xor (xor (t 5) (t 1)) (t 1) = false) ∨
    (xor (xor (t 2) (t 41)) (t 1) = false ∧ xor (xor (t 3) (t 5)) (t 7) = false ∧ xor (xor (t 2) (t 1)) (t 1) = false)

-- Only the intersection of the two exceptional tables remains.
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 828 < p → jacobiSym 3 p ≠ 1 →
    let t := fun q : ℕ => decide (jacobiSym q p = -1)
    Nat.testBit 0x312100003133a82011413c3411130000116100000022a8881161b49400200000
      (1 * (t 2).toNat + 2 * (t 5).toNat + 4 * (t 7).toNat + 8 * (t 11).toNat + 16 * (t 13).toNat + 32 * (t 17).toNat + 64 * (t 19).toNat + 128 * (t 29).toNat) = true →
    Nat.testBit 0xffff7777ffff4444bbbbffffbbbbcccc7777ffff4444ffffffffbbbbccccbbbbea006200ea00400000aa00ea00aa00c86200ea004000ea0000ea00aa00c800aa
      (1 * (t 2).toNat + 2 * (t 5).toNat + 4 * (t 7).toNat + 8 * (t 11).toNat + 16 * (t 13).toNat + 32 * (t 19).toNat + 64 * (t 31).toNat + 128 * (t 37).toNat + 256 * (t 41).toNat) = true →
    ∃ a : ℕ, 2 ≤ a ∧ a^2+1 < 4*p ∧ jacobiSym (2*a : ℕ) p = 1 ∧
      jacobiSym (a^2-1 : ℕ) p = 1 ∧ jacobiSym (a^2+1 : ℕ) p = 1

-- Use the parent reduction's small_symbol for the sign dichotomy.
set_option maxHeartbeats 800000 in
lemma liftParity {p : ℕ} (hp : p.Prime) (pp : 828 < p) (s u v w : ℕ)
    (h : (0 < s ∧ s ≤ 828) ∧ (0 < u ∧ u ≤ 828) ∧
      (0 < v ∧ v ≤ 828) ∧ (0 < w ∧ w ≤ 828))
    (e : xor (xor (decide (jacobiSym u p = -1)) (decide (jacobiSym v p = -1)))
      (decide (jacobiSym w p = -1)) = false) :
    jacobiSym (s^2*u*v*w : ℕ) p = 1 := by
  obtain ⟨hs,hu,hv,hw⟩ := h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left]
  rcases small_symbol hp pp hs.1 hs.2 with es | es <;>
    rcases small_symbol hp pp hu.1 hu.2 with eu | eu <;>
    rcases small_symbol hp pp hv.1 hv.2 with ev | ev <;>
    rcases small_symbol hp pp hw.1 hw.2 with ew | ew <;>
    simp [eu, ev, ew] at e <;> norm_num [es, eu, ev, ew]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a344620_R2_H1_R2.H1 := by
  intro h1 h2 h3 p hp pp hn
  let t := fun q : ℕ => decide (jacobiSym q p = -1)
  have ht : t 1 = false := by norm_num [t, jacobiSym.one_left]
  have ht' : t 3 = true := by
    have e := (small_symbol (q := 3) hp pp (by decide) (by decide)).resolve_left hn
    simpa [t] using e
  by_contra no
  apply no
  apply h3 p hp pp hn
  · rcases h1 t ht ht' with rem | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · exact rem
    · exact (no ⟨4, by decide, by omega,
        liftParity hp pp 2 2 1 1 (by decide) h0,
        liftParity hp pp 1 3 5 1 (by decide) h1,
        liftParity hp pp 1 17 1 1 (by decide) h2⟩).elim
    · exact (no ⟨5, by decide, by omega,
        liftParity hp pp 1 2 5 1 (by decide) h0,
        liftParity hp pp 2 2 3 1 (by decide) h1,
        liftParity hp pp 1 2 13 1 (by decide) h2⟩).elim
    · exact (no ⟨8, by decide, by omega,
        liftParity hp pp 4 1 1 1 (by decide) h0,
        liftParity hp pp 3 7 1 1 (by decide) h1,
        liftParity hp pp 1 5 13 1 (by decide) h2⟩).elim
    · exact (no ⟨12, by decide, by omega,
        liftParity hp pp 2 2 3 1 (by decide) h0,
        liftParity hp pp 1 11 13 1 (by decide) h1,
        liftParity hp pp 1 5 29 1 (by decide) h2⟩).elim
    · exact (no ⟨13, by decide, by omega,
        liftParity hp pp 1 2 13 1 (by decide) h0,
        liftParity hp pp 2 2 3 7 (by decide) h1,
        liftParity hp pp 1 2 5 17 (by decide) h2⟩).elim
    · exact (no ⟨17, by decide, by omega,
        liftParity hp pp 1 2 17 1 (by decide) h0,
        liftParity hp pp 12 2 1 1 (by decide) h1,
        liftParity hp pp 1 2 5 29 (by decide) h2⟩).elim
    · exact (no ⟨18, by decide, by omega,
        liftParity hp pp 6 1 1 1 (by decide) h0,
        liftParity hp pp 1 17 19 1 (by decide) h1,
        liftParity hp pp 5 13 1 1 (by decide) h2⟩).elim
    · exact (no ⟨21, by decide, by omega,
        liftParity hp pp 1 2 3 7 (by decide) h0,
        liftParity hp pp 2 2 5 11 (by decide) h1,
        liftParity hp pp 1 2 13 17 (by decide) h2⟩).elim
    · exact (no ⟨57, by decide, by omega,
        liftParity hp pp 1 2 3 19 (by decide) h0,
        liftParity hp pp 4 7 29 1 (by decide) h1,
        liftParity hp pp 5 2 5 13 (by decide) h2⟩).elim
  · rcases h2 t ht ht' with rem | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
    · exact rem
    · exact (no ⟨9, by decide, by omega,
        liftParity hp pp 3 2 1 1 (by decide) h0,
        liftParity hp pp 4 5 1 1 (by decide) h1,
        liftParity hp pp 1 2 41 1 (by decide) h2⟩).elim
    · exact (no ⟨31, by decide, by omega,
        liftParity hp pp 1 2 31 1 (by decide) h0,
        liftParity hp pp 8 3 5 1 (by decide) h1,
        liftParity hp pp 1 2 13 37 (by decide) h2⟩).elim
    · exact (no ⟨32, by decide, by omega,
        liftParity hp pp 8 1 1 1 (by decide) h0,
        liftParity hp pp 1 3 11 31 (by decide) h1,
        liftParity hp pp 5 41 1 1 (by decide) h2⟩).elim
    · exact (no ⟨38, by decide, by omega,
        liftParity hp pp 2 19 1 1 (by decide) h0,
        liftParity hp pp 1 3 13 37 (by decide) h1,
        liftParity hp pp 17 5 1 1 (by decide) h2⟩).elim
    · exact (no ⟨41, by decide, by omega,
        liftParity hp pp 1 2 41 1 (by decide) h0,
        liftParity hp pp 4 3 5 7 (by decide) h1,
        liftParity hp pp 29 2 1 1 (by decide) h2⟩).elim

end OMA.R_oeis_a344620_R2_H1_R2_H1_R1
