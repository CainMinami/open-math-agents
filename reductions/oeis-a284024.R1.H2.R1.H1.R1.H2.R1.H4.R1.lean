import OMAReductions.R_oeis_a284024_R1_H2_R1_H1_R1_H2_R1

namespace OMA.R_oeis_a284024_R1_H2_R1_H1_R1_H2_R1_H4_R1

open OMA.S_oeis_a284024 (cell)

/-- At odd times `t ≥ 35`, cell `(12, 7)` remains dead. -/
def H1 : Prop := ∀ t : ℕ, 35 ≤ t → t % 2 = 1 → cell 782 t 12 7 = false

/-- At odd times `t ≥ 35`, cell `(10, 7)` remains dead. -/
def H2 : Prop := ∀ t : ℕ, 35 ≤ t → t % 2 = 1 → cell 782 t 10 7 = false

/-- At odd times `t ≥ 35`, cell `(11, 8)` remains dead. -/
def H3 : Prop := ∀ t : ℕ, 35 ≤ t → t % 2 = 1 → cell 782 t 11 8 = false

/-- At odd times `t ≥ 35`, cell `(11, 6)` remains dead. -/
def H4 : Prop := ∀ t : ℕ, 35 ≤ t → t % 2 = 1 → cell 782 t 11 6 = false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a284024_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  let population (t : ℕ) (x y : ℤ) : ℕ :=
    (cell 782 t (x + 1) y).toNat + (cell 782 t (x - 1) y).toNat +
    (cell 782 t x (y + 1)).toNat + (cell 782 t x (y - 1)).toNat
  let birth (n : ℕ) : Bool := decide (n = 1 ∨ n = 4)
  let update (c : Bool) (n : ℕ) : Bool := birth n || (decide (n = 0) && c)
  have update_eq (c : Bool) (n : ℕ) (hn : n ≤ 4) :
      (782 : ℕ).testBit (c.toNat + 2 * n) = update c n := by
    interval_cases n <;> cases c <;> decide
  have update_idem (c : Bool) (n : ℕ) (hn : n ≤ 4) :
      update (update c n) n = update c n := by
    interval_cases n <;> cases c <;> decide
  have pop_le (t : ℕ) (x y : ℤ) : population t x y ≤ 4 := by
    have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
    unfold population
    have := bound (cell 782 t (x + 1) y)
    have := bound (cell 782 t (x - 1) y)
    have := bound (cell 782 t x (y + 1))
    have := bound (cell 782 t x (y - 1))
    omega
  have step (t : ℕ) (x y : ℤ) :
      cell 782 (t + 1) x y = update (cell 782 t x y) (population t x y) := by
    have h := update_eq (cell 782 t x y) (population t x y) (pop_le t x y)
    simpa [cell, population] using h
  have held (t : ℕ) (x y : ℤ) (h : ((t : ℤ) - x - y) % 2 = 0) :
      cell 782 (t + 1) x y = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      have off (u v : ℤ) (p : (u + v) % 2 = 1) : cell 782 0 u v = false := by
        have ne : ¬ (u = 0 ∧ v = 0) := by omega
        simp [cell, ne]
      rw [step]
      unfold population
      rw [off (x + 1) y (by omega), off (x - 1) y (by omega),
        off x (y + 1) (by omega), off x (y - 1) (by omega)]
      simp [update, birth]
    | succ t ih =>
      have pop : population (t + 1) x y = population t x y := by
        unfold population
        rw [ih (x + 1) y (by omega), ih (x - 1) y (by omega),
          ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
      rw [step (t + 1) x y, pop, step t x y]
      exact update_idem _ _ (pop_le t x y)
  let bitwiseStep (center east west north south : ℕ) : ℕ :=
    let horizontal := east ||| west
    let vertical := north ||| south
    let singleH := east ^^^ west
    let singleV := north ^^^ south
    let onlyH := singleH ^^^ (singleH &&& vertical)
    let onlyV := singleV ^^^ (singleV &&& horizontal)
    let allFour := east &&& west &&& north &&& south
    let isolated := center ^^^ (center &&& (horizontal ||| vertical))
    onlyH ||| onlyV ||| allFour ||| isolated
  have bitwiseStep_spec (c e w n s k : ℕ) :
      (bitwiseStep c e w n s).testBit k =
      (782 : ℕ).testBit ((c.testBit k).toNat + 2 *
        ((e.testBit k).toNat + (w.testBit k).toNat + (n.testBit k).toNat + (s.testBit k).toNat)) := by
    simp only [bitwiseStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases c.testBit k <;> cases e.testBit k <;> cases w.testBit k <;>
      cases n.testBit k <;> cases s.testBit k <;> decide
  let stepPacked (board : ℕ) : ℕ :=
    bitwiseStep board (board >>> 1) (board <<< 1) (board >>> 60) (board <<< 60)
  let packed (t : ℕ) : ℕ :=
    Nat.rec (motive := fun _ => ℕ) (2 ^ (41 * 60)) (fun _ b => stepPacked b) t
  have packed0 : packed 0 = 2 ^ (41 * 60) := rfl
  have packed_succ (t : ℕ) : packed (t + 1) = stepPacked (packed t) := rfl
  let pos (x y : ℤ) := ((y + 41) * 60 + x).toNat
  have packed_spec (t : ℕ) (x y : ℤ) (hx : x.natAbs + t < 60)
      (hy : (t : ℤ) ≤ y + 40) :
      (packed t).testBit (pos x y) = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      simp only [packed0, pos, cell, Nat.testBit_two_pow]
      congr 1
      apply propext
      omega
    | succ t ih =>
      rw [packed_succ]
      unfold stepPacked
      rw [bitwiseStep_spec]
      have east : 1 + pos x y = pos (x + 1) y := by unfold pos; omega
      have west : pos x y - 1 = pos (x - 1) y := by unfold pos; omega
      have north : 60 + pos x y = pos x (y + 1) := by unfold pos; omega
      have south : pos x y - 60 = pos x (y - 1) := by unfold pos; omega
      have low : 60 ≤ pos x y := by unfold pos; omega
      simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, east, west, north, south,
        decide_eq_true (show 1 ≤ pos x y by omega), decide_eq_true low, Bool.true_and]
      rw [ih x y (by omega) (by omega), ih (x + 1) y (by omega) (by omega),
        ih (x - 1) y (by omega) (by omega), ih x (y + 1) (by omega) (by omega),
        ih x (y - 1) (by omega) (by omega), cell]
  have base34 : cell 782 34 11 7 = false := by
    rw [← packed_spec 34 11 7 (by decide) (by decide)]
    decide +kernel
  have dead_even : ∀ k : ℕ, cell 782 (34 + 2 * k) 11 7 = false := by
    intro k
    induction k with
    | zero => simpa using base34
    | succ k ih =>
      have hheld : cell 782 (34 + 2 * k + 1) 11 7 = false := by
        rw [held (34 + 2 * k) 11 7 (by omega), ih]
      have h12_7 := h1 (34 + 2 * k + 1) (by omega) (by omega)
      have h10_7 := h2 (34 + 2 * k + 1) (by omega) (by omega)
      have h11_8 := h3 (34 + 2 * k + 1) (by omega) (by omega)
      have h11_6 := h4 (34 + 2 * k + 1) (by omega) (by omega)
      rw [show 34 + 2 * (k + 1) = (34 + 2 * k + 1) + 1 by omega, step, hheld]
      unfold population
      norm_num only
      rw [h12_7, h10_7, h11_8, h11_6]
      decide
  intro t ht hp
  have hdead := dead_even ((t - 34) / 2)
  rw [show 34 + 2 * ((t - 34) / 2) = t by omega] at hdead
  rintro ⟨htrue, _⟩
  rw [hdead] at htrue
  cases htrue

end OMA.R_oeis_a284024_R1_H2_R1_H1_R1_H2_R1_H4_R1
