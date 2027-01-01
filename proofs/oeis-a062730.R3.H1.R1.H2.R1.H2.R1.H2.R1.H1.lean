import OMAReductions.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a062730.R3.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a062730.R3.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @damred


-- Clear the factorials common to two entries d columns apart.
private theorem ratio (r i j d : ℕ) (h : i+d = j) (hj : j ≤ r) :
    r.choose i * (r-i).descFactorial d = r.choose j * j.descFactorial d := by
  have e := Nat.factorial_mul_descFactorial (show d ≤ r-i by omega)
  have f := Nat.factorial_mul_descFactorial (show d ≤ j by omega)
  rw [show r-i-d = r-j by omega] at e
  rw [show j-d = i by omega] at f
  apply Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (r-j)))
  calc
    _ = r.choose i * i.factorial * ((r-j).factorial * (r-i).descFactorial d) := by ac_rfl
    _ = r.factorial := by rw [e, Nat.choose_mul_factorial_mul_factorial (by omega)]
    _ = r.choose j * (i.factorial * j.descFactorial d) * (r-j).factorial := by
      rw [f, Nat.choose_mul_factorial_mul_factorial hj]
    _ = _ := by ac_rfl

private def test (d k x : ℕ) : Bool :=
  let u := k.descFactorial d
  let v := (k + x + d).descFactorial d
  let w := (k - d).descFactorial d
  let z := (k + x + 2*d).descFactorial d
  2*u*z != u*w + v*z

private def rowTest (d : ℕ) : Bool :=
  (List.range 33).all fun x =>
    (List.range' 284 317).all fun k =>
      decide (k ≤ d*(x+d)) || test d k x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
private theorem allTests (d : ℕ) (lo : 11 ≤ d) (hi : d ≤ 24) (h3 : ¬ 3 ∣ d) :
    rowTest d = true := by
  have cases : d = 11 ∨ d = 13 ∨ d = 14 ∨ d = 16 ∨ d = 17 ∨ d = 19 ∨ d = 20 ∨ d = 22 ∨ d = 23 := by
    omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a062730_R3_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r i j k lo hi _ hij hjk hkr hd hn step bound sq _ _ _ _ ap
  let d := k-j
  let x := r-2*k
  have big : d ≤ 24 := by
    by_contra! h
    have := Nat.mul_le_mul (show 25 ≤ k-j by omega) (show 25 ≤ r-j-k by omega)
    omega
  have small : x ≤ 32 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 35 ≤ r-2*k+2 by omega) 2
    omega
  have check := allTests d hd big hn
  unfold rowTest at check
  have hx := List.all_eq_true.mp check x (List.mem_range.mpr (by omega))
  have hk : k ∈ List.range' 284 317 :=
    List.mem_range'.mpr ⟨k-284, by omega, by omega⟩
  have ht := List.all_eq_true.mp hx k hk
  have b : ¬ k ≤ d*(x+d) := by
    rw [show x+d = r-j-k by omega]
    exact Nat.not_le.mpr bound
  simp only [b, decide_false, Bool.false_or, test, bne_iff_ne] at ht
  have left := ratio r i j d (by omega) (by omega)
  have right := ratio r j k d (by omega) (by omega)
  rw [show k+x+d = r-j by omega, show k+x+2*d = r-i by omega,
    show k-d = j by omega] at ht
  apply False.elim
  apply ht
  apply Nat.eq_of_mul_eq_mul_left (Nat.choose_pos (show k ≤ r by omega))
  calc
    _ = 2 * (r.choose k * k.descFactorial d) * (r-i).descFactorial d := by ac_rfl
    _ = 2 * r.choose j * ((r-j).descFactorial d * (r-i).descFactorial d) := by
      rw [← right]; ac_rfl
    _ = (r.choose i * (r-i).descFactorial d) * (r-j).descFactorial d +
        r.choose k * ((r-j).descFactorial d * (r-i).descFactorial d) := by rw [ap]; ring
    _ = (r.choose j * (r-j).descFactorial d) * j.descFactorial d +
        r.choose k * ((r-j).descFactorial d * (r-i).descFactorial d) := by rw [left]; ring
    _ = _ := by rw [right]; ring
