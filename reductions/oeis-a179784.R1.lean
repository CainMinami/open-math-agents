import OMAStatements.S_oeis_a179784

-- Reduction oeis-a179784.R1 of A179784: Records for minima of the positive distance d between the seventh power of a positive integer x and the square of an integer y suc
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a179784_R1

/-!
We first certify all the record intervals, extending the last up to 1146881.
The extra range will exclude a zero coordinate after reduction of a quadratic form.

In a putative larger exception write the original arguments as h*x, h*y with
x,y coprime. Set d = h^5*x^7 - y^2. The form x*p^2 + 2*y*p*q + h^5*x^6*q^2 has determinant d. A reduced basis gives coefficients
a, b, c with a*c - b^2 = d and absolute value of 2*b at most a at most c.
Here primitivity uses a, b, c, allowing both diagonal entries to be even.

Write w^2 = -d and use im for the coefficient of w. The two steps concern the
integral binary forms

    F(s,q) = im(g * (a*s - (b+w)*q)^7) / a^7.

The mixed divisibility conditions ensure integral coefficients by the binomial
formula. There are finitely many forms since h^2*d is bounded, 3*a^2 ≤ 4*d
and the norm of g is prescribed. H1 is the seventh-power norm case. In H2
the common factor h contributes a fifth power to the norm and lowers the
bound on d by h^2. The integer pairs in the unit equations are unbounded.

The squareStrip lemma excludes a growing interval around every large square.
We also eliminate every form admitting a nontrivial rational zero. A change of direction
reduces this case to a monic cubic expression P(t,x) with t*P(t,x)^2 equal
to four times the original gap. Rational approximations to its three roots
give small integer determinants that would have to vanish.
-/

open OMA.S_oeis_a179784

-- A dyadic interval certificate with a kernel-checked Boolean leaf at each x.

private lemma block (P : ℕ → Bool) (k i : ℕ)
    (ok : (Nat.rec (motive := fun _ => ℕ → Bool) P
      (fun j f a => f a && f (a + 2 ^ j)) k i) = true) :
    ∀ x : ℕ, i ≤ x → x < i + 2 ^ k → P x = true := by
  induction k generalizing i with
  | zero =>
    intro x hx hx'
    have : x = i := by
      simp only [pow_zero] at hx'
      omega
    subst x
    exact ok
  | succ k ih =>
    rw [pow_succ]
    have e := Bool.and_eq_true _ _ |>.mp ok
    intro x hx hx'
    by_cases h : x < i + 2 ^ k
    · exact ih _ e.1 x hx h
    · exact ih _ e.2 x (by omega) (by omega)

private lemma bracket (x y t d : ℕ) (hy : y ^ 2 < x ^ 7)
    (h : (Nat.ble (t*t + d) (x^7) && Nat.ble (x^7) ((t+1)*(t+1))) = true) :
    d ≤ x ^ 7 - y ^ 2 := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have : y ≤ t := by
    by_contra! h'
    have hh : (t + 1) * (t + 1) ≤ y*y := Nat.mul_le_mul h' h'
    rw [sq] at hy
    omega
  have ht := Nat.mul_le_mul this this
  rw [sq]
  omega

-- The bound is checked at all 27 endpoints and for monotonicity at every step.
set_option maxHeartbeats 12000000 in

private lemma finiteWindow (p : ℕ × ℕ) (hp : p ∈ records) (x y : ℕ)
    (hx : p.1 ≤ x) (hwin : x < 98306) (hy : y^2 < x^7) :
    p.2 ≤ x^7 - y^2 := by
  let bound := fun x : ℕ =>
    (if x < 88 then (if x < 18 then (if x < 8 then (if x < 3 then 7
            else (if x < 6 then 71
              else 95))
          else (if x < 10 then 448
            else (if x < 14 then 1756
              else 2215)))
        else (if x < 30 then (if x < 20 then 3983
            else (if x < 28 then 6271
              else 15231))
          else (if x < 55 then (if x < 39 then 26775
              else 26870)
            else (if x < 59 then 57475
              else 102703))))
      else (if x < 1136 then (if x < 257 then (if x < 239 then 221916
            else (if x < 255 then 257963
              else 9053750))
          else (if x < 387 then (if x < 374 then 9297464
              else 9321703)
            else (if x < 477 then 27188154
              else 48787589)))
        else (if x < 10959 then (if x < 1221 then 62396287
            else (if x < 9104 then 83146412
              else 152244535))
          else (if x < 43783 then (if x < 35962 then 44475611670
              else 74378479183)
            else (if x < 96569 then 179884971502
              else 929051699593)))))
  have endpoints : ∀ r ∈ records, 2 ≤ r.1 ∧ r.2 = bound r.1 := by decide +kernel
  obtain ⟨h2, he⟩ := endpoints p hp
  let guess := fun x : ℕ =>
    let w := x^7
    let z := x^3 * (if x < 256 then (if x < 16 then 3 else 11)
      else if x < 4096 then 42 else if x < 16384 then 95 else if x < 65536 then 190 else 300)
    let u := (z + w / z) / 2
    let v := (u + w / u) / 2
    let a := (v + w / v) / 2
    let b := (a + w / a) / 2
    let t := (b + w / b) / 2
    if t*t < w then t else t-1
  let P := fun x : ℕ =>
    let t := guess x
    Nat.ble (bound x) (bound (x+1)) &&
      (Nat.ble (t*t + bound x) (x^7) && Nat.ble (x^7) ((t+1)*(t+1)))
  have good : ∀ i, 2 ≤ i → i < 98306 → P i = true := by
    intro i hi hi'
    by_cases e0 : i < 4098
    · exact block P 12 2 (by decide +kernel) i (by omega) e0
    by_cases e1 : i < 8194
    · exact block P 12 4098 (by decide +kernel) i (by omega) e1
    by_cases e2 : i < 12290
    · exact block P 12 8194 (by decide +kernel) i (by omega) e2
    by_cases e3 : i < 16386
    · exact block P 12 12290 (by decide +kernel) i (by omega) e3
    by_cases e4 : i < 20482
    · exact block P 12 16386 (by decide +kernel) i (by omega) e4
    by_cases e5 : i < 24578
    · exact block P 12 20482 (by decide +kernel) i (by omega) e5
    by_cases e6 : i < 28674
    · exact block P 12 24578 (by decide +kernel) i (by omega) e6
    by_cases e7 : i < 32770
    · exact block P 12 28674 (by decide +kernel) i (by omega) e7
    by_cases e8 : i < 36866
    · exact block P 12 32770 (by decide +kernel) i (by omega) e8
    by_cases e9 : i < 40962
    · exact block P 12 36866 (by decide +kernel) i (by omega) e9
    by_cases e10 : i < 45058
    · exact block P 12 40962 (by decide +kernel) i (by omega) e10
    by_cases e11 : i < 49154
    · exact block P 12 45058 (by decide +kernel) i (by omega) e11
    by_cases e12 : i < 53250
    · exact block P 12 49154 (by decide +kernel) i (by omega) e12
    by_cases e13 : i < 57346
    · exact block P 12 53250 (by decide +kernel) i (by omega) e13
    by_cases e14 : i < 61442
    · exact block P 12 57346 (by decide +kernel) i (by omega) e14
    by_cases e15 : i < 65538
    · exact block P 12 61442 (by decide +kernel) i (by omega) e15
    by_cases e16 : i < 69634
    · exact block P 12 65538 (by decide +kernel) i (by omega) e16
    by_cases e17 : i < 73730
    · exact block P 12 69634 (by decide +kernel) i (by omega) e17
    by_cases e18 : i < 77826
    · exact block P 12 73730 (by decide +kernel) i (by omega) e18
    by_cases e19 : i < 81922
    · exact block P 12 77826 (by decide +kernel) i (by omega) e19
    by_cases e20 : i < 86018
    · exact block P 12 81922 (by decide +kernel) i (by omega) e20
    by_cases e21 : i < 90114
    · exact block P 12 86018 (by decide +kernel) i (by omega) e21
    by_cases e22 : i < 94210
    · exact block P 12 90114 (by decide +kernel) i (by omega) e22
    exact block P 12 94210 (by decide +kernel) i (by omega) hi'
  have hb : bound p.1 ≤ bound x := by
    clear hy
    induction x, hx using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      have e := (Bool.and_eq_true _ _).mp (good i (by omega) (by omega))
      exact (ih (by omega)).trans (Nat.ble_eq.mp e.1)
  rw [he]
  exact hb.trans (bracket x y (guess x) _ hy
    ((Bool.and_eq_true _ _).mp (good x (by omega) hwin)).2)

private lemma bothBlocks (P : ℕ → Bool) (i k : ℕ)
    (h1 : ∀ x, i ≤ x → x < i+k → P x = true)
    (h2 : ∀ x, i+k ≤ x → x < i+k+k → P x = true) :
    ∀ x, i ≤ x → x < i+(k+k) → P x = true := by
  intro x a b
  by_cases h : x < i+k
  · exact h1 x a h
  · exact h2 x (by omega) (by omega)

-- These Newton iterations only supply witnesses. Both sides of each square bracket
-- are checked, so convergence of the iteration is irrelevant.

private lemma largeBlock (i : ℕ)
    (good :
      let guess := fun x : ℕ =>
        let w := x^7
        let n := if x < 220000 then 384 else if x < 480000 then 580 else 860
        let z := x^3 * ((x+n*n)/(2*n))
        let u := (z + w / z) / 2
        let v := (u + w / u) / 2
        let a := (v + w / v) / 2
        let t := (a + w / a) / 2
        if t*t < w then t else t-1
      ∀ x : ℕ, i ≤ x → x < i+65536 →
        (Nat.ble (guess x * guess x + 929051699593) (x^7) &&
          Nat.ble (x^7) ((guess x+1)*(guess x+1))) = true) :
    ∀ x y : ℕ, i ≤ x → x < i+65536 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  intro x y hx he hy
  exact bracket x y _ _ hy (good x hx he)

-- Separate blocks keep the kernel computations local to each lemma.
set_option maxHeartbeats 10000000 in

private lemma window1 :
    ∀ x y : ℕ, 98306 ≤ x → x < 163842 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 98306
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 98306 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window2 :
    ∀ x y : ℕ, 163842 ≤ x → x < 229378 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 163842
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 163842 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window3 :
    ∀ x y : ℕ, 229378 ≤ x → x < 294914 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 229378
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 229378 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window4 :
    ∀ x y : ℕ, 294914 ≤ x → x < 360450 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 294914
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 294914 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window5 :
    ∀ x y : ℕ, 360450 ≤ x → x < 425986 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 360450
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 360450 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window6 :
    ∀ x y : ℕ, 425986 ≤ x → x < 491522 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 425986
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 425986 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window7 :
    ∀ x y : ℕ, 491522 ≤ x → x < 557058 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 491522
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 491522 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window8 :
    ∀ x y : ℕ, 557058 ≤ x → x < 622594 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 557058
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 557058 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window9 :
    ∀ x y : ℕ, 622594 ≤ x → x < 688130 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 622594
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 622594 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window10 :
    ∀ x y : ℕ, 688130 ≤ x → x < 753666 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 688130
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 688130 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window11 :
    ∀ x y : ℕ, 753666 ≤ x → x < 819202 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 753666
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 753666 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window12 :
    ∀ x y : ℕ, 819202 ≤ x → x < 884738 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 819202
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 819202 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window13 :
    ∀ x y : ℕ, 884738 ≤ x → x < 950274 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 884738
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 884738 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window14 :
    ∀ x y : ℕ, 950274 ≤ x → x < 1015810 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 950274
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 950274 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window15 :
    ∀ x y : ℕ, 1015810 ≤ x → x < 1081346 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 1015810
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 1015810 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

set_option maxHeartbeats 10000000 in

private lemma window16 :
    ∀ x y : ℕ, 1081346 ≤ x → x < 1146882 → y^2 < x^7 → 929051699593 ≤ x^7 - y^2 := by
  apply largeBlock 1081346
  intro guess
  let P := fun x : ℕ => Nat.ble (guess x * guess x + 929051699593) (x^7) &&
    Nat.ble (x^7) ((guess x+1)*(guess x+1))
  refine bothBlocks P 1081346 32768 ?_ ?_
  all_goals refine bothBlocks P _ 16384 ?_ ?_
  all_goals refine bothBlocks P _ 8192 ?_ ?_
  all_goals refine bothBlocks P _ 4096 ?_ ?_
  all_goals exact block P 12 _ (by decide +kernel)

private lemma middleWindow (x y : ℕ) (h1 : 98306 ≤ x) (h2 : x < 1146882)
    (hy : y^2 < x^7) : 929051699593 ≤ x^7 - y^2 := by
  by_cases e0 : x < 163842
  · exact window1 x y (by omega) e0 hy
  by_cases e1 : x < 229378
  · exact window2 x y (by omega) e1 hy
  by_cases e2 : x < 294914
  · exact window3 x y (by omega) e2 hy
  by_cases e3 : x < 360450
  · exact window4 x y (by omega) e3 hy
  by_cases e4 : x < 425986
  · exact window5 x y (by omega) e4 hy
  by_cases e5 : x < 491522
  · exact window6 x y (by omega) e5 hy
  by_cases e6 : x < 557058
  · exact window7 x y (by omega) e6 hy
  by_cases e7 : x < 622594
  · exact window8 x y (by omega) e7 hy
  by_cases e8 : x < 688130
  · exact window9 x y (by omega) e8 hy
  by_cases e9 : x < 753666
  · exact window10 x y (by omega) e9 hy
  by_cases e10 : x < 819202
  · exact window11 x y (by omega) e10 hy
  by_cases e11 : x < 884738
  · exact window12 x y (by omega) e11 hy
  by_cases e12 : x < 950274
  · exact window13 x y (by omega) e12 hy
  by_cases e13 : x < 1015810
  · exact window14 x y (by omega) e13 hy
  by_cases e14 : x < 1081346
  · exact window15 x y (by omega) e14 hy
  exact window16 x y (by omega) h2 hy

-- Minimize the first coefficient among unimodular bases and shear the second.

private lemma posForm {x y m : ℤ} (hx : 0 < x) (hy : y^2 < m*x^7)
    (p q r s : ℤ) (det : p*s - q*r = 1) :
    0 < x*p^2 + 2*y*p*q + m*x^6*q^2 := by
  have h : x * (x*p^2 + 2*y*p*q + m*x^6*q^2) =
      (x*p+y*q)^2 + (m*x^7-y^2)*q^2 := by ring
  by_cases e : q = 0
  · subst q
    have hp : p ≠ 0 := by intro he; simp [he] at det
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hp := mul_pos (sub_pos.mpr hy) (sq_pos_of_ne_zero e)
    exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_nonneg_of_pos (sq_nonneg _) hp) hx.le

private lemma reduceBasis {x y m : ℤ} (hx : 0 < x) (hy : y^2 < m*x^7) :
    ∃ p q r s a b c : ℤ, p*s - q*r = 1 ∧
      a = x*p^2 + 2*y*p*q + m*x^6*q^2 ∧
      b = x*p*r + y*(p*s+q*r) + m*x^6*q*s ∧
      c = x*r^2 + 2*y*r*s + m*x^6*s^2 ∧
      0 < a ∧ -a ≤ 2*b ∧ 2*b ≤ a ∧ a ≤ c := by
  let Q := fun i j : ℤ => x*i^2 + 2*y*i*j + m*x^6*j^2
  let S := fun a : ℤ => ∃ p q r s : ℤ, p*s - q*r = 1 ∧ a = Q p q
  have hmin : ∃ a, S a ∧ ∀ z, S z → a ≤ z := by
    apply Int.exists_least_of_bdd
    · refine ⟨0, ?_⟩
      rintro _ ⟨p, q, r, s, h, rfl⟩
      exact (posForm hx hy p q r s h).le
    · exact ⟨Q 1 0, 1, 0, 0, 1, by norm_num, rfl⟩
  obtain ⟨a, ⟨p, q, r, s, h, ha⟩, hleast⟩ := hmin
  have hpos : 0 < a := by rw [ha]; exact posForm hx hy p q r s h
  let b := x*p*r + y*(p*s+q*r) + m*x^6*q*s
  let k := (2*b+a)/(2*a)
  let r' := r-k*p
  let s' := s-k*q
  have h' : p*s' - q*r' = 1 := by unfold r' s'; linear_combination h
  refine ⟨p,q,r',s',a,b-k*a,Q r' s',h',ha,?_,rfl,hpos,?_,?_,?_⟩
  · unfold r' s' b
    unfold Q at ha
    linear_combination -k * ha
  · have h1 := Int.emod_nonneg (2*b+a) (by omega : 2*a ≠ 0)
    have h2 : (2*b+a) % (2*a) + 2*(k*a) = 2*b+a := by
      rw [show 2*(k*a) = 2*a*k by ring]
      exact Int.emod_add_mul_ediv _ _
    omega
  · have h1 := Int.emod_lt_of_pos (2*b+a) (by omega : 0 < 2*a)
    have h2 : (2*b+a) % (2*a) + 2*(k*a) = 2*b+a := by
      rw [show 2*(k*a) = 2*a*k by ring]
      exact Int.emod_add_mul_ediv _ _
    omega
  · exact hleast _ ⟨r',s',-p,-q,by linear_combination h',rfl⟩

private lemma changeVariables (x y m p q r s a b c : ℤ)
    (h : p*s - q*r = 1)
    (ha : a = x*p^2 + 2*y*p*q + m*x^6*q^2)
    (hb : b = x*p*r + y*(p*s+q*r) + m*x^6*q*s)
    (hc : c = x*r^2 + 2*y*r*s + m*x^6*s^2) :
    a*c - b^2 = m*x^7-y^2 ∧ x*p+y*q = a*s-b*q ∧
    a*s^2 - 2*b*s*q + c*q^2 = x ∧
    (x*p+y*q)^2 + (m*x^7-y^2)*q^2 = a*x := by
  subst a b c
  refine ⟨?_,?_,?_,by ring⟩
  · linear_combination (m*x^7-y^2)*(p*s-q*r+1)*h
  · linear_combination -(x*p+y*q)*h
  · linear_combination x*(p*s-q*r+1)*h

private lemma primitiveReduced (x y m p q r s a b c : ℤ)
    (h : p*s - q*r = 1) (hp : IsCoprime x y)
    (ha : a = x*p^2 + 2*y*p*q + m*x^6*q^2)
    (hb : b = x*p*r + y*(p*s+q*r) + m*x^6*q*s)
    (hc : c = x*r^2 + 2*y*r*s + m*x^6*s^2) :
    ∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → IsUnit t := by
  have h1 := (changeVariables x y m p q r s a b c h ha hb hc).2.2.1
  have h2 : -a*r*s + b*(p*s+q*r) - c*p*q = y := by
    subst a b c
    linear_combination y*(p*s-q*r+1)*h
  rintro t ⟨A,ea⟩ ⟨B,eb⟩ ⟨C,ec⟩
  obtain ⟨i,j,hij⟩ := hp
  apply isUnit_of_dvd_one
  use i*(A*s^2 - 2*B*s*q + C*q^2) + j*(-A*r*s+B*(p*s+q*r)-C*p*q)
  rw [← hij,← h1,← h2,ea,eb,ec]
  ring

private lemma boundLeading (h a b c d : ℤ)
    (ha : 0 < a) (hneg : -a ≤ 2*b) (hpos : 2*b ≤ a)
    (hc : a ≤ c) (hd : a*c-b^2 = d) (ht : h^2*d < 929051699593) :
    h*a ≤ 1112984 := by
  have hq : 3*a^2 ≤ 4*d := by
    nlinarith only [hd,mul_nonneg (sub_nonneg.mpr hpos) (sub_nonneg.mpr hneg),
      mul_le_mul_of_nonneg_left hc ha.le]
  have hr : 3*(h*a)^2 < 4*929051699593 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hq (sq_nonneg h)]
  by_contra! e
  nlinarith

-- Seven factors from the lattice generated by x and z have product divisible
-- by z after multiplication by m. No coprimality with the determinant is needed.

private lemma mixedSeven {R : Type} [CommRing R] (x z w m p q r s : R)
    (h : m*x^7 = z*w) (j : ℕ) (hj : j ≤ 7) :
    ∃ k, m*((x*p+z*q)^(7-j)*(x*r+z*s)^j) = z*k := by
  have aux (a b : R) (i : ℕ) : ∃ t, (x*a+z*b)^i = (x*a)^i + z*t := by
    induction i with
    | zero => exact ⟨0,by ring⟩
    | succ i hi =>
      obtain ⟨t,ht⟩ := hi
      exact ⟨(x*a)^i*b + t*(x*a+z*b), by rw [pow_succ, ht, pow_succ]; ring⟩
  obtain ⟨u,hu⟩ := aux p q (7-j)
  obtain ⟨v,hv⟩ := aux r s j
  rw [hu,hv]
  refine ⟨w*p^(7-j)*r^j + m*((x*p)^(7-j)*v + u*(x*r)^j + z*u*v),?_⟩
  have e : m*((x*p)^(7-j)*(x*r)^j) = z*w*p^(7-j)*r^j := by
    rw [mul_pow,mul_pow,← h,show x^7 = x^(7-j)*x^j by rw [← pow_add,Nat.sub_add_cancel hj]]
    ring
  linear_combination e

private lemma cancelNorm {D : ℤ} {z a b : Zsqrtd D} (hn : 0 < z.norm) (e : z*a = z*b) :
    a = b := by
  have h : (z.norm : Zsqrtd D)*a = z.norm*b := by
    rw [Zsqrtd.norm_eq_mul_conj,mul_comm z (star z),mul_assoc,e,mul_assoc]
  ext
  · have u := congrArg Zsqrtd.re h
    simp only [Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,mul_zero,zero_mul,add_zero] at u
    exact mul_left_cancel₀ hn.ne' u
  · have u := congrArg Zsqrtd.im h
    simp only [Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_mul,add_zero] at u
    exact mul_left_cancel₀ hn.ne' u

private lemma transportSeventh {D : ℤ} {x z w m u v g l a : Zsqrtd D}
    (hn : 0 < z.norm) (h : m*x^7 = z*w) (hg : m*u^7 = z*g)
    (hu : ∃ p q, u = x*p + z*q) (hv : ∃ r s, v = x*r + z*s)
    (hl : a*v = l*u) (j : ℕ) (hj : j ≤ 7) :
    ∃ k, g*l^j = a^j*k := by
  obtain ⟨p,q,hp⟩ := hu
  obtain ⟨r,s,hr⟩ := hv
  obtain ⟨k,hk⟩ := mixedSeven x z w m p q r s h j hj
  rw [← hp,← hr] at hk
  refine ⟨k,cancelNorm hn ?_⟩
  calc
    z*(g*l^j) = m*u^7*l^j := by rw [← mul_assoc, hg]
    _ = m*u^(7-j)*(l*u)^j := by
      rw [mul_pow,show u^7 = u^(7-j)*u^j by rw [← pow_add,Nat.sub_add_cancel hj]]
      ring
    _ = a^j*(m*(u^(7-j)*v^j)) := by rw [← hl,mul_pow]; ring
    _ = z*(a^j*k) := by rw [hk]; ring

private lemma twoProducts (x y m p q r s a b d : ℤ)
    (h : p*s - q*r = 1)
    (ha : a = x*p^2 + 2*y*p*q + m*x^6*q^2)
    (hb : b = x*p*r + y*(p*s+q*r) + m*x^6*q*s)
    (hd : m*x^7-y^2 = d) :
    a * (x*r+y*s) = b*(x*p+y*q)-d*q ∧ a*s = b*q + (x*p+y*q) := by
  subst a b d
  constructor
  · linear_combination -(m*x^7-y^2)*q*h
  · linear_combination (x*p+y*q)*h

-- Here z = y + w, where w^2 = -d. For the first basis vector u, use
-- g = m*u^7/z. Transport of the mixed products gives all eight coefficients.

private lemma normSeven {D : ℤ} (z : Zsqrtd D) : (z^7).norm = z.norm^7 := by
  simp only [pow_succ, pow_zero, Zsqrtd.norm_mul, one_mul]

private lemma normDescent (x y m d p q r s a b : ℤ)
    (hx : 0 < x) (hm : 0 < m) (hd : m*x^7 - y^2 = d)
    (hu : (x*p+y*q)^2 + d*q^2 = a*x)
    (h1 : a * (x*r+y*s) = b*(x*p+y*q)-d*q)
    (h2 : a*s = b*q + (x*p+y*q)) :
    ∃ g : Zsqrtd (-d), g.norm = m*a^7 ∧
      (g * (⟨x*p+y*q,-q⟩ : Zsqrtd (-d))^7).im = -a^7 ∧
      ∀ j : ℕ, j ≤ 7 → ∃ k : Zsqrtd (-d), g*(⟨b,1⟩ : Zsqrtd (-d))^j = (a : Zsqrtd (-d))^j*k := by
  let z : Zsqrtd (-d) := ⟨y,1⟩
  let u : Zsqrtd (-d) := ⟨x*p+y*q,q⟩
  let v : Zsqrtd (-d) := ⟨x*r+y*s,s⟩
  let l : Zsqrtd (-d) := ⟨b,1⟩
  have hz : z.norm = m*x^7 := by
    change y*y - -d*1*1 = m*x^7
    linear_combination -hd
  have hu' : u.norm = a*x := by
    change (x*p+y*q)*(x*p+y*q) - -d*q*q = a*x
    linear_combination hu
  have e : (m : Zsqrtd (-d))*(x : Zsqrtd (-d))^7 = z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj, hz, Int.cast_mul,Int.cast_pow]
  have h : u = (x : Zsqrtd (-d))*p + z*q := by
    ext <;> simp [z,u,Zsqrtd.re_mul,Zsqrtd.im_mul]
  have h' : v = (x : Zsqrtd (-d))*r + z*s := by
    ext <;> simp [z,v,Zsqrtd.re_mul,Zsqrtd.im_mul]
  obtain ⟨g,hg⟩ := mixedSeven _ _ _ _ (p : Zsqrtd (-d)) (q : Zsqrtd (-d)) 0 0 e 0 (by decide)
  rw [← h, Nat.sub_zero, pow_zero, mul_one] at hg
  have gn : g.norm = m*a^7 := by
    have hh := congrArg Zsqrtd.norm hg
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_intCast,normSeven,hu',mul_pow,Zsqrtd.norm_mul,hz] at hh
    apply mul_left_cancel₀ (show m*x^7 ≠ 0 by positivity)
    linear_combination -hh
  refine ⟨g,gn,?_,?_⟩
  · have e' : (m : Zsqrtd (-d)) * (g*(star u)^7) = (↑(m*a^7) : Zsqrtd (-d)) * star z := by
      calc
        _ = g * star ((m : Zsqrtd (-d))*u^7) := by rw [star_mul,star_pow,star_intCast]; ring
        _ = _ := by rw [hg,star_mul,← mul_assoc,← Zsqrtd.norm_eq_mul_conj,gn]
    have ee := congrArg Zsqrtd.im e'
    rw [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast,zero_mul,add_zero,
      Zsqrtd.im_mul _ (star z), Zsqrtd.re_intCast,Zsqrtd.im_intCast,Zsqrtd.im_star] at ee
    change (g*(star u)^7).im = _
    change m * (g*(star u)^7).im = m*a^7*(-1) + 0*y at ee
    apply mul_left_cancel₀ hm.ne'
    linear_combination ee
  · have hl : (a : Zsqrtd (-d))*v = l*u := by
      ext
      · simp [u,v,l,Zsqrtd.re_mul]; linarith
      · simp [u,v,l,Zsqrtd.im_mul]; linarith
    exact transportSeventh (by rw [hz]; positivity) e hg ⟨_,_,h⟩ ⟨_,_,h'⟩ hl

-- Rational root argument for the monic polynomial t*P(t,x)^2 - 4*d.

private lemma cubicIntegral (t a x d : ℤ) (ha : 0 < a)
    (he : t*(t^3 - 7*t^2*(a*x) + 14*t*(a*x)^2 - 7*(a*x)^3)^2 = 4*d*a^7) :
    ∃ n : ℤ, n*(n^3 - 7*n^2*x + 14*n*x^2 - 7*x^3)^2 = 4*d := by
  have hp : 0 < t.gcd a := by
    have h := Int.gcd_dvd_right t a
    by_contra! h'
    rw [show t.gcd a = 0 by omega, Nat.cast_zero, zero_dvd_iff] at h
    omega
  obtain ⟨n,m,hc,hn,hm⟩ := Int.exists_gcd_one hp
  let k := (t.gcd a : ℤ)
  have hk : 0 < k := by unfold k; exact_mod_cast hp
  change t = n*k at hn
  change a = m*k at hm
  have hm' : 0 < m := pos_of_mul_pos_left (hm ▸ ha : 0 < m*k) hk.le
  have h : n*(n^3 - 7*n^2*(m*x) + 14*n*(m*x)^2 - 7*(m*x)^3)^2 = 4*d*m^7 := by
    rw [hn,hm] at he
    apply mul_right_cancel₀ (pow_ne_zero 7 hk.ne')
    linear_combination he
  have dvd : m ∣ n^7 := by
    have hh : m*x ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (dvd_mul_right m x)
    have h0 : n^3 - 7*n^2*(m*x) + 14*n*(m*x)^2 - 7*(m*x)^3 ≡ n^3 [ZMOD m] := by
      simpa using (((Int.ModEq.refl (n^3) (n := m)).sub
        ((Int.ModEq.refl (7*n^2)).mul hh)).add
        ((Int.ModEq.refl (14*n)).mul (hh.pow 2))).sub
        ((Int.ModEq.refl 7).mul (hh.pow 3))
    have he' := (Int.ModEq.refl n).mul (h0.pow 2)
    rw [h, show n*(n^3)^2 = n^7 by ring] at he'
    exact Int.modEq_zero_iff_dvd.mp (he'.symm.trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow_self m (by decide : 7 ≠ 0)) _)))
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr hc
  have hu := Int.isUnit_iff.mp (hcop.symm.pow_right.isUnit_of_dvd dvd)
  rw [show m = 1 by omega] at h
  exact ⟨n,by simpa using h⟩

private lemma realFactor (x d u q a h : ℤ)
    (ha : 0 < a) (hu : u^2 + d*q^2 = a*x)
    (g : Zsqrtd (-d)) (hn : g.norm = h^5*a^7)
    (hi : (g * (⟨u,-q⟩ : Zsqrtd (-d))^7).im = -a^7)
    (hg : g.im = 0) :
    ∃ n : ℤ, n*(n^3 - 7*n^2*(h*x) + 14*n*(h*x)^2 - 7*(h*x)^3)^2 = 4*(h^2*d) := by
  let t := 4*d*q^2
  let w : Zsqrtd (-d) := ⟨u,-q⟩
  have hw : (w^7).im = q*(t^3-7*t^2*(a*x)+14*t*(a*x)^2-7*(a*x)^3) := by
    rw [← hu]
    simp only [w,t,pow_succ, pow_zero,
      one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul]
    ring
  have hr : g.re ^ 2 = h^5*a^7 := by simpa [Zsqrtd.norm_def,hg,sq] using hn
  change (g * w^7).im = -a^7 at hi
  rw [Zsqrtd.im_mul,hg,zero_mul,add_zero] at hi
  have he := congrArg (fun i : ℤ => i^2) hi
  rw [mul_pow,hr,neg_sq,sq (a^7)] at he
  have hsq : h^5*(w^7).im^2 = a^7 := by
    apply mul_left_cancel₀ (pow_ne_zero 7 ha.ne')
    linear_combination he
  rw [hw] at hsq
  apply cubicIntegral (h*t) a (h*x) (h^2*d) ha
  unfold t at *
  linear_combination 4*h^2*d*hsq

-- Compare p/q with A/B on the full denominator interval [L,H].
-- The divided difference forces p*B = q*A, but multiples give too large a value.

private lemma determinantTest (p q A B L H : ℤ)
    (hq : 0 < q) (lo : L ≤ q) (hi : q ≤ H)
    (hp : |p^3 - 7*p^2*q + 14*p*q^2 - 7*q^3| ≤ 9000)
    (sep : (q*B)^2 ≤ |(p*B)^2 + (p*B)*(q*A) + (q*A)^2 -
      7*(p*B+q*A)*(q*B) + 14*(q*B)^2|)
    (ok : 0 < B ∧ 0 < L ∧ B.gcd A = 1 ∧
      9000 < |A^3 - 7*A^2*B + 14*A*B^2 - 7*B^3| ∧
      9000*B^3 < L^2*(B^2-H*|A^3 - 7*A^2*B + 14*A*B^2 - 7*B^3|)) :
    False := by
  obtain ⟨hb,hl,hcop,hbig,hcert⟩ := ok
  let m := A^3 - 7*A^2*B + 14*A*B^2 - 7*B^3
  let f := p^3 - 7*p^2*q + 14*p*q^2 - 7*q^3
  let S := (p*B)^2 + (p*B)*(q*A) + (q*A)^2 - 7*(p*B+q*A)*(q*B) + 14*(q*B)^2
  have id : (p*B-q*A)*S = B^3*f - q^3*m := by unfold S f m; ring
  change |f| ≤ 9000 at hp
  change 9000 < |m| at hbig
  change 9000*B^3 < L^2*(B^2-H*|m|) at hcert
  have absid := congrArg (fun z : ℤ => |z|) id
  rw [abs_mul] at absid
  by_cases he : p*B = q*A
  · have hd : B ∣ q := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).dvd_of_dvd_mul_left
      (by rw [mul_comm A q, ← he]; exact dvd_mul_left _ _)
    have hle := Int.le_of_dvd hq hd
    have hv : B^3*f = q^3*m := sub_eq_zero.mp (by rw [← id,he,sub_self,zero_mul])
    have heq := congrArg (fun z : ℤ => |z|) hv
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < B^3),
      abs_of_pos (by positivity : 0 < q^3)] at heq
    have : B^3*|f| < q^3*|m| := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hle 3) (abs_nonneg f)).trans_lt
        (mul_lt_mul_of_pos_left (hp.trans_lt hbig) (by positivity))
    exact this.ne heq
  have hpos : 0 < B^2-H*|m| :=
    pos_of_mul_pos_right (lt_trans (by positivity) hcert) (sq_nonneg _)
  have hs : 9000*B^3 < q^2*(B^2-q*|m|) := by
    apply hcert.trans_le
    gcongr
  have hne : 1 ≤ |p*B-q*A| := by
    have := abs_pos.mpr (sub_ne_zero.mpr he)
    omega
  have le : (q*B)^2 ≤ |p*B-q*A| * |S| := sep.trans (le_mul_of_one_le_left (abs_nonneg _) hne)
  rw [absid] at le
  have e := le.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < B^3),
    abs_of_pos (by positivity : 0 < q^3)] at e
  linarith only [e,hs,mul_le_mul_of_nonneg_left hp (show 0 ≤ B^3 by positivity)]

private lemma cubicSlope (U V Z : ℤ) (hz : 0 ≤ Z)
    (hr : (2*U ≤ 3*Z ∧ 75*Z ≤ 100*V ∧ 100*V ≤ 76*Z) ∨
      (3*Z ≤ 2*U ∧ 5*U ≤ 16*Z ∧ 244*Z ≤ 100*V ∧ 100*V ≤ 245*Z) ∨
      (16*Z ≤ 5*U ∧ 380*Z ≤ 100*V)) :
    Z^2 ≤ |U^2 + U*V + V^2 - 7*(U+V)*Z + 14*Z^2| := by
  rcases hr with ⟨h1,h2,h3⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2⟩
  · apply le_trans _ (le_abs_self _)
    nlinarith only [sq_nonneg Z,
      mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 11*Z-2*U-2*V by omega),
      mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ 474*Z-100*V by omega)]
  · apply le_trans _ (neg_le_abs _)
    nlinarith only [sq_nonneg Z,
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ U by omega),
      mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ 245*Z+100*V by omega),
      mul_nonneg (sub_nonneg.mpr h3) hz, mul_nonneg (sub_nonneg.mpr h2) hz]
  · apply le_trans _ (le_abs_self _)
    nlinarith only [sq_nonneg Z,
      mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 5*U+5*V-19*Z by omega),
      mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ V by omega)]

private lemma cubicBounds (p q d : ℤ) (hq : 96570 ≤ q) (hd : 0 < d)
    (hD : d < 929051699593)
    (he : p*(p^3 - 7*p^2*q + 14*p*q^2 - 7*q^3)^2 = 4*d) :
    q ≤ 8000000000000 ∧ |p^3 - 7*p^2*q + 14*p*q^2 - 7*q^3| ≤ 9000 := by
  let f := p^3 - 7*p^2*q + 14*p*q^2 - 7*q^3
  change p*f^2 = 4*d at he
  have hp : 0 < p := pos_of_mul_pos_left (by omega : 0 < p*f^2) (sq_nonneg f)
  have hsq : 1 ≤ f^2 := by
    have := pos_of_mul_pos_right (by omega : 0 < p*f^2) hp.le
    omega
  have hsq' : f^2 ≤ 4*d := by
    rw [← he]; exact le_mul_of_one_le_left (sq_nonneg _) (by omega)
  have hlow : q ≤ 2*p := by
    by_contra! h
    have hf : f ≤ -7*q^2 := by
      unfold f
      linarith only [mul_nonneg (show 0 ≤ q-2*p-1 by omega) (sq_nonneg q),
        mul_nonneg (show 0 ≤ 7*q-p by omega) (sq_nonneg p)]
    have hbound : f ≤ -2000000 := by nlinarith
    nlinarith only [hbound,hsq',hD]
  constructor
  · have h := le_mul_of_one_le_right hp.le hsq
    omega
  · have hf : f^2 ≤ 9000^2 := by
      by_contra! h
      nlinarith only [he,hD,mul_nonneg (show 0 ≤ p-48285 by omega)
        (show 0 ≤ f^2-9000^2 by omega),h,show 48285 ≤ p by omega]
    change |f| ≤ 9000
    rw [abs_le]
    constructor <;> nlinarith

-- For each of the three root regions the numerical certificates supply
-- coprime A,B and an exact cross-product bound. No real root estimates are assumed.
set_option maxHeartbeats 1800000 in

private lemma excludeCubic (p q d : ℤ) (hq : 96570 ≤ q) (hd : 0 < d)
    (hD : d < 929051699593)
    (he : p*(p^3 - 7*p^2*q + 14*p*q^2 - 7*q^3)^2 = 4*d) : False := by
  obtain ⟨hmax,hp⟩ := cubicBounds p q d hq hd hD he
  have cert : ∃ A B L H : ℤ, L ≤ q ∧ q ≤ H ∧
      ((2*p ≤ 3*q ∧ 75*B ≤ 100*A ∧ 100*A ≤ 76*B) ∨
       (3*q ≤ 2*p ∧ 5*p ≤ 16*q ∧ 244*B ≤ 100*A ∧ 100*A ≤ 245*B) ∨
       (16*q ≤ 5*p ∧ 380*B ≤ 100*A)) ∧
      (0 < B ∧ 0 < L ∧ B.gcd A = 1 ∧
       9000 < |A^3 - 7*A^2*B + 14*A*B^2 - 7*B^3| ∧
       9000*B^3 < L^2*(B^2-H*|A^3 - 7*A^2*B + 14*A*B^2 - 7*B^3|)) := by
    clear he hp hd hD
    rcases le_total (2*p) (3*q) with h | h
    · by_cases h0 : q ≤ 156646
      · exact ⟨431995, 573683, 96570, 156646, by omega, by omega, by omega, by decide +kernel⟩
      by_cases h1 : q ≤ 319848
      · exact ⟨1492692, 1982273, 156646, 319848, by omega, by omega, by omega, by decide +kernel⟩
      by_cases h2 : q ≤ 1822165
      · exact ⟨4046081, 5373136, 319848, 1822165, by omega, by omega, by omega, by decide +kernel⟩
      by_cases h3 : q ≤ 64291042
      · exact ⟨13630935, 18101681, 1822165, 64291042, by omega, by omega, by omega, by decide +kernel⟩
      by_cases h4 : q ≤ 652648248174
      · exact ⟨83256451193, 110563341450, 64291042, 652648248174, by omega, by omega, by omega, by decide +kernel⟩
      exact ⟨1536052877118389, 2039855606437070, 652648248174, 8000000000000, by omega, by omega, by omega, by decide +kernel⟩
    · rcases le_total (5*p) (16*q) with h' | h'
      · by_cases h0 : q ≤ 284457
        · exact ⟨1435154, 586965, 96570, 284457, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h1 : q ≤ 1638946
        · exact ⟨7738736, 3165073, 284457, 1638946, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h2 : q ≤ 294830046
        · exact ⟨99449897, 40674108, 1638946, 294830046, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h3 : q ≤ 4228351783319
        · exact ⟨607430487764, 248433573157, 294830046, 4228351783319, by omega, by omega, by omega, by decide +kernel⟩
        exact ⟨11206883490822712, 4583513942192821, 4228351783319, 8000000000000, by omega, by omega, by omega, by decide +kernel⟩
      · by_cases h0 : q ≤ 168960
        · exact ⟨2719796, 715371, 96570, 168960, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h1 : q ≤ 422631
        · exact ⟨2719796, 715371, 168960, 422631, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h2 : q ≤ 3559299
        · exact ⟨25473709, 6700191, 422631, 3559299, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h3 : q ≤ 312223267
        · exact ⟨3295992100, 866924271, 3559299, 312223267, by omega, by omega, by omega, by decide +kernel⟩
        by_cases h4 : q ≤ 1756636271092
        · exact ⟨20826409794299, 5477840838414, 312223267, 1756636271092, by omega, by omega, by omega, by decide +kernel⟩
        exact ⟨9670830613704323, 2543658335755751, 1756636271092, 8000000000000, by omega, by omega, by omega, by decide +kernel⟩
  obtain ⟨A,B,L,H,hl,hh,cell,ok⟩ := cert
  have h0 : 0 < q := by omega
  have hb := ok.1
  refine determinantTest p q A B L H h0 hl hh hp (cubicSlope _ _ _ (by positivity) ?_) ok
  rcases cell with ⟨h,i,j⟩ | ⟨h,i,j,k⟩ | ⟨h,i⟩
  · left
    exact ⟨by linarith [mul_le_mul_of_nonneg_right h hb.le],
      by linarith [mul_le_mul_of_nonneg_left i h0.le],
      by linarith [mul_le_mul_of_nonneg_left j h0.le]⟩
  · right; left
    exact ⟨by linarith [mul_le_mul_of_nonneg_right h hb.le],
      by linarith [mul_le_mul_of_nonneg_right i hb.le],
      by linarith [mul_le_mul_of_nonneg_left j h0.le],
      by linarith [mul_le_mul_of_nonneg_left k h0.le]⟩
  · right; right
    exact ⟨by linarith [mul_le_mul_of_nonneg_right h hb.le],
      by linarith [mul_le_mul_of_nonneg_left i h0.le]⟩

-- If g*w^7 is real, rotate by the conjugate of w and use the cubic exclusion.

private lemma noRealLine (x d a h : ℤ) (hx : 96570 ≤ h*x) (hd : 0 < h^2*d)
    (hD : h^2*d < 929051699593) (ha : 0 < a)
    (g z : Zsqrtd (-d)) (hg : g.norm = h^5*a^7) (hz : z.norm = a*x)
    (hi : (g*z^7).im = -a^7) :
    ∀ w : Zsqrtd (-d), 0 < w.norm → (g*w^7).im ≠ 0 := by
  intro w hw h0
  let v := z * star w
  have hv : v.re^2 + d*(-v.im)^2 = (a*w.norm)*x := by
    have hv' : v.norm = (a*w.norm)*x := by
      have e : (star w).norm = w.norm := by
        simp only [Zsqrtd.norm_def,Zsqrtd.re_star,Zsqrtd.im_star]
        ring
      rw [show v = z*star w from rfl, Zsqrtd.norm_mul, hz, e]
      ring
    rw [Zsqrtd.norm_def] at hv'
    linear_combination hv'
  have hg' : (g*w^7).norm = h^5*(a*w.norm)^7 := by
    rw [Zsqrtd.norm_mul,hg,normSeven,mul_pow,mul_assoc]
  have hi' : (g*w^7 * (⟨v.re,- -v.im⟩ : Zsqrtd (-d))^7).im = -(a*w.norm)^7 := by
    rw [neg_neg]
    have e : g*w^7 * v^7 = (g*z^7) * (↑(w.norm^7) : Zsqrtd (-d)) := by
      rw [Int.cast_pow,Zsqrtd.norm_eq_mul_conj]
      unfold v
      ring
    change (g*w^7*v^7).im = _
    rw [e,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,hi]
    ring
  obtain ⟨n,hn⟩ := realFactor x d _ _ _ h (mul_pos ha hw) hv _ hg' hi' h0
  exact excludeCubic n (h*x) (h^2*d) hx hd hD hn

-- The cubic truncation of sixteen times the square root has an exact
-- fourth-order remainder, small enough here to stay below the next integer.
set_option maxHeartbeats 1400000 in

private lemma squareStrip (x y n : ℤ) (hn : 1000 ≤ n)
    (hy : 0 ≤ y) (hlt : y^2 < x^7) (hd : x^7 - y^2 < 929051699593) :
    n < 5*(x-n^2)^4 := by
  by_contra! h
  let r := x-n^2
  change 5*r^4 ≤ n at h
  have hn0 : 0 ≤ n := by omega
  have hr : |r| ≤ n := by
    by_contra! e
    have he := pow_le_pow_left₀ hn0 e.le 4
    rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ r^4)] at he
    have h2 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1000) hn 2
    nlinarith only [he,h,h2,hn,sq_nonneg (n^2-1)]
  have hrr := abs_le.mp hr
  have hr2 : r^2 ≤ n^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hrr.2) (sub_nonneg.mpr hrr.1)]
  have hr3 : -n^3 ≤ r^3 ∧ r^3 ≤ n^3 := by
    have hl := pow_le_pow_left₀ (abs_nonneg r) hr 3
    rw [← abs_pow] at hl
    exact abs_le.mp hl
  have h45 : n^4 ≤ n^5 := by nlinarith only [mul_nonneg (by omega : 0 ≤ n-1) (show 0 ≤ n^4 by positivity)]
  have h34 : n^3 ≤ n^4 := by nlinarith only [mul_nonneg (by omega : 0 ≤ n-1) (show 0 ≤ n^3 by positivity)]
  have h56 : 1000*n^5 ≤ n^6 := by linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ n^5 by positivity)]
  have h67 : 1000*n^6 ≤ n^7 := by linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ n^6 by positivity)]
  let T := 16*n^7 + 56*n^5*r + 70*n^3*r^2 + 35*n*r^3
  let E := 140*n^6 + 476*n^4*r + 567*n^2*r^2 + 256*r^3
  have ht : 15*n^7 ≤ T := by
    unfold T
    linarith only [h45,h56,h67,show 0 ≤ n^6 by positivity,
      mul_le_mul_of_nonneg_left hrr.1 (show 0 ≤ n^5 by positivity),
      mul_le_mul_of_nonneg_left hr3.1 hn0,show 0 ≤ n^3*r^2 by positivity]
  have el : 138*n^6 ≤ E := by
    unfold E
    linarith only [h34,h45,h56,hr3.1,show 0 ≤ n^5 by positivity,
      mul_le_mul_of_nonneg_left hrr.1 (show 0 ≤ n^4 by positivity),
      show 0 ≤ n^2*r^2 by positivity]
  have eu : E ≤ 142*n^6 := by
    unfold E
    linarith only [h34,h45,h56,hr3.2,show 0 ≤ n^5 by positivity,
      mul_le_mul_of_nonneg_left hrr.2 (show 0 ≤ n^4 by positivity),
      mul_le_mul_of_nonneg_left hr2 (sq_nonneg n)]
  have id : 256*x^7 = T^2 + E*r^4 := by unfold T E r; ring
  have hn6 := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 1000) hn 6
  have small : E*r^4 < 2*T := by
    linarith only [ht,hn6,h67,mul_le_mul_of_nonneg_right eu (show 0 ≤ r^4 by positivity),
      mul_le_mul_of_nonneg_left h (show 0 ≤ n^6 by positivity)]
  have e : 16*y ≤ T := by
    by_contra! e
    have h1 := pow_le_pow_left₀ (show 0 ≤ T+1 by omega) (show T+1 ≤ 16*y by omega) 2
    linarith only [h1,hlt,id,small]
  by_cases hz : r = 0
  · rw [hz] at id
    have he : 16*y+1 ≤ T := by
      have : 16*y ≠ T := by intro he; rw [← he] at id; linarith
      omega
    have hh := mul_le_mul_of_nonneg_right (show 1 ≤ T-16*y by omega) (show 0 ≤ T+16*y by omega)
    linarith only [hh,id,hd,ht,h67,hn6,hy]
  · have h1 : 1 ≤ r^4 := by
      have := pow_pos (sq_pos_of_ne_zero hz) 2
      rw [← pow_mul] at this
      exact this
    linarith only [id,hd,el,hn6,le_mul_of_one_le_right (show 0 ≤ E by omega) h1,
      pow_le_pow_left₀ (show 0 ≤ 16*y by omega) e 2]

def H1 : Prop :=
  ∀ d a b c : ℤ, 0 < d → d < 929051699593 →
    0 < a → -a ≤ 2*b → 2*b ≤ a → a ≤ c → a*c - b^2 = d →
    a ≤ 1112984 → (∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → IsUnit t) →
    ∀ g : Zsqrtd (-d), g.norm = a^7 →
      (∀ j : ℕ, j ≤ 7 → ∃ k : Zsqrtd (-d),
        g*(⟨b,1⟩ : Zsqrtd (-d))^j = (a : Zsqrtd (-d))^j*k) →
      (∀ w : Zsqrtd (-d), 0 < w.norm → (g*w^7).im ≠ 0) →
      ∀ s q : ℤ, q ≠ 0 → IsCoprime s q →
        IsCoprime (a*s^2 - 2*b*s*q + c*q^2) d →
        (∀ n : ℤ, 1000 ≤ n → n < 5*((a*s^2 - 2*b*s*q + c*q^2) - n^2)^4) →
        (g*(⟨a*s-b*q,-q⟩ : Zsqrtd (-d))^7).im = -a^7 →
        (a*s^2 - 2*b*s*q + c*q^2) < 1146882

def H2 : Prop :=
  ∀ h d a b c : ℤ, 2 ≤ h → 0 < d → h^2*d < 929051699593 →
    0 < a → -a ≤ 2*b → 2*b ≤ a → a ≤ c → a*c - b^2 = d →
    h*a ≤ 1112984 → (∀ t : ℤ, t ∣ a → t ∣ b → t ∣ c → IsUnit t) →
    ∀ g : Zsqrtd (-d), g.norm = h^5*a^7 →
      (∀ j : ℕ, j ≤ 7 → ∃ k : Zsqrtd (-d),
        g*(⟨b,1⟩ : Zsqrtd (-d))^j = (a : Zsqrtd (-d))^j*k) →
      (∀ w : Zsqrtd (-d), 0 < w.norm → (g*w^7).im ≠ 0) →
      ∀ s q : ℤ, q ≠ 0 → IsCoprime s q →
        IsCoprime (a*s^2 - 2*b*s*q + c*q^2) d →
        (∀ n : ℤ, 1000 ≤ n → n < 5*(h*(a*s^2 - 2*b*s*q + c*q^2) - n^2)^4) →
        (g*(⟨a*s-b*q,-q⟩ : Zsqrtd (-d))^7).im = -a^7 →
        h*(a*s^2 - 2*b*s*q + c*q^2) < 1146882

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179784.main := by
  intro h1 h2
  have thueBound (x y h d : ℤ) (hh : 0 < h)
      (hx : 0 < x) (hp : IsCoprime x y) (hlarge : 1146882 ≤ h*x)
      (hd : h^5*x^7 - y^2 = d) (hd0 : 0 < d) (ht : h^2*d < 929051699593) : False := by
    have hy : y^2 < h^5*x^7 := by omega
    obtain ⟨p,q,r,s,a,b,c,det,ea,eb,ec,ha,hl,hr,hc⟩ := reduceBasis hx hy
    obtain ⟨disc,eu,ex,en⟩ := changeVariables x y (h^5) p q r s a b c det ea eb ec
    rw [hd] at disc en
    have hsmall := boundLeading h a b c d ha hl hr hc disc ht
    have hpr := primitiveReduced x y (h^5) p q r s a b c det hp ea eb ec
    have hnq : q ≠ 0 := by
      intro he
      subst q
      have hp1 : p = 1 ∨ p = -1 := Int.isUnit_iff.mp
        (isUnit_of_dvd_one (show p ∣ 1 from ⟨s,by simpa using det.symm⟩))
      have eax : a = x := by rcases hp1 with e|e <;> rw [e] at ea <;> simpa using ea
      rw [eax] at hsmall
      omega
    have hs : IsCoprime s q := ⟨p,-r,by linear_combination det⟩
    have hcop : IsCoprime (a*s^2 - 2*b*s*q + c*q^2) d := by
      rw [ex,← hd]
      obtain ⟨i,j,he⟩ := hp.pow_right (n := 2)
      exact ⟨i+j*h^5*x^6,-j,by linear_combination he⟩
    obtain ⟨e1,e2⟩ := twoProducts x y (h^5) p q r s a b d det ea eb hd
    obtain ⟨g,hg,hi,hm⟩ := normDescent x y (h^5) d p q r s a b hx (by positivity) hd en e1 e2
    have hz : (⟨x*p+y*q,-q⟩ : Zsqrtd (-d)).norm = a*x := by
      change (x*p+y*q)*(x*p+y*q) - -d*(-q)*(-q) = _
      linear_combination en
    have hnr := noRealLine x d a h (by omega) (by positivity) ht ha g _ hg hz hi
    rw [eu] at hi
    have away : ∀ n : ℤ, 1000 ≤ n → n < 5*(h*(a*s^2 - 2*b*s*q + c*q^2) - n^2)^4 := by
      rw [ex]
      have diff : (h*x)^7 - |h*y|^2 = h^2*d := by rw [sq_abs,← hd]; ring
      intro n hn
      exact squareStrip (h*x) |h*y| n hn (abs_nonneg _) (by
        have : 0 < h^2*d := by positivity
        linarith only [this,diff]) (by linarith only [diff,ht])
    by_cases e : h = 1
    · subst h
      simp only [one_pow,one_mul] at ht hsmall hg hlarge away
      have bad := h1 d a b c hd0 ht ha hl hr hc disc hsmall hpr g hg hm hnr s q hnq hs hcop away hi
      omega
    · have bad := h2 h d a b c (by omega) hd0 ht ha hl hr hc disc hsmall hpr g hg hm hnr s q hnq hs hcop away hi
      rw [ex] at bad
      omega

  have tailBound (x y : ℤ) (hx : 1146882 ≤ x)
      (hy : y^2 < x^7) : 929051699593 ≤ x^7-y^2 := by
    by_contra! h
    have hp : 0 < x.gcd y := by
      have e := Int.gcd_dvd_left x y
      by_contra! h'
      rw [show x.gcd y = 0 by omega, Nat.cast_zero,zero_dvd_iff] at e
      omega
    obtain ⟨u,v,hc,hu,hv⟩ := Int.exists_gcd_one hp
    let k : ℤ := x.gcd y
    have hk : 0 < k := by unfold k; exact_mod_cast hp
    have ex : x = k*u := hu.trans (mul_comm _ _)
    have ey : y = k*v := hv.trans (mul_comm _ _)
    have he : x^7-y^2 = k^2*(k^5*u^7-v^2) := by rw [ex,ey]; ring
    rw [he] at h
    have hd : 0 < k^5*u^7-v^2 := pos_of_mul_pos_right (he ▸ sub_pos.mpr hy) (sq_nonneg _)
    rw [ex] at hx
    have hu0 : 0 < u := pos_of_mul_pos_right (by omega : 0 < k*u) hk.le
    exact thueBound u v k _ hk hu0 (Int.isCoprime_iff_gcd_eq_one.mpr hc) hx rfl hd h
  intro p hp x y hx _ hy
  by_cases h : x < 98306
  · exact finiteWindow p hp x y hx h hy
  have hmax : ∀ r ∈ records, r.2 ≤ 929051699593 := by decide +kernel
  apply (hmax p hp).trans
  by_cases h' : x < 1146882
  · exact middleWindow x y (by omega) h' hy
  have e := tailBound (x : ℤ) (y : ℤ) (by omega) (by exact_mod_cast hy)
  have f : (929051699593 : ℤ) + (y : ℤ)^2 ≤ (x : ℤ)^7 := by linarith
  have g : 929051699593 + y^2 ≤ x^7 := by exact_mod_cast f
  omega

end OMA.R_oeis_a179784_R1
