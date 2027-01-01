import OMAReductions.R_OeisA182510_conjecture2_R2_H1_R1_H2_R1_H2_R1

-- Step OeisA182510.conjecture2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA182510.conjecture2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ K : ℕ, 600 < K → K ≤ 1200 → ∃ M ≥ K, ∀ i < 6,     ((Finset.range (M + i)).filter (fun j => OeisA182510.a j < 0)).card <       ((Finset.range (M + i)).filter (fun j => 0 < OeisA182510.a j)).card
-- Credit: @AmbiguousBazooka (sign balance, state recurrence and witness)
-- Source: https://lefttosolve.com/r/187432#proofs/OeisA182510.conjecture2.R2.H1.R1.H2.R1.H1.lean

namespace OMA.A182510Run
open OeisA182510

def D (n : ℕ) : ℤ :=
  (((Finset.range n).filter (fun i => 0 < a i)).card : ℤ) -
    (((Finset.range n).filter (fun i => a i < 0)).card : ℤ)

def score (x : ℤ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem nextD (n : ℕ) : D (n + 1) = D n + score (a n) := by
  unfold D score
  rw [Finset.range_add_one]
  by_cases h : 0 < a n <;> by_cases h' : a n < 0 <;>
    simp [Finset.filter_insert, h, h'] <;> omega

def State (n : ℕ) (x y d : ℤ) : Prop :=
  x = a n ∧ y = a (n + 1) ∧ d = D n

theorem step {n : ℕ} {x y d : ℤ} (h : State n x y d) :
    State (n + 1) y (Int.xor y (n + 2 : ℤ) - x) (d + score x) := by
  rcases h with ⟨rfl, rfl, rfl⟩
  exact ⟨rfl, by rw [a], (nextD n).symm⟩

def run (u v b : ℤ) : ℕ → ℕ → ℤ → ℤ → ℤ → Bool
  | 0, _, x, y, d => decide (x = u ∧ y = v ∧ d = b)
  | l + 1, n, x, y, d =>
    run u v b l (n + 1) y (Int.xor y (n + 2 : ℤ) - x) (d + score x)

theorem block (l n : ℕ) {x y d : ℤ} (u v b : ℤ)
    (h : State n x y d) (hr : run u v b l n x y d = true) :
    State (n + l) u v b := by
  induction l generalizing n x y d with
  | zero =>
    simp only [run, decide_eq_true_eq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact h
  | succ l ih =>
    simp only [run] at hr
    rw [show n + (l + 1) = n + 1 + l by omega]
    exact ih _ (step h) hr

private theorem start : State 0 0 1 0 := by
  simp [State, D, a]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s2048 : State 2048 (-237999) (-92889) (-16) :=
  block 2048 0 (-237999) (-92889) (-16) start (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s4096 : State 4096 240004 117838 (-20) :=
  block 2048 2048 240004 117838 (-20) s2048 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s6144 : State 6144 (-280576) (-972799) (-16) :=
  block 2048 4096 (-280576) (-972799) (-16) s4096 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s8192 : State 8192 (-1218991) 204071 (-18) :=
  block 2048 6144 (-1218991) 204071 (-18) s6144 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s10240 : State 10240 1315204 3490894 (-18) :=
  block 2048 8192 1315204 3490894 (-18) s8192 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s12288 : State 12288 3747840 (-1286143) (-16) :=
  block 2048 10240 3747840 (-1286143) (-16) s10240 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s14336 : State 14336 (-5218735) (-3783385) (-16) :=
  block 2048 12288 (-5218735) (-3783385) (-16) s12288 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s16384 : State 16384 1894788 5393486 (-18) :=
  block 2048 14336 1894788 5393486 (-18) s14336 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s18432 : State 18432 1894400 1107969 (-16) :=
  block 2048 16384 1894400 1107969 (-16) s16384 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s20480 : State 20480 (-2292143) (-2831065) (-14) :=
  block 2048 18432 (-2292143) (-2831065) (-14) s18432 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s22528 : State 22528 (-814716) 3163214 (-18) :=
  block 2048 20480 (-814716) 3163214 (-18) s20480 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s24576 : State 24576 3481600 (-630783) (-16) :=
  block 2048 22528 3481600 (-630783) (-16) s22528 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s26624 : State 26624 (-4948399) (-5589721) 2 :=
  block 2048 24576 (-4948399) (-5589721) 2 s24576 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s28672 : State 28672 (-1275516) 5811278 0 :=
  block 2048 26624 (-1275516) 5811278 0 s26624 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s30720 : State 30720 8755200 1312769 0 :=
  block 2048 28672 8755200 1312769 0 s28672 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s32768 : State 32768 (-8190383) (-8454873) 2 :=
  block 2048 30720 (-8190383) (-8454873) 2 s30720 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s34816 : State 34816 8450436 12411982 (-2) :=
  block 2048 32768 8450436 12411982 (-2) s32768 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 13000000 in
private theorem s36509 : State 36509 8508286 53112 1 :=
  block 1693 34816 8508286 53112 1 s34816 (by decide +kernel)

private theorem s36510 : State 36510 53112 (-8491415) 2 :=
  block 1 36509 53112 (-8491415) 2 s36509 (by decide +kernel)

private theorem s36511 : State 36511 (-8491415) (-8515247) 3 :=
  block 1 36510 (-8491415) (-8515247) 3 s36510 (by decide +kernel)

private theorem s36512 : State 36512 (-8515247) 12679 2 :=
  block 1 36511 (-8515247) 12679 2 s36511 (by decide +kernel)

private theorem s36513 : State 36513 12679 8564180 1 :=
  block 1 36512 12679 8564180 1 s36512 (by decide +kernel)

private theorem s36514 : State 36514 8564180 8516080 2 :=
  block 1 36513 8564180 8516080 2 s36513 (by decide +kernel)


-- ひとつの開始点で、それ以前のすべての下限を扱える。
theorem witness (K : ℕ) (hK : K ≤ 36509) :
    ∃ M ≥ K, ∀ i < 6,
      ((Finset.range (M + i)).filter (fun j => a j < 0)).card <
        ((Finset.range (M + i)).filter (fun j => 0 < a j)).card := by
  refine ⟨36509, hK, ?_⟩
  intro i hi
  have hD : 0 < D (36509 + i) := by
    interval_cases i
    · rw [← s36509.2.2]; omega
    · rw [← s36510.2.2]; omega
    · rw [← s36511.2.2]; omega
    · rw [← s36512.2.2]; omega
    · rw [← s36513.2.2]; omega
    · rw [← s36514.2.2]; omega

  unfold D at hD
  omega

end OMA.A182510Run

theorem OMA.solution : OMA.R_OeisA182510_conjecture2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro K _ hK
  exact OMA.A182510Run.witness K (hK.trans (by decide))
