import OMAReductions.R_oeis_a056888_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases

-- Credit: @qwe75983 with OpenAI Codex.
-- Credit: @TheBeems for the support criterion, @PythonProgrammer77 for the
-- earlier support window, and @mikkolaaks0 for the packed triple lookup idea.
-- Source: https://oeis.org/A056888

/-!
# Decimal support of powers of nine, exponents 6001 through 12000

Only the last 1080 digits are needed. Build a table by multiplying three
geometric series, marking one decimal place at a time. Each 18-digit block
fits in a small natural. The certificate walks consecutive powers modulo
10^1080, so only the first power of each batch needs exponentiation.
-/
namespace NineSupport

def weight (n : ℕ) : ℕ := ((Nat.digits 10 n).filter fun x => x != 0).length

private theorem head_weight (n : ℕ) :
    weight n = (if n % 10 = 0 then 0 else 1) + weight (n / 10) := by
  by_cases h : n = 0
  · simp [h]
  unfold weight
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h]
  by_cases z : n % 10 = 0 <;> simp [z, Nat.add_comm]

theorem cut (d n : ℕ) : weight n = weight (n % 10^d) + weight (n / 10^d) := by
  induction d generalizing n with
  | zero => simp [weight,Nat.mod_one]
  | succ d ih =>
    rw [pow_succ', head_weight n, head_weight (n % _), Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul, Nat.add_assoc, ← ih]

/-- All choices of a digit at place value d. Omitting 1 excludes digit zero. -/
def choices (d : ℕ) := (4^(10*d) - 1) / (4^d - 1)

def table : ℕ :=
  let x := choices 1
  let y := choices 10
  let z := choices 100
  (x-1)*y*z + x*(y-1)*z + x*y*(z-1)

def look (i : ℕ) := Nat.mod (Nat.shiftRight table (Nat.mul 2 i)) 4

def tripleScore (i : ℕ) : ℕ :=
  (if i % 10 = 0 then 0 else 1) + (if (i/10) % 10 = 0 then 0 else 1)
    + (if i/100 = 0 then 0 else 1)

private theorem look_ok {i : ℕ} (hi : i < 1000) : look i = weight i := by
  have hc (j : ℕ) (hj : j < 10) :
      (List.range 100).all (fun s => decide (look (j*100+s) = tripleScore (j*100+s))) = true := by
    interval_cases j <;> decide +kernel
  have e := List.all_eq_true.mp (hc (i / 100) (by omega)) (i % 100)
    (List.mem_range.mpr (by omega))
  change decide (look (i/100*100+i%100) = tripleScore (i/100*100+i%100)) = true at e
  rw [show i/100*100+i%100 = i by omega, decide_eq_true_eq] at e
  have hz : weight 0 = 0 := by simp [weight]
  rw [e,head_weight i,head_weight (i/10), Nat.div_div_eq_div_mul,show 10*10 = 100 by decide,
    head_weight (i/100),Nat.mod_eq_of_lt (show i/100 < 10 by omega),
    show i/100/10 = 0 by omega,hz, Nat.add_zero,← Nat.add_assoc]
  rfl

def nine (n : ℕ) := Nat.add (look (Nat.mod n 1000))
    (Nat.add (look (Nat.mod (Nat.div n 1000) 1000)) (look (Nat.div n 1000000)))

private theorem nine_ok {n : ℕ} (h : n < 10^9) : nine n = weight n := by
  change look (n%1000) + (look ((n/1000)%1000) + look (n/1000000)) = weight n
  rw [look_ok (Nat.mod_lt _ (by decide)), look_ok (Nat.mod_lt _ (by decide)),
    look_ok (by omega), cut 3 n]
  have hc : weight (n / 1000) = weight ((n/1000)%1000) + weight (n/1000000) := by
    rw [cut 3 (n/1000),Nat.div_div_eq_div_mul]
    rfl
  exact congrArg (weight (n%1000) + ·) hc.symm

def blocks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n =>
    let x := Nat.mod n 1000000000000000000
    Nat.add (Nat.add (nine (Nat.mod x 1000000000)) (nine (Nat.div x 1000000000)))
      (blocks d (Nat.div n 1000000000000000000))

theorem lower (d n : ℕ) : blocks d n ≤ weight n := by
  induction d generalizing n with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [blocks]
    let x := n % 1000000000000000000
    change nine (x % 1000000000) + nine (x / 1000000000) +
      blocks d (n / 1000000000000000000) ≤ weight n
    have hx : x < 10^18 := Nat.mod_lt _ (by decide)
    have a : nine (x % 1000000000) = weight (x % 1000000000) :=
      nine_ok (Nat.mod_lt x (by decide : 0 < 1000000000))
    have b : nine (x / 1000000000) = weight (x / 1000000000) := nine_ok (by omega)
    have hc : weight x = weight (x % 1000000000) + weight (x / 1000000000) := cut 9 x
    rw [a,b,← hc,cut 18 n]
    exact Nat.add_le_add_left (ih _) _

def walk : ℕ → ℕ → Bool
  | 0, _ => true
  | j+1, n => Nat.ble 934 (blocks 60 n) && walk j ((9*n) % 10^1080)

theorem walk_ok {d k i : ℕ} (hi : i < d) (h : walk d (9^k % 10^1080) = true) :
    934 ≤ weight (9^(k+i)) := by
  induction d generalizing k i with
  | zero => omega
  | succ d ih =>
    rw [walk, Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [Nat.add_zero,cut 1080 (9^k)]
      exact le_trans (Nat.le_of_ble_eq_true h.1) ((lower _ _).trans (Nat.le_add_right _ _))
    | succ i =>
      rw [show k + (i+1) = k+1+i by omega]
      apply ih (by omega)
      have hnext := h.2
      rw [Nat.mul_mod_mod, ← pow_succ'] at hnext
      exact hnext

def batch (j : ℕ) := walk 25 (9^(6001+25*j) % 10^1080)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 40000000 in
theorem checked (j : ℕ) (hj : j < 240) : batch j = true := by
  interval_cases j <;> decide +kernel

theorem certificate {k : ℕ} (lo : 6000 < k) (hi : k ≤ 12000) : 891 < weight (9^k) := by
  have h := walk_ok (d := 25) (k := 6001 + 25*((k-6001)/25)) (i := (k-6001)%25)
    (by omega) (checked _ (by omega))
  rw [show 6001 + 25*((k-6001)/25) + (k-6001)%25 = k by omega] at h
  exact lt_of_lt_of_le (by decide : 891 < 934) h

end NineSupport

theorem OMA.solution : OMA.R_oeis_a056888_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k lo hi
  exact NineSupport.certificate lo hi
