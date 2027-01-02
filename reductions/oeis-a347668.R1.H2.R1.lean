import OMAReductions.R_oeis_a347668_R1
import Mathlib

open OMA.S_oeis_a347668 OMA.R_oeis_a347668_R1 Function

/-!
# A Diophantine test for skipped even heights

One bit encodes either division by two or an odd step immediately
followed by division by two. A binary list acts by a rational affine
map. Integrality of the endpoint forces every intermediate parity.
The open comparison concerns integer equations for two pairs of lists.
No simulation fuel, record indices or termination oracle is used.
-/

namespace OMA.R_oeis_a347668_R1_H2_R1

/-- Any overshoot certified by two affine words admits a smaller seed
with certificates at the requested height. -/
def H1 : Prop :=
  let B := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
      if b then (3*v.1,v.1+2*v.2) else (v.1,2*v.2)) (1,0)
  let reach := fun x y : ℕ => ∃ w : List Bool, (B w).1*x + (B w).2 = 2^w.length*y
  ∀ e m z u : ℕ, Even e → 2 < e → Odd m →
    m%32 ∈ ({7,15,27,31} : Set ℕ) → m%3 ≠ 2 →
    3*m+1 < 2^e → u%3 = 2 → 3*z+1 = 2^(e+1)*u →
    (∃ w : List Bool, 4 ≤ w.length ∧ (B w).1*m + (B w).2 = 2^w.length*z) →
    reach u 1 →
    ∃ j a b : ℕ, 1 ≤ j ∧ j < m ∧ reach j a ∧ 3*a+1 = 2^e*b ∧ reach b 1

/-- Reachability of an odd target and a bound on the length of any
affine certificate for that target. -/
def H2 : Prop :=
  let B := fun w : List Bool => w.foldr (fun b (v : ℕ × ℕ) =>
      if b then (3*v.1,v.1+2*v.2) else (v.1,2*v.2)) (1,0)
  ∀ x y : ℕ, Odd y →
    (((∃ i, collatz^[i] x = y) ↔
        ∃ w : List Bool, (B w).1*x + (B w).2 = 2^w.length*y) ∧
     ∀ w : List Bool, (B w).1*x + (B w).2 = 2^w.length*y →
       2^w.length*(y+1) ≤ 3^w.length*(x+1))

/-- Detection of a long halving run by its preceding odd input. -/
def H3 : Prop :=
  ∀ m e : ℕ, 1 ≤ m → 3 ≤ e →
    ((Odd m ∧ (e:ℤ) ≤ L m) →
      ∃ z u, (∃ i, collatz^[i] m = z) ∧ 3*z+1 = 2^e*u ∧ ∃ i, collatz^[i] u = 1) ∧
    ((∃ z u, (∃ i, collatz^[i] m = z) ∧ 3*z+1 = 2^e*u ∧ ∃ i, collatz^[i] u = 1) →
      (e:ℤ) ≤ L m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a347668_R1.H2 := by
  intro compare words peak e m ev he recM classes mod3 size high
  have om : Odd m := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at classes
    rw [Nat.odd_iff]
    omega
  obtain ⟨z,u,path,eq,fin⟩ := (peak m (e+1) recM.1 (by omega)).1 ⟨om,by omega⟩
  have odd_of_eq (v b k : ℕ) (h : 0 < k) (relation : 3*v+1 = 2^k*b) : Odd v := by
    have dv : 2 ∣ 3*v+1 := by
      rw [relation]
      exact dvd_mul_of_dvd_left (show 2 ∣ 2^k from Nat.pow_dvd_pow 2 (by omega : 1 ≤ k)) _
    rw [Nat.odd_iff]
    omega
  have oz := odd_of_eq z u (e+1) (by omega) eq
  have pm : 2^(e+1)%3 = 2 := by
    obtain ⟨k,hk⟩ := ev
    rw [hk,← two_mul,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  have ru : u%3 = 2 := by
    have h : (3*z+1)%3 = (2^(e+1)*u)%3 := congrArg (fun x : ℕ => x%3) eq
    rw [Nat.mul_mod (2^(e+1)),pm] at h
    omega
  obtain ⟨w,hw⟩ := (words m z oz).1.mp path
  have long : 4 ≤ w.length := by
    have growth := (words m z oz).2 w hw
    have scale : 4*2^e ≤ 3*z+1 := by
      rw [eq,pow_succ, mul_assoc,mul_comm 4]
      exact Nat.mul_le_mul_left _ (by omega)
    have mp := recM.1
    by_contra! short
    interval_cases w.length <;> norm_num at growth <;> omega
  have one : Odd (1:ℕ) := by decide
  obtain ⟨j,v,b,hj,lt,toV,relation,endB⟩ := compare e m z u ev he om classes mod3
    size ru eq ⟨w,long,hw⟩ ((words u 1 one).1.mp fin)
  exact ⟨j,hj,lt,(peak j e hj he).2 ⟨v,b,
    (words j v (odd_of_eq v b e (by omega) relation)).1.mpr toV,relation,
    (words b 1 one).1.mpr endB⟩⟩

end OMA.R_oeis_a347668_R1_H2_R1
