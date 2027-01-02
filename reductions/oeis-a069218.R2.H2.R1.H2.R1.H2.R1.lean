import OMAReductions.R_oeis_a069218_R2_H2_R1_H2_R1
import Mathlib

/-! On entry to agreement modulo three, the divisibilities of the new
difference by six through ninety-six guarantee up to five successive means.
A bounded potential accounts for incomplete runs at a prefix boundary.
The remaining estimates concern the frequency and quality of entries. -/
namespace OMA.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a069218 Finset Filter
open OMA.R_oeis_a069218_R2_H2_R1_H2_R1 (primitive step_eq two_clear)
open OMA.R_oeis_a069218_R2_H2_R1 (incr)

def H1 : Prop :=
  let W : ℕ → ℕ → ℕ := fun x y : ℕ =>
    (if 6 ∣ (x:ℤ)-y then 1 else 0) + (if 12 ∣ (x:ℤ)-y then 1 else 0) +
    (if 24 ∣ (x:ℤ)-y then 1 else 0) + (if 48 ∣ (x:ℤ)-y then 1 else 0) +
    (if 96 ∣ (x:ℤ)-y then 1 else 0)
  ∀ x y z : ℕ, ¬ (3 ∣ x ∧ 3 ∣ y) → z = step (x+y) →
    W x y ≤ 5 ∧ W x y + (if x%3 ≠ y%3 ∧ y%3 = z%3 then W y z else 0) ≤
      (if x%6 = y%6 then 1 else 0) + W y z

def H2 : Prop :=
  ∀ (W V : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P],
    (∀ i, W i ≤ 5 ∧ W i + V i ≤ (if P i then 1 else 0) + W (i+1)) →
    ∀ n, (∑ i ∈ range n, V i) ≤ ((range n).filter P).card + 5

def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, 5*n ≤ 27*((range n).filter (fun i => a (i+1)%3 ≠ a (i+2)%3 ∧ a (i+2)%3 = a (i+3)%3)).card

def H4 : Prop :=
  let W : ℕ → ℕ → ℕ := fun x y : ℕ =>
    (if 6 ∣ (x:ℤ)-y then 1 else 0) + (if 12 ∣ (x:ℤ)-y then 1 else 0) +
    (if 24 ∣ (x:ℤ)-y then 1 else 0) + (if 48 ∣ (x:ℤ)-y then 1 else 0) +
    (if 96 ∣ (x:ℤ)-y then 1 else 0)
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    9*((range n).filter (fun i => a (i+1)%3 ≠ a (i+2)%3 ∧ a (i+2)%3 = a (i+3)%3)).card + 50 ≤
    10*∑ i ∈ range n, if a (i+1)%3 ≠ a (i+2)%3 ∧ a (i+2)%3 = a (i+3)%3 then
      W (a (i+2)) (a (i+3)) else 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a069218_R2_H2_R1_H2_R1.H2 := by
  intro hc ht ha hv N
  obtain ⟨M,hM⟩ := eventually_atTop.mp ha
  obtain ⟨n,hn,he⟩ := hv (max M N)
  have hm := hM n (by omega)
  let W : ℕ → ℕ → ℕ := fun x y : ℕ =>
    (if 6 ∣ (x:ℤ)-y then 1 else 0) + (if 12 ∣ (x:ℤ)-y then 1 else 0) +
    (if 24 ∣ (x:ℤ)-y then 1 else 0) + (if 48 ∣ (x:ℤ)-y then 1 else 0) +
    (if 96 ∣ (x:ℤ)-y then 1 else 0)
  have hu := ht (fun i => W (a (i+1)) (a (i+2)))
    (fun i => if a (i+1)%3 ≠ a (i+2)%3 ∧ a (i+2)%3 = a (i+3)%3 then W (a (i+2)) (a (i+3)) else 0)
    (fun i => a (i+1)%6 = a (i+2)%6)
    (fun i => hc _ _ _ (primitive i) (step_eq i)) n
  dsimp only [W] at hu he
  refine ⟨n,by omega,?_⟩
  omega

end OMA.R_oeis_a069218_R2_H2_R1_H2_R1_H2_R1
