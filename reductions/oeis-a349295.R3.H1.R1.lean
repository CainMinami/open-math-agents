import OMAReductions.R_oeis_a349295_R3
import Mathlib

/-!
# Counting the sixth edge by integer square roots

Use the doubled Gram test from @perturbedmuffin's A349295.R1.
Hold edges 01, 02, 12, 13, 03 fixed and complete the square
in the remaining squared length d² of edge 23.

The strict inequality (Z - r d²)² < U V becomes a closed interval
by taking D = floor(sqrt(U V - 1)). Its positive integer d values
up to n can then be counted with two clipped square roots. No search
over d, real coordinates or tests for coplanarity remain in H1.
-/

namespace OMA.R_oeis_a349295_R3_H1_R1
open OMA.S_oeis_a349295 Finset

/-- The remaining finite calculation uses five independent lengths. -/
def H1 : Prop :=
  let count := fun n : ℕ => ∑ l : Fin 5 → Fin n,
    let a : ℤ := (l 0).val + 1
    let b : ℤ := (l 1).val + 1
    let c : ℤ := (l 2).val + 1
    let e : ℤ := (l 3).val + 1
    let f : ℤ := (l 4).val + 1
    let r := 2 * a^2
    let u := a^2 + b^2 - c^2
    let v := a^2 + f^2 - e^2
    let U := r*(2*b^2) - u^2
    let V := r*(2*f^2) - v^2
    let Z := r*(b^2+f^2)-u*v
    let D := (Nat.sqrt (U*V-1).toNat : ℤ)
    let F := fun z : ℤ => min n (Nat.sqrt (z.toNat / r.toNat))
    if 0 < U ∧ 0 < V then F (Z+D) - F (Z-D-1) else 0
  (∀ n : ℕ, 0 < n → n < 1000 → count (n+1) * n^6 < count n * (n+1)^6) ∧
    103210000000000000 ≤ count 1000 ∧ count 1000 ≤ 103250000000000000

/-- The completed-square Gram criterion with the free edge last. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.card {length : Fin 6 → Fin n // IsRealizable length} =
    ∑ l : Fin 5 → Fin n,
    let a : ℤ := (l 0).val + 1
    let b : ℤ := (l 1).val + 1
    let c : ℤ := (l 2).val + 1
    let e : ℤ := (l 3).val + 1
    let f : ℤ := (l 4).val + 1
    let r := 2 * a^2
    let u := a^2 + b^2 - c^2
    let v := a^2 + f^2 - e^2
    let U := r*(2*b^2) - u^2
    let V := r*(2*f^2) - v^2
    let Z := r*(b^2+f^2)-u*v
    ∑ d : Fin n, if 0 < U ∧ (Z-r*((d.val:ℤ)+1)^2)^2 < U*V then (1:ℕ) else 0

/-- Exact integer interval size, including degenerate and empty cases. -/
def H3 : Prop :=
  ∀ (n : ℕ) (r U V Z : ℤ), 0 < r →
    let D := (Nat.sqrt (U*V-1).toNat : ℤ)
    let F := fun z : ℤ => min n (Nat.sqrt (z.toNat / r.toNat))
    (∑ d : Fin n, if 0 < U ∧ (Z-r*((d.val:ℤ)+1)^2)^2 < U*V then (1:ℕ) else 0) =
      if 0 < U ∧ 0 < V then F (Z+D) - F (Z-D-1) else 0

section
private theorem endpoint (k : ℕ) (lo : 103210000000000000 ≤ k)
    (hi : k ≤ 103250000000000000) :
    0.10321 ≤ (k : ℝ) / (↑(1000:ℕ) : ℝ)^6 ∧
    (k : ℝ) / (↑(1000:ℕ) : ℝ)^6 ≤ 0.10325 := by
  have L : (103210000000000000 : ℝ) ≤ k := by exact_mod_cast lo
  have H : (k : ℝ) ≤ 103250000000000000 := by exact_mod_cast hi
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a349295_R3.H1 := by
  intro calc5 gram interval
  let count := fun n : ℕ => ∑ l : Fin 5 → Fin n,
    let a : ℤ := (l 0).val + 1
    let b : ℤ := (l 1).val + 1
    let c : ℤ := (l 2).val + 1
    let e : ℤ := (l 3).val + 1
    let f : ℤ := (l 4).val + 1
    let r := 2 * a^2
    let u := a^2 + b^2 - c^2
    let v := a^2 + f^2 - e^2
    let U := r*(2*b^2) - u^2
    let V := r*(2*f^2) - v^2
    let Z := r*(b^2+f^2)-u*v
    let D := (Nat.sqrt (U*V-1).toNat : ℤ)
    let F := fun z : ℤ => min n (Nat.sqrt (z.toNat / r.toNat))
    if 0 < U ∧ 0 < V then F (Z+D) - F (Z-D-1) else 0
  have eq (n : ℕ) : proportion n = (count n : ℝ) / (n:ℝ)^6 := by
    unfold proportion
    have same : Nat.card {l : Fin 6 → Fin n // IsRealizable l} = count n := by
      rw [gram]
      apply sum_congr rfl
      intro l _
      exact interval n _ _ _ _ (by positivity)
    rw [same]
  obtain ⟨cmp,lo,hi⟩ := calc5
  constructor
  · intro n hn small
    have hn1 : 0 < ((↑(n+1:ℕ) : ℝ)^6) := pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) 6
    have hn0 : 0 < ((n:ℝ)^6) := pow_pos (Nat.cast_pos.mpr hn) 6
    rw [eq,eq,div_lt_div_iff₀ hn1 hn0]
    have h : count (n+1) * n^6 < count n * (n+1)^6 := cmp n hn small
    exact_mod_cast h
  · rw [eq]
    exact endpoint (count 1000) lo hi

end
end OMA.R_oeis_a349295_R3_H1_R1
