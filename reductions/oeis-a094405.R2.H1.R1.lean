import OMAReductions.R_oeis_a094405_R2
import Mathlib

open OMA.S_oeis_a094405

namespace OMA.R_oeis_a094405_R2_H1_R1

/-- A short block of small quotients and remainders forces a constant
quotient forever. While the quotient is constant the deviation doubles. -/
def H1 : Prop :=
  ∀ s : ℕ → ℕ, (∀ i ≥ 2, s (i+1) = s i + s i % i) →
    ∀ N t x : ℕ, 0 < N → N ≤ 2^t → 2*N ≤ x →
    (∀ j ≤ t, s (x+j)/(x+j) < N ∧ s (x+j)%(x+j) < N) →
    ∀ i ≥ x, s i / i = s x / x

/-- Partition a dyadic interval into blocks. Each block with a large
remainder costs at least N units of growth. -/
def H2 : Prop :=
  ∀ s : ℕ → ℕ, (∀ i ≥ 2, s (i+1) = s i + s i % i) →
    ∀ N t : ℕ, 0 < N → s (4*N) < N * (2*N/(t+1)) →
    ∃ x : ℕ, 2*N ≤ x ∧ x+t < 4*N ∧
      ∀ j ≤ t, s (x+j)/(x+j) < N ∧ s (x+j)%(x+j) < N

/-- A single small partial sum at a dyadic endpoint for each seed. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ t : ℕ,
    let N : ℕ := 2^t
    let total := (step m (4*N-1)).2
    total < N * (2*N/(t+1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a094405_R2.H1 := by
  intro lock blocks small m hm
  let s (n : ℕ) := (step m (n-1)).2
  have h (i : ℕ) (hi : 2 ≤ i) : s (i+1) = s i + s i % i := by
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
    rfl
  obtain ⟨t,ht⟩ := small m hm
  have p : 0 < 2^t := by positivity
  obtain ⟨x,hx,_,b⟩ := blocks s h (2^t) t p ht
  have eq := lock s h (2^t) t x p le_rfl hx b
  refine ⟨x,1,by omega,by decide,?_⟩
  let funs := fun i : ℕ => fun j : Fin 1 =>
    decide (s (x+i+j.val)/(x+i+j.val) < s (x+i+j.val+1)/(x+i+j.val+1))
  have he : funs = fun _ _ => false := by
    funext i j
    unfold funs
    rw [eq _ (by omega),eq (x+i+j.val+1) (by omega)]
    simp
  change (Set.range funs).ncard ≤ 1
  simp [he]

end OMA.R_oeis_a094405_R2_H1_R1

