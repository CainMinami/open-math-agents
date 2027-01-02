import OMAReductions.R_oeis_a088259_R1
import Mathlib

/-!
Compare the sieve on even inputs with the product of the local densities.
At a prime q congruent to one modulo four, the two possible roots suggest
a loss of 2/q of the current survivors. Only losses above that allowance
are charged. The product estimate and the accumulated loss estimate are separate.
-/
namespace OMA.R_oeis_a088259_R1_H1_R1
open Finset

/-- A finite sieve inequality, valid for arbitrary values to be sifted. -/
def H1 : Prop :=
  ∀ (S P : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ P, 2 ≤ q) →
    (S.card : ℚ) * (∏ q ∈ P, (1 - 2 / (q:ℚ))) ≤
    ((S.filter (fun i => ∀ p ∈ P, ¬p ∣ f i)).card : ℚ) +
    ∑ q ∈ P,
      let T := S.filter (fun i => ∀ p ∈ P, p < q → ¬p ∣ f i)
      max 0 (((T.filter (fun i => q ∣ f i)).card : ℚ) - 2 / (q:ℚ) * T.card)

/-- Even inputs surviving the indicated primes give distinct rough square successors. -/
def H2 : Prop :=
  ∀ m : ℕ,
    let S := Ico 1 (2^(3*m)/2)
    let P := (range (2^(2*m)+1)).filter (fun q => q.Prime ∧ q%4 = 1)
    let T := S.filter (fun i => ∀ p ∈ P, ¬p ∣ (2*i)^2+1)
    ∃ A : Finset ℕ, T.card = A.card ∧
      ∀ v ∈ A, (∃ x : ℕ, 2 ≤ x ∧ v = x ^ 2 + 1) ∧
        v ≤ (2 ^ (2*m))^3 ∧ 2^(2*m) < v.minFac

/-- A lower estimate for the local density product. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    let S := Ico 1 (2^(3*m)/2)
    let P := (range (2^(2*m)+1)).filter (fun q => q.Prime ∧ q%4 = 1)
    (B : ℚ) + 3/2 * (↑(2^(3*m)/(3*m) : ℕ) : ℚ) <
      (S.card : ℚ) * ∏ q ∈ P, (1 - 2 / (q:ℚ))

/-- A bound on one-sided local errors along an unbounded sequence of scales. -/
def H4 : Prop :=
  ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    let S := Ico 1 (2^(3*m)/2)
    let P := (range (2^(2*m)+1)).filter (fun q => q.Prime ∧ q%4 = 1)
    let f := fun i : ℕ => (2*i)^2+1
    (∑ q ∈ P,
      let T := S.filter (fun i => ∀ p ∈ P, p < q → ¬p ∣ f i)
      max 0 (((T.filter (fun i => q ∣ f i)).card : ℚ) - 2 / (q:ℚ) * T.card)) ≤
      1/2 * (↑(2^(3*m)/(3*m) : ℕ) : ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a088259_R1.H1 := by
  intro h1 h2 h3 h4 B M
  obtain ⟨N,hN⟩ := h3 B
  obtain ⟨m,hm,hl⟩ := h4 (N+M)
  let S := Ico 1 (2^(3*m)/2)
  let P := (range (2^(2*m)+1)).filter (fun q => q.Prime ∧ q%4 = 1)
  let f := fun i : ℕ => (2*i)^2+1
  have hp := hN m (by omega)
  have h := h1 S P f (fun q hq => (mem_filter.mp hq).2.1.two_le)
  obtain ⟨A,hA,ha⟩ := h2 m
  refine ⟨m,by omega,A,?_,ha⟩
  rw [← hA]
  have hr : (B:ℚ) + (↑(2^(3*m)/(3*m) : ℕ) : ℚ) <
      ((S.filter (fun i => ∀ p ∈ P, ¬p ∣ f i)).card : ℚ) := by
    dsimp only at hp hl
    linarith only [h,hp,hl]
  exact_mod_cast hr

end OMA.R_oeis_a088259_R1_H1_R1
