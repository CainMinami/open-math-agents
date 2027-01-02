import OMAReductions.R_oeis_a375215_c2_R1
import Mathlib

/-!
Use the product to index each balanced pair without multiplicity.
A second moment over dyadic intervals suffices by Cauchy-Schwarz.
The diagonal costs at most one unit per interval, leaving a bound
of 168 for the normalized mean of the distinct ordered pairs.
-/

namespace OMA.R_oeis_a375215_c2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ j : ℕ, (∑ a ∈ (Finset.range (2^(j+1))).filter Nat.Prime,
          ((Finset.Ico a (a^2)).filter (fun b : ℕ =>
            b.Prime ∧ a*b ∈ Finset.Ico (2^j) (2^(j+1)) ∧ (a*b)^5 < ((a*b)^16 + 2^16).minFac)).card) ≤
    ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
      ¬n.Prime ∧ n < n.minFac^3 ∧ n^5 < (n^16+2^16).minFac).card

def H2 : Prop :=
  ∀ j N x : ℕ, 64 ≤ j → j ≤ N → x ≤ 2^j →
    (10*j^2*2^(N-j))^2*x ≤ (2^N)^2

def H3 : Prop :=
  ∀ (J : Finset ℕ) (w : ℕ → ℕ) (S : ℕ → Finset ℕ) (L : ℕ),
    (∀ j ∈ J, (w j)^2*(S j).card ≤ L^2) →
    (∑ j ∈ J, (w j)^2*(S j).offDiag.card) ≤ 168*J.card*L^2 →
    (∑ j ∈ J, w j*(S j).card) ≤ 13*(J.card*L)

def H4 : Prop :=
  let S := fun j : ℕ => ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
      ¬n.Prime ∧ n < n.minFac^3 ∧ n^5 < (n^16+2^16).minFac)
  ∃ M : ℕ, ∀ m ≥ M,
    (∑ j ∈ Ico (3*m) (4*m), (10*j^2*2^(4*m-j))^2*(S j).offDiag.card)
      ≤ 168*m*(2^(4*m))^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a375215_c2_R1.H2 := by
  rintro compress diag moment ⟨M,lim⟩
  refine ⟨M+64,?_⟩
  intro m hm
  let J := Ico (3*m) (4*m)
  let S := fun j : ℕ => ((Ico (2^j) (2^(j+1))).filter fun n : ℕ =>
      ¬n.Prime ∧ n < n.minFac^3 ∧ n^5 < (n^16+2^16).minFac)
  let w := fun j : ℕ => 10*j^2*2^(4*m-j)
  have size : J.card=m := by unfold J; rw [Nat.card_Ico]; omega
  have det (j : ℕ) (hj : j ∈ J) : (w j)^2*(S j).card ≤ (2^(4*m))^2 := by
    obtain ⟨l,u⟩ := mem_Ico.mp hj
    apply diag j (4*m) _ (by omega) u.le
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ico,pow_succ]
    omega
  have cost : (∑ j ∈ J, (w j)^2*(S j).offDiag.card) ≤ 168*J.card*(2^(4*m))^2 := by
    rw [size]
    exact lim m (by omega)
  have estimate := moment J w S (2^(4*m)) det cost
  rw [size] at estimate
  exact (sum_le_sum (s:=J) (fun j _ => Nat.mul_le_mul_left (w j) (compress j))).trans estimate

end OMA.R_oeis_a375215_c2_R1_H2_R1
