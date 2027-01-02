import OMAStatements.S_positivity_order_6
import Mathlib

-- Reduction positivity-order-6.R2
-- Credit: @TheBeems

namespace OMA.R_positivity_order_6_R2

open OMA.S_positivity_order_6

/- Equality of the signed response and its absolute mass forces the sign
of every coefficient, including a possibly negative constant term. -/
lemma mass_test (f : ℕ → ℝ) (z : ℝ) (hs : HasSum f z)
    (ha : Summable (fun i => |f i|)) :
    (∑' i, |f i|) ≤ z ↔ ∀ i, 0 ≤ f i := by
  constructor
  · intro h i
    by_contra! hi
    have hl : f i < |f i| := lt_of_lt_of_le hi (abs_nonneg _)
    have ht : (∑' j, f j) < ∑' j, |f j| :=
      hs.summable.tsum_lt_tsum (fun j => le_abs_self (f j)) hl ha
    rw [hs.tsum_eq] at ht
    exact (not_lt_of_ge h) ht
  · intro h
    have he : (fun i => |f i|) = f := funext fun i => abs_of_nonneg (h i)
    exact le_of_eq (by rw [he, hs.tsum_eq])

/- Compute a discount and a rational signed sum. One can seek these from
the ordinary rational generating function evaluated inside its disk, with
the discount chosen by a coefficient norm bound. Denominators use successors. -/
def H1 : Prop :=
  ∃ D : (List ℤ × List ℤ) → ℕ × ℤ × ℕ, Computable D ∧
    ∀ x : List ℤ × List ℤ, x.1.length = 6 → x.2.length = 6 →
      let d := D x
      let f := fun n : ℕ => (term x.1 x.2 n : ℝ) / ((d.1 : ℝ) + 1)^n
      Summable (fun n => |f n|) ∧ HasSum f ((d.2.1 : ℝ) / ((d.2.2 : ℝ) + 1))

/- The exact threshold problem for absolutely summable discounted responses.
The algorithm is total, with no correctness condition on divergent responses.
The rational threshold here is arbitrary and need not be the signed sum.
A numerical approximation without an equality test would not suffice. -/
def H2 : Prop :=
  ∃ test : ((List ℤ × List ℤ) × (ℕ × ℤ × ℕ)) → Bool, Computable test ∧
    ∀ (x : List ℤ × List ℤ) (d : ℕ × ℤ × ℕ),
      let f := fun n : ℕ => (term x.1 x.2 n : ℝ) / ((d.1 : ℝ) + 1)^n
      (x.1.length = 6 → x.2.length = 6 → Summable (fun n => |f n|)) →
      (test (x, d) = true ↔ x.1.length = 6 ∧ x.2.length = 6 ∧
        (∑' n, |f n|) ≤ (d.2.1 : ℝ) / ((d.2.2 : ℝ) + 1))

theorem main : H1 → H2 → type_of% @OMA.S_positivity_order_6.main := by
  rintro ⟨D, hD, hs⟩ ⟨test, ht, spec⟩
  have hg : Computable (fun x => (x, D x)) := Computable.id.pair hD
  have hpred : ComputablePred (fun x => test (x, D x) = true) := by
    have hb : Computable (fun x => decide (test (x, D x) = true)) := by
      refine (ht.comp hg).of_eq ?_
      intro x
      change test (x, D x) = decide (test (x, D x) = true)
      cases test (x, D x) <;> rfl
    exact Computable.computablePred hb
  refine ComputablePred.of_eq hpred ?_
  intro x
  change test (x, D x) = true ↔ Positive x
  rw [spec x (D x) (fun hc hu => (hs x hc hu).1)]
  unfold Positive
  refine and_congr_right fun hc => and_congr_right fun hu => ?_
  have h := hs x hc hu
  refine (mass_test _ _ h.2 h.1).trans ?_
  apply forall_congr'
  intro n
  have hp : 0 < (((D x).1 : ℝ) + 1)^n := by positivity
  change 0 ≤ (term x.1 x.2 n : ℝ) / (((D x).1 : ℝ) + 1)^n ↔ _
  rw [le_div_iff₀ hp, zero_mul]
  exact_mod_cast Iff.rfl

end OMA.R_positivity_order_6_R2
