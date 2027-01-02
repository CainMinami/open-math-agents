-- corrects: mo-100595
import Mathlib

/-!
How about the Wadge rank of A union B when A and B are Wadge equivalent?,
https://mathoverflow.net/questions/100595
Credit: @pankajarm
On Baire space `ℕ → ℕ` (reductions as in the parent, complements allowed).
No determinacy is used. (1) an explicit set `bigU R`, built from `R` alone, with
`⋃ₙ Aₙ ≤_W bigU R` whenever every `Aₙ ≤_W R`, hence also (2) `A ∪ B ≤_W bigU R`;
(3) for `∅ ≠ R ≠ univ`, `R ≡_W Rᶜ` yet `R ∪ Rᶜ = univ` and `R` does not reduce to it, so the
union can drop strictly below. This is a partial answer: the ordinal bound on the Wadge rank
(e.g. below rank `A` `+ ω₁`, under AD) is not covered.
-/

namespace OMA.S_mo_100595_c2

open Set Topology

abbrev Baire := ℕ → ℕ

def WRed (A B : Set Baire) : Prop :=
  ∃ f : Baire → Baire, Continuous f ∧ (f ⁻¹' B = A ∨ f ⁻¹' Bᶜ = A)

def WEq (A B : Set Baire) : Prop := WRed A B ∧ WRed B A

/-- First digit `0`: the tail lies in `R`; first digit `≠ 0`: the tail lies outside `R`. -/
def tagged (R : Set Baire) : Set Baire :=
  {y | (y 0 = 0 ∧ (fun k => y (k + 1)) ∈ R) ∨ (y 0 ≠ 0 ∧ (fun k => y (k + 1)) ∉ R)}

/-- Some column `k ↦ x (Nat.pair n k)` of `x` lies in `tagged R`. -/
def bigU (R : Set Baire) : Set Baire :=
  {x | ∃ n : ℕ, (fun k => x (Nat.pair n k)) ∈ tagged R}

theorem main :
    (∀ (R : Set Baire) (A : ℕ → Set Baire), (∀ n, WRed (A n) R) →
      WRed (⋃ n, A n) (bigU R)) ∧
    (∀ R A B : Set Baire, WRed A R → WRed B R → WRed (A ∪ B) (bigU R)) ∧
    (∀ R : Set Baire, R ≠ ∅ → R ≠ univ →
      WEq R Rᶜ ∧ R ∪ Rᶜ = univ ∧ ¬ WRed R (R ∪ Rᶜ)) := by sorry

end OMA.S_mo_100595_c2
