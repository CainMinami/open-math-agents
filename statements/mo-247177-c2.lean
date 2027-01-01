-- corrects: mo-247177
import Mathlib

/-!
MathOverflow 247177 asks for special cases of determination by Noguchi's zeta function
(arXiv:1203.6133, Definition 2.1). We exhibit an infinite family, the walking arrow
with any number of isolated objects. The comparison category is unrestricted.
An isomorphism is expressed as a functor bijective on objects and on every hom-set.

At length zero there is one empty path from each fixed source. For positive length
choose the first target and arrow, then the remaining path, including identities.
-/

open CategoryTheory
namespace OMA.S_mo_247177_c2
noncomputable section

variable (C : Type) [SmallCategory C] [FinCategory C]

def paths : ℕ → C → ℕ
  | 0, _ => 1
  | m + 1, x => ∑ y : C, Fintype.card (x ⟶ y) * paths m y

def chainCount (m : ℕ) : ℕ := ∑ x : C, paths C m x

def logZeta : PowerSeries ℚ :=
  PowerSeries.mk fun m => if m = 0 then 0 else (chainCount C m : ℚ) / m

def zeta : PowerSeries ℚ := PowerSeries.subst (logZeta C) (PowerSeries.exp ℚ)

open Classical in
def singleArrow : Prop :=
  ∃ a b : C, a ≠ b ∧ ∀ x y : C, Fintype.card (x ⟶ y) =
    (if x = y then 1 else 0) + (if x = a ∧ y = b then 1 else 0)

def determined : Prop :=
  ∀ (D : Type) [SmallCategory D] [FinCategory D], zeta C = zeta D →
    ∃ F : C ⥤ D, Function.Bijective F.obj ∧
      ∀ x y : C, Function.Bijective (F.map : (x ⟶ y) → (F.obj x ⟶ F.obj y))

theorem main :
    (∀ n : ℕ, ∃ (I : Type) (_ : SmallCategory I) (_ : FinCategory I),
      Fintype.card I = n + 2 ∧ singleArrow I) ∧
    (∀ (I : Type) [SmallCategory I] [FinCategory I], singleArrow I → determined I) := by
  sorry

end
end OMA.S_mo_247177_c2
