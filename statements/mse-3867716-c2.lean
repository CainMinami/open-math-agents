-- corrects: mse-3867716
import Mathlib

/-!
The question https://math.stackexchange.com/questions/3867716 asks for an
example, not a decision of the example. Is the 30-mark Golomb ruler of
Atkinson and Hassenklover (1984) optimal? The bounds table at
https://leapsinbounds.org/constants/golomb-ruler-30/ lists 631 through 680.
We certify the upper endpoint and exhibit the closed Presburger sentence
whose truth would establish optimality. The marks are positions starting at
zero. Distances are positive and no two intervals have the same length.
-/
namespace OMA.S_mse_3867716_c2

open FirstOrder Language

abbrev Mark := Fin 30
abbrev Edge := {p : Mark × Mark // p.1 < p.2}

def Ruler (x : Mark → ℕ) : Prop :=
  x 0 = 0 ∧ StrictMono x ∧ Function.Injective
    (fun e : Edge => x e.val.2 - x e.val.1)

def Fits (b : ℕ) : Prop := ∃ x, Ruler x ∧ x 29 ≤ b

def Optimal680 : Prop := Fits 680 ∧ ∀ b, Fits b → 680 ≤ b

abbrev Vars := (Empty ⊕ Mark) ⊕ Option Edge

def pos (i : Mark) : presburger.Term Vars := .var (.inl (.inr i))
def aux (e : Option Edge) : presburger.Term Vars := .var (.inr e)

/-- Each interval has a variable for its length minus one.
The extra variable at none is the unused space at the right. -/
noncomputable def feasible (b : ℕ) : presburger.Sentence :=
  let lengths := Formula.iInf fun e : Edge =>
    (pos e.val.2).equal (pos e.val.1 + aux (some e) + 1)
  let different := Formula.iInf fun e : Edge => Formula.iInf fun f : Edge =>
    if e = f then (⊤ : presburger.Formula Vars)
    else ((aux (some e)).equal (aux (some f))).not
  ((((pos 0).equal 0 ⊓ (pos 29 + aux none).equal (b : presburger.Term Vars) ⊓
    lengths ⊓ different).iExs (Option Edge)).iExs Mark)

theorem main :
    (∀ b, (ℕ ⊨ feasible b) ↔ Fits b) ∧
    (∀ x, Ruler x → 612 ≤ x 29) ∧
    (∃ x, Ruler x ∧ x 29 = 680) ∧
    ((ℕ ⊨ (feasible 679).not) ↔ Optimal680) := by sorry

end OMA.S_mse_3867716_c2
