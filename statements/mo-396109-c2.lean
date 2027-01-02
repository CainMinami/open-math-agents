-- corrects: mo-396109
import Mathlib.Logic.Basic

/-!
Bimodal determinacy logic, https://mathoverflow.net/questions/396109
Credit: @pankajarm
The earlier statement records modal identities. The question asks for a decision procedure.
We decide validity for arbitrary Boolean combinations and nestings of the joint modality
◇₁◇₂, with both atoms. Quasistrategies specify allowed moves at each history, with a legal
strategy witnessing nonemptiness. Payoffs may range over any class containing the clopen
first-move test, in particular all Borel sets. Separate modalities remain open here.
-/

namespace OMA.S_mo_396109_c2

abbrev Strat := List Nat → Nat
abbrev Pay := (Nat → Nat) → Prop

def hist (s t : Strat) : Nat → List Nat
  | 0 => []
  | n+1 => let h := hist s t n
           h ++ [if n % 2 = 0 then s h else t h]

def run (s t : Strat) (n : Nat) : Nat :=
  if n % 2 = 0 then s (hist s t n) else t (hist s t n)

structure Q where
  allow : List Nat → Nat → Prop
  legal : ∃ s : Strat, ∀ h, allow h (s h)

def Fits (p : Q) (s : Strat) := ∀ h, p.allow h (s h)
def SubQ (p q : Q) := ∀ h n, p.allow h n → q.allow h n
def All (g : Pay) (p q : Q) (b : Prop) :=
  ∀ s t : Strat, Fits p s → Fits q t → (g (run s t) ↔ b)

inductive Form where
  | w | l | neg (a : Form) | and (a b : Form) | joint (a : Form)

def Holds (g : Pay) : Form → Q → Q → Prop
  | .w, p, q => All g p q True
  | .l, p, q => All g p q False
  | .neg a, p, q => ¬ Holds g a p q
  | .and a b, p, q => Holds g a p q ∧ Holds g b p q
  | .joint a, p, q => ∃ r u, SubQ r p ∧ SubQ u q ∧ Holds g a r u

inductive State where
  | win | lose | mixed
  deriving DecidableEq

def test : Form → State → Bool
  | .w, x => x == .win
  | .l, x => x == .lose
  | .neg a, x => !test a x
  | .and a b, x => test a x && test b x
  | .joint a, .mixed => test a .win || test a .lose || test a .mixed
  | .joint a, x => test a x

def valid (a : Form) := test a .win && test a .lose && test a .mixed

theorem main : ∀ (C : Pay → Prop), C (fun x => x 0 = 0) → ∀ a,
    valid a = true ↔ ∀ g, C g → ∀ p q, Holds g a p q := by sorry

end OMA.S_mo_396109_c2
