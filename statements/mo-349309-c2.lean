-- corrects: mo-349309
import Mathlib

/-!
MathOverflow 349309. We ask for expressive completeness on the standard
computational basis of qubit registers. Even restricting Stoch to these
objects and allowing nonstochastic intermediate diagrams, can every channel
be denoted? The Z special commutative dagger Frobenius algebra has copying
comultiplication and deleting counit, with their daggers as multiplication
and unit. We allow all unit phases and even arbitrary global scalars.
-/
namespace OMA.S_mo_349309_c2

inductive Reg
  | empty
  | bit
  | tensor (A B : Reg)

def Basis : Reg → Type
  | .empty => Unit
  | .bit => Bool
  | .tensor A B => Basis A × Basis B

def finiteBasis : (A : Reg) → Fintype (Basis A)
  | .empty => inferInstanceAs (Fintype Unit)
  | .bit => inferInstanceAs (Fintype Bool)
  | .tensor A B => @instFintypeProd _ _ (finiteBasis A) (finiteBasis B)

instance (A : Reg) : Fintype (Basis A) := finiteBasis A

abbrev MapZ (A B : Reg) := Matrix (Basis B) (Basis A) ℂ

def copyZ : MapZ .bit (.tensor .bit .bit) :=
  fun (y : Bool × Bool) (x : Bool) => if y = (x,x) then 1 else 0

def deleteZ : MapZ .bit .empty := fun _ _ => 1

def phaseZ (z : ℂ) : MapZ .bit .bit :=
  fun (y x : Bool) => if y = x then (if x then z else 1) else 0

noncomputable def wire {A B : Reg} (f : Basis A → Basis B) : MapZ A B := by
  classical
  exact fun y x => if y = f x then 1 else 0

def par {A B C D : Reg} (M : MapZ A B) (N : MapZ C D) :
    MapZ (.tensor A C) (.tensor B D) :=
  fun (y : Basis B × Basis D) (x : Basis A × Basis C) => M y.1 x.1 * N y.2 x.2

inductive Generated : {A B : Reg} → MapZ A B → Prop
  | copy : Generated copyZ
  | delete : Generated deleteZ
  | phase (z : ℂ) (hz : z * star z = 1) : Generated (phaseZ z)
  | ident (A : Reg) : Generated (wire (A := A) (B := A) id)
  | swap (A B : Reg) : Generated (wire (A := .tensor A B) (B := .tensor B A) Prod.swap)
  | assoc (A B C : Reg) : Generated (wire (A := .tensor (.tensor A B) C)
      (B := .tensor A (.tensor B C)) (fun ((a,b),c) => (a,b,c)))
  | unitL (A : Reg) : Generated (wire (A := .tensor .empty A) (B := A) Prod.snd)
  | dagger {A B} {M : MapZ A B} : Generated M → Generated M.conjTranspose
  | scale {A B} (c : ℂ) {M : MapZ A B} : Generated M → Generated (c • M)
  | comp {A B C} {M : MapZ B C} {N : MapZ A B} :
      Generated M → Generated N → Generated (M * N)
  | tensor {A B C D} {M : MapZ A B} {N : MapZ C D} :
      Generated M → Generated N → Generated (par M N)

theorem main : ∀ (A B : Reg) (P : Matrix (Basis B) (Basis A) ℝ),
    (∀ y x, 0 ≤ P y x) → (∀ x, ∑ y, P y x = 1) →
    Generated (A := A) (B := B) (P.map Complex.ofReal) := by sorry

end OMA.S_mo_349309_c2
