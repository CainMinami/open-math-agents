-- corrects: mo-426106
import Mathlib

/-!
MathOverflow 426106. A universe-indexed rule schema for the fragment of
HoTT used in the derivation. Ty and Tm are metatheoretic sorts of types
and terms. Lean equality in beta expresses judgmental computation only.
Neither univalence nor resizing is needed. Instantiate k at zero for
base propositions, or leave it arbitrary for the resizing-free scheme.
-/
namespace OMA.S_mo_426106_c2

structure Rules where
  Ty : ℕ → Type 1
  Tm : {i : ℕ} → Ty i → Type
  Id : {i : ℕ} → (A : Ty i) → Tm A → Tm A → Ty i
  PiT : {i j : ℕ} → (A : Ty i) → (Tm A → Ty j) → Ty (max i j)
  lam : {i j : ℕ} → {A : Ty i} → (B : Tm A → Ty j) →
    ((x : Tm A) → Tm (B x)) → Tm (PiT A B)
  app : {i j : ℕ} → {A : Ty i} → {B : Tm A → Ty j} →
    Tm (PiT A B) → (x : Tm A) → Tm (B x)
  beta : ∀ {i j : ℕ} {A : Ty i} (B : Tm A → Ty j)
    (f : (x : Tm A) → Tm (B x)) (x : Tm A), app (lam B f) x = f x
  SumT : {i j : ℕ} → (A : Ty i) → (Tm A → Ty j) → Ty (max i j)
  pair : {i j : ℕ} → {A : Ty i} → (B : Tm A → Ty j) →
    (x : Tm A) → Tm (B x) → Tm (SumT A B)
  fst : {i j : ℕ} → {A : Ty i} → {B : Tm A → Ty j} → Tm (SumT A B) → Tm A
  snd : {i j : ℕ} → {A : Ty i} → {B : Tm A → Ty j} →
    (p : Tm (SumT A B)) → Tm (B (fst p))
  trunc : {i : ℕ} → Ty i → Ty i
  inc : {i : ℕ} → {A : Ty i} → Tm A → Tm (trunc A)
  squash : ∀ {i : ℕ} (A : Ty i), Tm (PiT (trunc A) fun x =>
    PiT (trunc A) fun y => Id (trunc A) x y)
  elim : ∀ {i j : ℕ} {A : Ty i} {P : Ty j},
    Tm (PiT P fun x => PiT P fun y => Id P x y) →
    Tm (PiT A fun _ => P) → Tm (PiT (trunc A) fun _ => P)

variable (D : Rules)

def IsPropT {i} (A : D.Ty i) :=
  D.PiT A fun x => D.PiT A fun y => D.Id A x y

def IsSetT {i} (A : D.Ty i) :=
  D.PiT A fun x => D.PiT A fun y => IsPropT D (D.Id A x y)

def Contr {i} (A : D.Ty i) :=
  D.SumT A fun c => D.PiT A fun x => D.Id A c x

def ChoiceT {i j k} (A : D.Ty i) (B : D.Ty j) (R : D.Tm A → D.Tm B → D.Ty k) :=
  D.PiT (D.PiT A fun x => Contr D (D.SumT B fun y => Contr D (R x y))) fun _ =>
    D.trunc (D.SumT (D.PiT A fun _ => B) fun f =>
      D.PiT A fun x => Contr D (R x (D.app f x)))

theorem main : ∀ (D : Rules) (i j k : ℕ) (A : D.Ty i) (B : D.Ty j)
    (R : D.Tm A → D.Tm B → D.Ty k),
    D.Tm (IsSetT D A) → D.Tm (IsSetT D B) →
    D.Tm (D.PiT A fun x => D.PiT B fun y => IsPropT D (R x y)) →
    Nonempty (D.Tm (ChoiceT D A B R)) := by sorry

end OMA.S_mo_426106_c2
