-- corrects: mo-381363
import Mathlib

/-!
A predicative dependent calculus with semantic contexts and explicit substitutions.
Contexts are small sets, types are small families, and substitutions are maps.
Terms are freely generated syntax over this base. Application at a section is
generic application followed by substitution. The classical constant has no
computation rule. We ask for a sound interpretation by sections respecting
substitution and beta, including a substitution-stable interpretation of EM.

The last test uses the generic proposition. Neither summand has a uniform
proof, although the sum does, even internally under a dependent product.
-/
namespace OMA.S_mo_381363_c2

def Alt {Γ : Type} (A : Γ → Type) (x : Γ) := Sum (A x) (A x → Empty)

def El (p : Prop) := PLift p

inductive Tm : (Γ : Type) → (Γ → Type) → Type 1 where
  | var {Γ : Type} (A : Γ → Type) : Tm (Sigma A) (fun z => A z.1)
  | sub {Γ Δ : Type} {A : Γ → Type} (t : Tm Γ A) (σ : Δ → Γ) :
      Tm Δ (fun x => A (σ x))
  | lam {Γ : Type} {A : Γ → Type} {B : Sigma A → Type} (t : Tm (Sigma A) B) :
      Tm Γ (fun x => (a : A x) → B ⟨x, a⟩)
  | app {Γ : Type} {A : Γ → Type} (B : Sigma A → Type)
      (f : Tm Γ (fun x => (a : A x) → B ⟨x, a⟩)) (a : ∀ x, A x) :
      Tm Γ (fun x => B ⟨x, a x⟩)
  | inl {Γ : Type} {A B : Γ → Type} (t : Tm Γ A) : Tm Γ (fun x => Sum (A x) (B x))
  | inr {Γ : Type} {A B : Γ → Type} (t : Tm Γ B) : Tm Γ (fun x => Sum (A x) (B x))
  | split {Γ : Type} {A B C : Γ → Type} (s : Tm Γ (fun x => Sum (A x) (B x)))
      (l : Tm (Sigma A) (fun z => C z.1)) (r : Tm (Sigma B) (fun z => C z.1)) : Tm Γ C
  | abort {Γ : Type} {A : Γ → Type} (t : Tm Γ (fun _ => Empty)) : Tm Γ A
  | em {Γ : Type} (A : Γ → Type) : Tm Γ (Alt A)

structure Model where
  eval : {Γ : Type} → {A : Γ → Type} → Tm Γ A → ∀ x, A x
  variable_eq : ∀ {Γ : Type} (A : Γ → Type) (z : Sigma A), eval (.var A) z = z.2
  substitution : ∀ {Γ Δ : Type} {A : Γ → Type} (t : Tm Γ A) (σ : Δ → Γ) (x : Δ),
    eval (.sub t σ) x = eval t (σ x)
  abstraction : ∀ {Γ : Type} {A : Γ → Type} {B : Sigma A → Type}
    (t : Tm (Sigma A) B) (x : Γ) (a : A x), eval (.lam t) x a = eval t ⟨x,a⟩
  application : ∀ {Γ : Type} {A : Γ → Type} (B : Sigma A → Type)
    (f : Tm Γ (fun x => (a : A x) → B ⟨x,a⟩)) (a : ∀ x, A x) (x : Γ),
    eval (.app B f a) x = eval f x (a x)
  left : ∀ {Γ : Type} {A B : Γ → Type} (t : Tm Γ A) (x : Γ),
    eval (.inl (B := B) t) x = Sum.inl (eval t x)
  right : ∀ {Γ : Type} {A B : Γ → Type} (t : Tm Γ B) (x : Γ),
    eval (.inr (A := A) t) x = Sum.inr (eval t x)
  cases_eq : ∀ {Γ : Type} {A B C : Γ → Type} (s : Tm Γ (fun x => Sum (A x) (B x)))
    (l : Tm (Sigma A) (fun z => C z.1)) (r : Tm (Sigma B) (fun z => C z.1)) (x : Γ),
    eval (.split (C := C) s l r) x =
      Sum.elim (fun a => eval l ⟨x,a⟩) (fun b => eval r ⟨x,b⟩) (eval s x)
  stable : ∀ {Γ Δ : Type} (A : Γ → Type) (σ : Δ → Γ) (x : Δ),
    eval (.sub (.em A) σ) x = eval (.em (fun y => A (σ y))) x

theorem main :
    (∃ M : Model, ∀ {Γ : Type} {A : Γ → Type} {B : Sigma A → Type}
      (t : Tm (Sigma A) B) (a : ∀ x, A x),
      M.eval (.app B (.lam t) a) = M.eval (.sub t (fun x => ⟨x,a x⟩))) ∧
    IsEmpty (Tm Unit (fun _ => Empty)) ∧
    Nonempty (Tm Unit (fun _ => (p : Prop) → Alt El p)) ∧
    Nonempty (Tm Prop (Alt El)) ∧ IsEmpty (Tm Prop El) ∧
    IsEmpty (Tm Prop (fun p => El p → Empty)) := by sorry

end OMA.S_mo_381363_c2
