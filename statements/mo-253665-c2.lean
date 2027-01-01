-- corrects: mo-253665
import Mathlib

/-!
# Property of Lie Algebroid Morphism?
https://mathoverflow.net/questions/253665

The first conjunct proves the global assertion (1) in greater generality, by
isolating the degree zero and degree one identities d Φ* = Φ* d. Take M,N
to be the bases, A,B the fibers, SA,SB the types of smooth sections, evA,evB
their evaluations, brA,brB their Lie brackets and DA,DB differentiation by
the anchored section. Forms are smooth dual sections represented by their
fiberwise pairings. They separate fiber elements (use a local dual frame
and a bump function). Functions in F are smooth scalar functions on N.
Only membership of the pairings in F is used. Operators on functions may
be totalized arbitrarily outside the smooth functions.

This argument works for every Lie algebroid morphism without using Jacobi,
linearity or smoothness separately, so the first conjunct quantifies over
all data satisfying just these differential identities and separation.
The second conjunct answers (2)–(3) negatively by exhibiting smooth sections
for the identity morphism of Tℝ over the identity of ℝ, in its standard frame.
-/

namespace OMA.S_mo_253665_c2

def differential {M : Type} {A : M → Type} {S : Type}
    (ev : S → (x : M) → A x) (br : S → S → S)
    (D : S → (M → ℝ) → M → ℝ) (ω : (x : M) → A x → ℝ)
    (a b : S) (x : M) : ℝ :=
  D a (fun y => ω y (ev b y)) x - D b (fun y => ω y (ev a y)) x -
    ω x (ev (br a b) x)

noncomputable def tangentBracket (a b : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x * deriv b x - b x * deriv a x

theorem main :
    (∀ (M N : Type) (A : M → Type) (B : N → Type) (SA SB : Type)
      (evA : SA → (x : M) → A x) (evB : SB → (y : N) → B y)
      (brA : SA → SA → SA) (brB : SB → SB → SB)
      (DA : SA → (M → ℝ) → M → ℝ) (DB : SB → (N → ℝ) → N → ℝ)
      (φ : M → N) (Φ : (x : M) → A x → B (φ x))
      (F : Set (N → ℝ)) (forms : Set ((y : N) → B y → ℝ)),
      (∀ ω ∈ forms, ∀ s : SB, (fun y => ω y (evB s y)) ∈ F) →
      (∀ y (u v : B y), (∀ ω ∈ forms, ω y u = ω y v) → u = v) →
      (∀ (a : SA) (s : SB) x, Φ x (evA a x) = evB s (φ x) →
        ∀ f ∈ F, DA a (f ∘ φ) x = DB s f (φ x)) →
      (∀ (a b : SA) (s t : SB) x, Φ x (evA a x) = evB s (φ x) →
        Φ x (evA b x) = evB t (φ x) → ∀ ω ∈ forms,
        differential evA brA DA (fun z v => ω (φ z) (Φ z v)) a b x =
          differential evB brB DB ω s t (φ x)) →
      ∀ (α β : SA) (α' β' : SB),
        (∀ x, Φ x (evA α x) = evB α' (φ x)) →
        (∀ x, Φ x (evA β x) = evB β' (φ x)) →
        ∀ x, Φ x (evA (brA α β) x) = evB (brB α' β') (φ x)) ∧
    (∃ (α β α' β' : ℝ → ℝ) (x : ℝ),
      ContDiff ℝ ⊤ α ∧ ContDiff ℝ ⊤ β ∧ ContDiff ℝ ⊤ α' ∧ ContDiff ℝ ⊤ β' ∧
      α x = α' x ∧ β x = β' x ∧ tangentBracket α β x ≠ tangentBracket α' β' x) := by
  sorry

end OMA.S_mo_253665_c2
