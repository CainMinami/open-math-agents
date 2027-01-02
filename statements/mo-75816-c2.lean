-- corrects: mo-75816
import Mathlib

/-! MathOverflow 75816. For a left action the relation is b a b⁻¹ = φ(b)(a).
We use the iterated amalgam suggested by seldom seen in the original discussion.
Each normal word consists of a base element and alternating nonidentity
transversal representatives. The first amalgam supplies normal forms for
the left letters of the second. Conjugacy is expressed as reachability by
single-factor cyclic moves on normal forms, without decidability assumptions. -/

namespace OMA.S_mo_75816_c2
open Monoid PushoutI

def side (X Y : Type) : Bool → Type
  | false => X
  | true => Y

instance sideGroup (X Y : Type) [Group X] [Group Y] : ∀ i, Group (side X Y i)
  | false => ‹Group X›
  | true => ‹Group Y›

variable {X Y C : Type} [Group X] [Group Y] [Group C]

def legs (u : C →* X) (v : C →* Y) : ∀ i, C →* side X Y i
  | false => u
  | true => v

abbrev Am (u : C →* X) (v : C →* Y) := PushoutI (legs u v)
abbrev L (u : C →* X) (v : C →* Y) : X →* Am u v := of (φ := legs u v) false
abbrev R (u : C →* X) (v : C →* Y) : Y →* Am u v := of (φ := legs u v) true

def HasTorsion (X : Type) [Group X] : Prop :=
  ∃ x : X, x ≠ 1 ∧ ∃ n : ℕ, n ≠ 0 ∧ x ^ n = 1

variable {G H : Type} [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)
  (φ : B →* MulAut A)

def relators : Set (Coprod G H) :=
  {r | ∃ (a : A) (b : B), r = Coprod.inr (b : H) * Coprod.inl (a : G) *
    (Coprod.inr (b : H))⁻¹ * (Coprod.inl (φ b a : G))⁻¹}

abbrev K := Coprod G H ⧸ Subgroup.normalClosure (relators A B φ)
abbrev q : Coprod G H →* K A B φ := QuotientGroup.mk' _
abbrev u : A →* A ⋊[φ] B := SemidirectProduct.inl
abbrev v : B →* A ⋊[φ] B := SemidirectProduct.inr
abbrev first := legs A.subtype (u A B φ)
abbrev middle := R A.subtype (u A B φ)
abbrev edge := (middle A B φ).comp (v A B φ)
abbrev second := legs (edge A B φ) B.subtype
abbrev P := PushoutI (second A B φ)
abbrev leftP := L (edge A B φ) B.subtype
abbrev rightP := R (edge A B φ) B.subtype
abbrev fromG := (leftP A B φ).comp (L A.subtype (u A B φ))

/-- A move rotates a single letter past a normal word, normalizing both products. -/
def Move (d : NormalWord.Transversal (first A B φ))
    (e : NormalWord.Transversal (second A B φ)) (s t : NormalWord e) : Prop :=
  ∃ z : P A B φ, ((∃ w : NormalWord d, z = leftP A B φ w.prod) ∨
    (∃ h : H, z = rightP A B φ h)) ∧ ∃ w : NormalWord e,
      s.prod = z * w.prod ∧ t.prod = w.prod * z

/-- Apply the first word to the second using the transversal reduction action. -/
noncomputable def combine (e : NormalWord.Transversal (second A B φ))
    (s t : NormalWord e) : NormalWord e := by
  classical
  exact s.prod • t

theorem main : ∀ (G H : Type) [Group G] [Group H] (A : Subgroup G) (B : Subgroup H)
    (φ : B →* MulAut A),
    (HasTorsion (K A B φ) ↔ HasTorsion G ∨ HasTorsion H) ∧
    ∃ F : K A B φ ≃* P A B φ,
      (∀ g : G, F (q A B φ (Coprod.inl g)) = fromG A B φ g) ∧
      (∀ h : H, F (q A B φ (Coprod.inr h)) = rightP A B φ h) ∧
      ∃ (d : NormalWord.Transversal (first A B φ))
        (e : NormalWord.Transversal (second A B φ)),
        (∀ x : PushoutI (first A B φ), ∃! w : NormalWord d, w.prod = x) ∧
        ∃ nf : K A B φ ≃ NormalWord e, (∀ x, (nf x).prod = F x) ∧
          ∀ x y, (IsConj x y ↔ Relation.ReflTransGen (Move A B φ d e) (nf x) (nf y)) ∧
            (Commute x y ↔ combine A B φ e (nf x) (nf y) =
              combine A B φ e (nf y) (nf x)) := by sorry

end OMA.S_mo_75816_c2
