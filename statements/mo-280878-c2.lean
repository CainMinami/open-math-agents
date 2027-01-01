-- corrects: mo-280878
import Mathlib

/-!
MathOverflow 280878, questions 1–2.1.
For the trivial action of C₂ (Bool with xor), nonabelian H¹ is the set
of normalized cocycles modulo simultaneous conjugation. We specify the
classification before quotienting and the exact equivalence relation
afterwards. The cyclic torsor need not be canonical.
For fusion rings we use based automorphisms as in the post, and also
give the variant requiring compatibility with the chosen duality.
-/

namespace OMA.S_mo_280878_c2

abbrev Involutions (A : Type) [Group A] := {a : A // a * a = 1}

abbrev Cocycle (A : Type) [Group A] :=
  {z : Bool → A // z false = 1 ∧ ∀ s t, z (xor s t) = z s * z t}

def Classified (A : Type) [Group A] : Prop :=
  (∃ e : Involutions A ≃ Cocycle A, (∀ a, (e a).val true = a.val) ∧
    ∀ a b, IsConj a.val b.val ↔
      ∃ u : A, ∀ t, (e b).val t = u * (e a).val t * u⁻¹) ∧
  (∃ n : ℕ, 0 < n ∧ ∃ act : ZMod n → Involutions A → Involutions A,
    (∀ x, act 0 x = x) ∧ (∀ i j x, act (i + j) x = act i (act j x)) ∧
    ∀ x y, ∃! i, act i x = y)

structure Fusion (R : Type) [Ring R] (ι : Type) where
  basis : Module.Basis ι ℤ R
  unit : ι
  one : basis unit = 1
  positive : ∀ i j k, 0 ≤ basis.repr (basis i * basis j) k
  dual : Equiv.Perm ι
  invol : Function.Involutive dual
  star : R ≃+* Rᵐᵒᵖ
  onBasis : ∀ i, star (basis i) = MulOpposite.op (basis (dual i))
  mult : ∀ i, basis.repr (basis i * basis (dual i)) unit = 1

def aut {R ι : Type} [Ring R] (F : Fusion R ι) (strict : Bool) :
    Subgroup (R ≃+* R) where
  carrier := {f | ∃ p : Equiv.Perm ι, (∀ i, f (F.basis i) = F.basis (p i)) ∧
    (strict = true → ∀ i, p (F.dual i) = F.dual (p i))}
  one_mem' := ⟨1, fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨p,hp,dp⟩ ⟨q,hq,dq⟩
    exact ⟨p*q, fun i => (congrArg f (hq i)).trans (hp _),
      fun h i => (congrArg p (dq h i)).trans (dp h _)⟩
  inv_mem' := by
    rintro f ⟨p,hp,dp⟩
    refine ⟨p.symm, fun i => f.injective ?_, fun h i => p.injective ?_⟩
    · change f (f.symm _) = _
      rw [f.apply_symm_apply, hp, p.apply_symm_apply]
    · rw [p.apply_symm_apply, dp h, p.apply_symm_apply]

theorem main :
    (∀ (G : Type) [Group G] [Finite G], Classified (MulAut G)) ∧
    (∀ (R ι : Type) [Ring R] [Finite ι] (F : Fusion R ι) (strict : Bool),
      Classified (aut F strict)) := by sorry

end OMA.S_mo_280878_c2
