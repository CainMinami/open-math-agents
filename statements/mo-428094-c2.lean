-- corrects: mo-428094
import Mathlib
namespace OMA.S_mo_428094_c2
variable (k : Type) [Field k] (q : k)
abbrev F := FreeAlgebra k Bool
def gen (b : Bool) : F k := FreeAlgebra.ι k b
def rel (a b : F k) : Prop :=
  a = gen k true * gen k false ∧ b = q • (gen k false * gen k true)
abbrev Plane := RingQuot (rel k q)
def x : Plane k q := RingQuot.mkAlgHom k _ (gen k false)
def y : Plane k q := RingQuot.mkAlgHom k _ (gen k true)

/-!
MathOverflow 428094, yhay81. The two quotients have different meanings.
We use k-subspaces closed under right multiplication, imposing left closure
as well for the central-character ideal. Equivariance is stated on
representatives. The proposed isomorphism in Question 2 is false as written.
-/
variable {k} {q} {n : ℕ} [NeZero n]
abbrev V (k : Type) (n : ℕ) := ZMod n → k
abbrev Rep (k : Type) [Field k] (q : k) (n : ℕ) :=
  Plane k q →ₐ[k] (Module.End k (V k n))ᵐᵒᵖ

def e (k : Type) [Field k] (n : ℕ) [NeZero n] : V k n := Pi.single 0 1

def acts (ρ : Rep k q n) (ζ ξ : k) : Prop :=
  (∀ v i, (ρ (x k q)).unop v i = ζ * q ^ i.val * v i) ∧
  (∀ v i, (ρ (y k q)).unop v i = ξ * v (i - 1))

def right (S : Submodule k (Plane k q)) : Prop :=
  ∀ a ∈ S, ∀ b, a * b ∈ S

def generated (two : Bool) (a b : Plane k q) : Submodule k (Plane k q) :=
  sInf {S | right S ∧ (two = true → ∀ r, ∀ s ∈ S, r * s ∈ S) ∧ a ∈ S ∧ b ∈ S}

def central (k : Type) [Field k] (q ζ ξ : k) (n : ℕ) :=
  generated true (x k q ^ n - ζ ^ n • (1 : Plane k q))
    (y k q ^ n - ξ ^ n • (1 : Plane k q))

def cyclic (k : Type) [Field k] (q ζ ξ : k) (n : ℕ) :=
  generated false (x k q ^ n - ζ ^ n • (1 : Plane k q))
    (ξ • x k q - ζ • y k q)

def intertwines (ρ : Rep k q n) (S : Submodule k (Plane k q))
    (f : (Plane k q ⧸ S) →ₗ[k] V k n) : Prop :=
  ∀ a b, f (S.mkQ (a * b)) = (ρ b).unop (f (S.mkQ a))

def proposed (ρ : Rep k q n) (ζ ξ : k) : Prop :=
  ∃ f : (Plane k q ⧸ cyclic k q ζ ξ n) ≃ₗ[k] V k n,
    intertwines ρ (cyclic k q ζ ξ n) f.toLinearMap

theorem main :
    (∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) [NeZero n] (q ζ ξ : k),
      IsPrimitiveRoot q n → ζ ≠ 0 → ξ ≠ 0 →
      ∃ ρ : Rep k q n, acts ρ ζ ξ ∧
        (let I := central k q ζ ξ n
         ∃ f : (Plane k q ⧸ I) →ₗ[k] V k n,
           intertwines ρ I f ∧ Function.Surjective f ∧
           (∀ a, f (I.mkQ a) = (ρ a).unop (e k n)) ∧
           (1 < n →
             let d := x k q - ζ • (1 : Plane k q)
             I.mkQ d ≠ 0 ∧ f (I.mkQ d) = 0 ∧ f (I.mkQ (y k q * d)) ≠ 0 ∧
             IsEmpty ((Plane k q ⧸ I) ≃ₗ[k] V k n) ∧
             ∃ J : Submodule k (Plane k q), right J ∧ I < J ∧ J < ⊤)) ∧
        (proposed ρ ζ ξ → ∃ w : V k n, w ≠ 0 ∧
          ∀ i, q ^ i.val * w i = w (i - 1))) ∧
    (IsPrimitiveRoot (-1 : ℂ) 2 ∧
      ∀ ρ : Rep ℂ (-1) 2, acts ρ 1 1 → ¬ proposed ρ 1 1) := by sorry

end OMA.S_mo_428094_c2
