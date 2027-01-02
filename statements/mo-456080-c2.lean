-- corrects: mo-456080
import Mathlib

/-!
An E_∞-algebra is a C_∞-algebra?, https://mathoverflow.net/questions/456080
Credit: @pankajarm

Background result: the representation theory behind the comments of Fernando Muro and Bertram Arnold, that the two
notions coincide in characteristic zero and differ otherwise. An E_∞-operad has in arity n a complex of
representations of the symmetric group S_n over the field k resolving the trivial one, which is Com(n); comparing it with
Com or C_∞ needs invariant elements to be lifted through equivariant maps. Proved: for a field k, all such lifts exist
for all S_n (an invariant element in the image of an equivariant linear map has an invariant preimage) if and only if k
has characteristic zero. In positive characteristic p the lift already fails for S_p and a map onto the trivial
representation k.
Operads, and the equivalence of E_∞- and C_∞-algebras itself, are not formalized here.
-/

namespace OMA.S_mo_456080_c2

/-- Invariant elements lift to invariant elements through all equivariant maps of `G`-representations over `k`. -/
def InvariantsLift (k G : Type) [Field k] [Group G] : Prop :=
  ∀ (V W : Type) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) (f : V →ₗ[k] W),
    (∀ g v, f (ρ g v) = σ g (f v)) → ∀ w ∈ LinearMap.range f, (∀ g, σ g w = w) →
      ∃ v, (∀ g, ρ g v = v) ∧ f v = w

theorem main : ∀ (k : Type) [Field k],
    ((∀ n : ℕ, InvariantsLift k (Equiv.Perm (Fin n))) ↔ CharZero k) ∧
    (∀ p : ℕ, p.Prime → CharP k p →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (ρ : Representation k (Equiv.Perm (Fin p)) V)
        (f : V →ₗ[k] k), Function.Surjective f ∧ (∀ g v, f (ρ g v) = f v) ∧
        ∀ v, (∀ g, ρ g v = v) → f v = 0) := by sorry

end OMA.S_mo_456080_c2
