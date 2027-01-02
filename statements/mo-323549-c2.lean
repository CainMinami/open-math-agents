-- corrects: mo-323549
import Mathlib

/-!
Associated bundle construction and classifying space, https://mathoverflow.net/questions/323549
Credit: @pankajarm
Background result, at the level of sets: the asker's claim that `(P × H)/G` is isomorphic, as a principal `H`-bundle, to
the pullback of `EH → BH` along `Bθ ∘ f`, where `P` is the pullback of `EG → BG` along `f`. Proved: `h' • [p, h] = [p, h' h]`
is a well-defined free `H`-action on `(P × H)/G`, its orbits are exactly the fibres of the (onto) projection to `X`, and
there is exactly one `H`-equivariant map over `X` to the pullback that sends `[(x, e), 1]` to `(x, F e)`; it is a bijection.
Actions are left actions. Topology, local triviality and the historical question are not covered.
-/

namespace OMA.S_mo_323549_c2

/-- The pullback `{(x, e) | f x = π e}`. -/
abbrev PB {X B E : Type} (f : X → B) (π : E → B) := {p : X × E // f p.1 = π p.2}

/-- `a ~ b` when `b = (x, g • e, h')` with `h' * θ g = h`, for `a = (x, e, h)`. -/
def rel {X B E G H : Type} [Group G] [Group H] [MulAction G E] (θ : G →* H) (f : X → B) (π : E → B)
    (a b : PB f π × H) : Prop :=
  ∃ g : G, b.1.val.1 = a.1.val.1 ∧ b.1.val.2 = g • a.1.val.2 ∧ b.2 * θ g = a.2

theorem main :
    ∀ (X BG BH EG EH G H : Type) [Group G] [Group H] [MulAction G EG] [MulAction H EH]
      (θ : G →* H) (π : EG → BG) (ρ : EH → BH) (Bθ : BG → BH) (F : EG → EH) (f : X → BG),
      Function.Surjective π →
      (∀ e e', π e = π e' → ∃ g : G, e' = g • e) →
      (∀ (h : H) (e : EH), ρ (h • e) = ρ e) →
      (∀ e e', ρ e = ρ e' → ∃ h : H, e' = h • e) →
      (∀ (a b : H) (e : EH), a • e = b • e → a = b) →
      (∀ e, ρ (F e) = Bθ (π e)) →
      (∀ (g : G) (e : EG), F (g • e) = θ g • F e) →
      ∃ (_ : MulAction H (Quot (rel θ f π))) (q : Quot (rel θ f π) → X),
        (∀ (h' : H) p h, h' • Quot.mk (rel θ f π) (p, h) = Quot.mk _ (p, h' * h)) ∧
        (∀ p h, q (Quot.mk _ (p, h)) = p.val.1) ∧
        Function.Surjective q ∧
        (∀ (h : H) (z : Quot (rel θ f π)), h • z = z → h = 1) ∧
        (∀ z w, q z = q w ↔ ∃ h : H, w = h • z) ∧
        ∃ A : Quot (rel θ f π) → PB (fun x => Bθ (f x)) ρ,
          Function.Bijective A ∧
          ∀ A' : Quot (rel θ f π) → PB (fun x => Bθ (f x)) ρ,
            ((∀ z, (A' z).val.1 = q z) ∧ (∀ (h : H) z, (A' (h • z)).val.2 = h • (A' z).val.2) ∧
              (∀ p, (A' (Quot.mk _ (p, 1))).val.2 = F p.val.2)) ↔ A' = A := by
  sorry

end OMA.S_mo_323549_c2
