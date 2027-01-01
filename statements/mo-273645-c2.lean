-- corrects: mo-273645
import Mathlib
namespace OMA.S_mo_273645_c2
abbrev N (p : ℕ) := Fin p × Fin p
abbrev I (p : ℕ) := N p × N p
abbrev M (p : ℕ) (F : Type) := Matrix (N p) (N p) F
def addIdx {p : ℕ} [NeZero p] (s t : I p) : I p := s + t
def coeff {F : Type} [Field F] {p : ℕ} (z a b c d : F) (s t : I p) : F :=
  z ^ (s.1.2.val * t.1.1.val + s.2.2.val * t.2.1.val) *
  a ^ ((s.1.1.val + t.1.1.val) / p) * b ^ ((s.1.2.val + t.1.2.val) / p) *
  c ^ ((s.2.1.val + t.2.1.val) / p) * d ^ ((s.2.2.val + t.2.2.val) / p)

/-! Following the Severi-Brauer suggestion of Victor Petrov at
https://mathoverflow.net/questions/273645, use a frame of a left ideal.
The ordered basis is x^i y^j u^k v^l with yx = zxy and vu = zuv.
Left multiplication by basis monomial s is the weighted shift below.
The first equations express stability of the columns V. The last equation
expresses ∑ Vᵢ Wᵢ = 1, so the columns generate the unit as a right ideal.
All equations are over F, indexed by finite sets, of degree at most two.
The proof recovers the required dimension of the left ideal from fullness. -/
noncomputable def shift {F : Type} [Field F] {p : ℕ} [NeZero p]
    (z a b c d : F) (s : I p) (v : I p → F) : I p → F :=
  ∑ t, (v t * coeff z a b c d s t) • Pi.single (addIdx s t) (1 : F)

theorem main : ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [NeZero p]
    (z : F) (_ : IsPrimitiveRoot z p) (a b c d : Fˣ)
    (A : Type) [Ring A] [Algebra F A] (e : Module.Basis (I p) F A),
    (∀ s t, e s * e t = coeff z a b c d s t • e (addIdx s t)) →
    (Nonempty (A ≃ₐ[F] M p F) ↔
      ∃ (V W : N p → I p → F) (C : I p → N p → N p → F),
        (∀ s i, shift z a b c d s (V i) = ∑ j, C s j i • V j) ∧
        (∑ i, ∑ s, V i s • shift z a b c d s (W i)) = Pi.single 0 1) := by sorry
end OMA.S_mo_273645_c2
