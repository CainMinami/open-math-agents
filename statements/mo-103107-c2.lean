-- corrects: mo-103107
import Mathlib

/-!
integral versus adjoint action on Hopf algebra, https://mathoverflow.net/questions/103107
Credit: @pankajarm
This is a partial answer: it shows the identity T ∘ ad_h = ε(h) T is not automatic. For Sweedler's
4-dimensional Hopf algebra H₄ (not cosemisimple) over any field k with 2 ≠ 0 it fails for every
nonzero right integral T of H₄* (with h = g). H₄ has basis 1, g, x, gx (indices 0..3), g² = 1,
x² = 0, xg = -gx, Δg = g⊗g, Δx = x⊗1 + g⊗x, ε(g) = 1, ε(x) = 0, S(g) = g, S(x) = -gx; it is given
by integer structure constants, and main also checks the Hopf algebra axioms for them.
T is right integral when T(h₁) h₂ = T(h) 1. The cosemisimple case is not covered.
-/

namespace OMA.S_mo_103107_c2

/-- Sum over the four basis indices. -/
def s4 {R : Type} [AddCommMonoid R] (f : Fin 4 → R) : R := f 0 + f 1 + f 2 + f 3

/-- `e_i e_j = mulSgn i j • e_(mulIdx i j)`. -/
def mulIdx : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 0], ![3, 2, 0, 0]]
def mulSgn : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 1], ![1, 1, 1, 1], ![1, -1, 0, 0], ![1, -1, 0, 0]]
/-- Coefficient of `e_l` in `e_i e_j`. -/
def mulT (i j l : Fin 4) : ℤ := if mulIdx i j = l then mulSgn i j else 0

/-- Coefficient of `e_j ⊗ e_l` in `Δ e_i`. -/
def coT (i j l : Fin 4) : ℤ :=
  if (i = 0 ∧ j = 0 ∧ l = 0) ∨ (i = 1 ∧ j = 1 ∧ l = 1) ∨
      (i = 2 ∧ ((j = 2 ∧ l = 0) ∨ (j = 1 ∧ l = 2))) ∨
      (i = 3 ∧ ((j = 3 ∧ l = 1) ∨ (j = 0 ∧ l = 3))) then 1 else 0

/-- Counit on the basis. -/
def epsT : Fin 4 → ℤ := ![1, 1, 0, 0]

/-- Coefficient of `e_l` in `S e_i`. -/
def antT (i l : Fin 4) : ℤ := if ![0, 1, 3, 2] i = l then ![1, 1, -1, 1] i else 0

def δ (i j : Fin 4) : ℤ := if i = j then 1 else 0

/-- The structure constants satisfy the Hopf algebra axioms. -/
def HopfAxioms : Prop :=
  (∀ i j k l, s4 (fun a => mulT i j a * mulT a k l) = s4 (fun a => mulT j k a * mulT i a l)) ∧
  (∀ i l, mulT 0 i l = δ i l ∧ mulT i 0 l = δ i l) ∧
  (∀ i a b c, s4 (fun j => coT i j c * coT j a b) = s4 (fun j => coT i a j * coT j b c)) ∧
  (∀ i k, s4 (fun j => epsT j * coT i j k) = δ i k ∧ s4 (fun j => epsT j * coT i k j) = δ i k) ∧
  (∀ i j a b, s4 (fun l => mulT i j l * coT l a b) =
    s4 fun p => s4 fun q => s4 fun r => s4 fun s =>
      coT i p q * coT j r s * mulT p r a * mulT q s b) ∧
  (∀ i j, s4 (fun l => mulT i j l * epsT l) = epsT i * epsT j) ∧
  (∀ a b, coT 0 a b = δ 0 a * δ 0 b) ∧ epsT 0 = 1 ∧
  (∀ i l, s4 (fun j => s4 fun p => s4 fun q => coT i j p * antT j q * mulT q p l) =
      epsT i * δ 0 l ∧
    s4 (fun j => s4 fun p => s4 fun q => coT i j p * antT p q * mulT j q l) = epsT i * δ 0 l)

variable {k : Type} [Field k]

/-- Basis vector `e_i` of `H₄ = k⁴`. -/
def e (i : Fin 4) : Fin 4 → k := fun j => if i = j then 1 else 0

def mul (u v : Fin 4 → k) : Fin 4 → k := fun l => s4 fun i => s4 fun j => u i * v j * mulT i j l

def antipode (u : Fin 4 → k) : Fin 4 → k := fun l => s4 fun i => u i * antT i l

/-- `ad_h(y) = h₁ y S(h₂)`. -/
def ad (h y : Fin 4 → k) : Fin 4 → k :=
  s4 fun i => h i • s4 fun j => s4 fun p => (coT i j p : k) • mul (mul (e j) y) (antipode (e p))

def eps (h : Fin 4 → k) : k := s4 fun i => h i * epsT i

/-- The functional with values `T i` on the basis. -/
def Tlin (T : Fin 4 → k) (y : Fin 4 → k) : k := s4 fun i => y i * T i

/-- `T(h₁) h₂ = T(h) 1` for all basis vectors `h`. -/
def IsRightIntegral (T : Fin 4 → k) : Prop :=
  ∀ i l, s4 (fun j => (coT i j l : k) * T j) = T i * (if l = 0 then 1 else 0)

theorem main : HopfAxioms ∧ ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
    (∃ T : Fin 4 → k, T ≠ 0 ∧ IsRightIntegral T) ∧
    ∀ T : Fin 4 → k, T ≠ 0 → IsRightIntegral T →
      Tlin T (ad (e 1) (e 2)) ≠ eps (e 1) * Tlin T (e 2) := by sorry

end OMA.S_mo_103107_c2
