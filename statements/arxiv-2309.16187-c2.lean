-- corrects: arxiv-2309.16187
import Mathlib

/-!
Norm one tori and PSL₂(F_{2^d}), https://arxiv.org/abs/2309.16187 (A. Hoshi, A. Yamasaki), Conjecture 1.11.
For G = PSL₂(F_{2^d}) and H between the Sylow 2-subgroup (C₂)^d and its normaliser, the norm one torus with
character lattice J_{G/H} = ℤ[G/H]/ℤ should have flabby class 0 (be stably rational), with explicit isomorphisms
of G-lattices. For d = 1 and H = C₂ the isomorphism is ℤ[S₃/C₂] ⊕ ℤ[S₃/C₃] ≃ ℤ ⊕ F with [F] = [J_{G/H}]^{fl}.

Background, not new: a proof of this d = 1, H = C₂ case, for all dihedral groups D_n of order 2n with n odd
(S₃ = D₃). `main` gives an exact sequence of D_n-lattices 0 → J_{D_n/C₂} → ℤ[D_n] → F → 0 and a decomposition
ℤ[D_n/C₂] ⊕ ℤ[D_n/C_n] = F ⊕ ℤ with rank F = n + 1 (rank 4 for n = 3, as in the paper). So F is stably
permutation, hence flabby, and [J_{D_n/C₂}]^{fl} = [F] = 0; this last sentence is the usual dictionary and is
not formalised. The result is classical (Colliot-Thélène and Sansuc 1977 for S₃, Endo for D_n); the paper checks
its cases d ≤ 3 by computer. For general d the normaliser of a non-split torus of PSL₂(F_{2^d}) is a dihedral
group D_n, n = 2^d + 1, acting on the n points of the projective line as below; so `main` covers what the
conjecture for H = (C₂)^d ⋊ C_{2^d-1} predicts after restriction to that subgroup (also not formalised).
The conjecture for the full group PSL₂(F_{2^d}), d ≥ 4, and its non-rationality half stay open here.

Modelling: ℤ[X] is the lattice of functions X → ℤ, g acting by f ↦ f ∘ g⁻¹. `onPts` is D_n on ℤ/n, where r^i
is x ↦ x + i and s is x ↦ -x; `onEnds` is D_n on two points, swapped by the reflections. The first two claims of
`main` say that these are D_n/C₂ and D_n/C_n. In `main`, F is the range of p, j has kernel the constants (so it
embeds J), and z spans the trivial summand ℤ. The parent statement was only the rank n - 1 of the dual of the
augmentation kernel, with no group action. Credit: @pankajarm
-/

namespace OMA.S_arxiv_2309_16187_c2

open DihedralGroup

/-- `D_n` acting on `ℤ/n`. -/
def onPts {n : ℕ} : DihedralGroup n → ZMod n → ZMod n
  | r i, x => x + i
  | sr i, x => -(x + i)

/-- `D_n` acting on two points. -/
def onEnds {n : ℕ} : DihedralGroup n → ZMod 2 → ZMod 2
  | r _, e => e
  | sr _, e => e + 1

/-- The action on `ℤ[D_n/C₂]`. -/
def actPts {n : ℕ} (g : DihedralGroup n) (u : ZMod n → ℤ) : ZMod n → ℤ := fun x => u (onPts g⁻¹ x)

/-- The action on `ℤ[D_n/C_n]`. -/
def actEnds {n : ℕ} (g : DihedralGroup n) (w : ZMod 2 → ℤ) : ZMod 2 → ℤ := fun e => w (onEnds g⁻¹ e)

/-- The action on `ℤ[D_n]`. -/
def actReg {n : ℕ} (g : DihedralGroup n) (f : DihedralGroup n → ℤ) : DihedralGroup n → ℤ :=
  fun x => f (g⁻¹ * x)

theorem main : ∀ (n : ℕ) [NeZero n], Odd n →
    ((∀ g h : DihedralGroup n, ∀ x, onPts (g * h) x = onPts g (onPts h x)) ∧
      (∀ x : ZMod n, ∃ g : DihedralGroup n, onPts g 0 = x) ∧
      (∀ g : DihedralGroup n, onPts g 0 = 0 ↔ g = 1 ∨ g = sr 0)) ∧
    ((∀ g h : DihedralGroup n, ∀ e, onEnds (g * h) e = onEnds g (onEnds h e)) ∧
      (∀ e : ZMod 2, ∃ g : DihedralGroup n, onEnds g 0 = e) ∧
      (∀ g : DihedralGroup n, onEnds g 0 = 0 ↔ ∃ i, g = r i)) ∧
    ∃ (j : (ZMod n → ℤ) →ₗ[ℤ] (DihedralGroup n → ℤ))
      (p : (DihedralGroup n → ℤ) →ₗ[ℤ] (ZMod n → ℤ) × (ZMod 2 → ℤ))
      (z : (ZMod n → ℤ) × (ZMod 2 → ℤ)),
      (∀ g u, j (actPts g u) = actReg g (j u)) ∧
      (∀ g f, p (actReg g f) = (actPts g (p f).1, actEnds g (p f).2)) ∧
      LinearMap.ker j = Submodule.span ℤ {fun _ => 1} ∧
      LinearMap.range j = LinearMap.ker p ∧
      z ≠ 0 ∧ (∀ g, (actPts g z.1, actEnds g z.2) = z) ∧
      IsCompl (LinearMap.range p) (Submodule.span ℤ {z}) ∧
      Module.finrank ℤ (LinearMap.range p) = n + 1 := by
  sorry

end OMA.S_arxiv_2309_16187_c2
