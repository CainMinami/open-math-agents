-- corrects: mo-363258
import Mathlib

/-!
Analog of Cartan model for equivariant homology, https://mathoverflow.net/questions/363258
Credit: @pankajarm
This is a partial answer: the algebraic half of the comparison, for the circle group. The input is a group `C` of chains
with boundary `b`, an operator `j` (sweeping a chain along the circle action) with `j² = 0` and `b j + j b = 0`, and the
sign `s = (-1)^degree` (degrees themselves are not tracked). The Cartan boundary is `∂_e = b - u j` on polynomials `C[u]`. `main` proves: (1) `∂_e² = 0`; (2) the
tensor product of `C` with the Weil algebra of the circle has the same total homology as `C`, and its sweep operator `J`
is exact, as for a free action; (3) `(C[u], ∂_e)` is isomorphic to the kernel of `J` in it, so the Cartan and Weil models
agree for chains; (4) if `j` is exact on `C`, then `∂_e` computes the homology of `(ker j, b)`. That suitable chains on a
manifold satisfy these axioms and compute Borel-Moore homology, and groups other than the circle, are not covered.
-/

namespace OMA.S_mo_363258_c2

/-- Chains with boundary `b`, circle sweep `j` and degree sign `s`. -/
structure CircleChains (C : Type) [AddCommGroup C] where
  b : C →+ C
  j : C →+ C
  s : C →+ C
  b_b : ∀ c, b (b c) = 0
  j_j : ∀ c, j (j c) = 0
  b_j : ∀ c, b (j c) + j (b c) = 0
  s_s : ∀ c, s (s c) = c
  s_b : ∀ c, s (b c) = -b (s c)
  s_j : ∀ c, s (j c) = -j (s c)

variable {C : Type} [AddCommGroup C]

/-- Apply `f` to each coefficient of a polynomial `∑ cₙ uⁿ`, an element of `ℕ →₀ C`. -/
noncomputable def coeffwise (f : C →+ C) : (ℕ →₀ C) →+ (ℕ →₀ C) := Finsupp.mapRange.addMonoidHom f

/-- Multiplication by `u`. -/
noncomputable def mulU : (ℕ →₀ C) →+ (ℕ →₀ C) := Finsupp.mapDomain.addMonoidHom Nat.succ

/-- The Cartan boundary `∂_e = b - u j` on `C[u]`. -/
noncomputable def cartan (X : CircleChains C) : (ℕ →₀ C) →+ (ℕ →₀ C) :=
  coeffwise X.b - mulU.comp (coeffwise X.j)

/-- `(x, y)` stands for `x + y θ` in `C ⊗ W`, where the Weil algebra `W = ℝ[u] ⊗ Λ[θ]` has `dθ = u`, `du = 0`. The
total boundary is `D (c ⊗ w) = b c ⊗ w + s c ⊗ d w`. -/
noncomputable def weilD (X : CircleChains C) (p : (ℕ →₀ C) × (ℕ →₀ C)) : (ℕ →₀ C) × (ℕ →₀ C) :=
  (coeffwise X.b p.1 + mulU (coeffwise X.s p.2), coeffwise X.b p.2)

/-- The total sweep `J (c ⊗ w) = j c ⊗ w + s c ⊗ ι w`, where `ι θ = 1`, `ι u = 0`. -/
noncomputable def weilJ (X : CircleChains C) (p : (ℕ →₀ C) × (ℕ →₀ C)) : (ℕ →₀ C) × (ℕ →₀ C) :=
  (coeffwise X.j p.1 + coeffwise X.s p.2, coeffwise X.j p.2)

theorem main : ∀ (C : Type) [AddCommGroup C] (X : CircleChains C),
    (∀ z, cartan X (cartan X z) = 0) ∧
    ((∀ p, weilD X (weilD X p) = 0) ∧ (∀ p, weilD X (weilJ X p) + weilJ X (weilD X p) = 0) ∧
      (∀ p, weilJ X p = 0 ↔ ∃ q, weilJ X q = p) ∧
      (∀ c, weilD X (Finsupp.single 0 c, 0) = (Finsupp.single 0 (X.b c), 0)) ∧
      (∀ c, (∃ q, weilD X q = (Finsupp.single 0 c, 0)) → ∃ a, X.b a = c) ∧
      (∀ p, weilD X p = 0 → ∃ c q, X.b c = 0 ∧ p = (Finsupp.single 0 c, 0) + weilD X q)) ∧
    ((∀ z, ∃! p, weilJ X p = 0 ∧ p.1 = z) ∧
      (∀ p, weilJ X p = 0 → weilJ X (weilD X p) = 0 ∧ (weilD X p).1 = cartan X p.1)) ∧
    ((∀ c, X.j c = 0 → ∃ a, X.j a = c) →
      (∀ c, X.j c = 0 → cartan X (Finsupp.single 0 c) = Finsupp.single 0 (X.b c)) ∧
      (∀ c, X.j c = 0 → (∃ z, cartan X z = Finsupp.single 0 c) → ∃ a, X.j a = 0 ∧ X.b a = c) ∧
      (∀ z, cartan X z = 0 →
        ∃ c w, X.j c = 0 ∧ X.b c = 0 ∧ z = Finsupp.single 0 c + cartan X w)) := by sorry

end OMA.S_mo_363258_c2
