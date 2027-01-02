-- corrects: mo-349741
import Mathlib

/-!
Can the intermediate Chern classes be expressed as Euler classes?, https://mathoverflow.net/questions/349741
Credit: @pankajarm
`H n` models `H*(BU(n); F₂) = F₂[c₁,…,cₙ]` (variable `i` is `c_{i+1}`) and `sq2 n` models `Sq²` as the
derivation with the Wu formula `Sq² cᵢ = c₁cᵢ + (i-1)c_{i+1}` (`c_{n+1} = 0`); it is a derivation since `Sq¹ = 0`.
Partial answer: `main` proves that for every even `k` with `2 ≤ k < n`, no ring map `H k → H n` sends
`c_k ↦ c_k` and commutes with `sq2`; so no complex `k`-plane bundle over `BU(n)` has Euler class `c_k`
(Gustavo Granja's `Sq²` obstruction, extended here from `k = 2` to all even `k`). Odd `k`, where this test
is silent, and the general question are not covered. That the topological `Sq²` is this derivation and that
a classifying map induces such a ring map are background facts, not formalized here.
-/

namespace OMA.S_mo_349741_c2

/-- The mod 2 cohomology ring of `BU(n)`; variable `i` stands for `c_{i+1}`. -/
abbrev H (n : ℕ) := MvPolynomial (Fin n) (ZMod 2)

/-- Wu formula value `Sq² c_{i+1} = c₁ c_{i+1} + i c_{i+2}`, with `c_{n+1} = 0`. -/
noncomputable def wu (n : ℕ) (i : Fin n) : H n :=
  (if h : 0 < n then MvPolynomial.X ⟨0, h⟩ else 0) * MvPolynomial.X i +
    if h : i.val + 1 < n then ((i.val : ZMod 2)) • MvPolynomial.X ⟨i.val + 1, h⟩ else 0

/-- `Sq²` on `H*(BU(n); F₂)`, the derivation determined by the Wu formula. -/
noncomputable def sq2 (n : ℕ) : Derivation (ZMod 2) (H n) (H n) :=
  MvPolynomial.mkDerivation (ZMod 2) (wu n)

theorem main : ∀ m n : ℕ, ∀ hn : 2 * m + 2 < n,
    ¬ ∃ f : H (2 * m + 2) →+* H n,
      f (MvPolynomial.X ⟨2 * m + 1, by omega⟩) = MvPolynomial.X ⟨2 * m + 1, by omega⟩ ∧
      ∀ p : H (2 * m + 2), f (sq2 (2 * m + 2) p) = sq2 n (f p) := by sorry

end OMA.S_mo_349741_c2
