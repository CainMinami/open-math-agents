-- corrects: arxiv-1905.07554
import Mathlib

/-!
The Lie algebra of classical mechanics, https://arxiv.org/abs/1905.07554
Authors: Robert I. McLachlan, Ander Murua

Question (Conjecture 1): consider all systems with kinetic energy T = p·p/2 and smooth potential V on R^d,
with arbitrary d. Is every linear identity between Lie brackets of T and V that holds for all of them already
an identity of the Lie algebra of classical mechanics L_P(A, B)?

Partial answer: `main` treats the abelian part of L_P(A, B), spanned by the modified potentials
V, V∗V, (V∗V)∗V, ... with U₁∗U₂ = {U₂, {U₁, T}}, one for each (unordered) full binary tree.
(1) The eight modified potentials with at most five factors V satisfy no linear identity, and this already holds
for the Euclidean systems of any single dimension d ≥ 1.
(2) With six factors the one-dimensional systems do satisfy an extra identity, written out below, for every
smooth potential V.
(3) That identity fails for the planar Euclidean system V = q₀² q₁, so it is not an identity of L_P(A, B).
Hence Conjecture 1 would be false if only d = 1 were allowed. (Whether d = 2, or any other single dimension
d ≥ 2, is enough for six or more factors is not decided here.)
The paper already shows that there is no extra identity on this abelian part when all dimensions d are used
together, and the same for the brackets {U, T} with U in it; (1)-(3) concern a single fixed dimension. What stays
open: all other brackets of positive degree, which are the main part of Conjecture 1. We did not check whether
(1)-(3) are in the literature.

Modelling: functions on phase space are functions of (q, p) in R^d × R^d; `poisson` is the canonical bracket
written with partial derivatives; `ev V t` is the function attached to the tree t.
The parent statement was the nilpotency remark (5) of Section 2.1, not about the conjecture.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1905_07554_c2

/-- Functions on the phase space `ℝ^d × ℝ^d`. -/
abbrev Obs (d : ℕ) : Type := (Fin d → ℝ) → (Fin d → ℝ) → ℝ

/-- Canonical Poisson bracket `∑ (∂F/∂qᵢ ∂G/∂pᵢ - ∂F/∂pᵢ ∂G/∂qᵢ)`. -/
noncomputable def poisson {d : ℕ} (F G : Obs d) : Obs d := fun q p => ∑ i,
  (deriv (fun s => F (Function.update q i s) p) (q i) * deriv (fun s => G q (Function.update p i s)) (p i) -
   deriv (fun s => F q (Function.update p i s)) (p i) * deriv (fun s => G (Function.update q i s) p) (q i))

/-- Euclidean kinetic energy `p·p/2`. -/
noncomputable def kinetic (d : ℕ) : Obs d := fun _ p => (∑ i, p i ^ 2) / 2

/-- Formal products of the generator `B` under the nonassociative operation `∗`. -/
inductive Tree | B | star (U₁ U₂ : Tree)

/-- The modified potential attached to a formal product: `B` is sent to the potential `V`, and
`U₁ ∗ U₂` to `{U₂, {U₁, T}}`. -/
noncomputable def ev {d : ℕ} (V : (Fin d → ℝ) → ℝ) : Tree → Obs d
  | .B => fun q _ => V q
  | .star U₁ U₂ => poisson (ev V U₂) (poisson (ev V U₁) (kinetic d))

/-- `T2 = B∗B`. -/
abbrev T2 : Tree := .star .B .B
/-- `T3 = (B∗B)∗B`. -/
abbrev T3 : Tree := .star T2 .B
/-- `T4 = ((B∗B)∗B)∗B`. -/
abbrev T4 : Tree := .star T3 .B
/-- `T22 = (B∗B)∗(B∗B)`. -/
abbrev T22 : Tree := .star T2 T2

/-- The eight products with at most five factors. -/
def small : Fin 8 → Tree :=
  ![.B, T2, T3, T4, T22, .star T4 .B, .star T22 .B, .star T3 T2]

/-- The extra relation with six factors, as a function on phase space. -/
noncomputable def relation {d : ℕ} (V : (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  ev V (.star (.star T3 T2) .B) q p - ev V (.star (.star T22 .B) .B) q p + ev V (.star T4 T2) q p
    - 2 * ev V (.star T22 T2) q p + ev V (.star T3 T3) q p

theorem main :
    (∀ d : ℕ, 1 ≤ d → ∀ c : Fin 8 → ℝ,
      (∀ V : (Fin d → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → ∀ q p, ∑ i, c i * ev V (small i) q p = 0) → c = 0) ∧
    (∀ V : (Fin 1 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) V → ∀ q p, relation V q p = 0) ∧
    (∃ q p, relation (fun q : Fin 2 → ℝ => q 0 ^ 2 * q 1) q p ≠ 0) := by sorry

end OMA.S_arxiv_1905_07554_c2
