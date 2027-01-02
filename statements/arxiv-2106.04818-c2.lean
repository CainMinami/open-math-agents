-- corrects: arxiv-2106.04818
import Mathlib

/-!
Restrictions of characters in p-solvable groups, https://arxiv.org/abs/2106.04818
(Damiano Rossi, Benjamin Sambale).

Question (Conjecture 5): "Let P be a Sylow p-subgroup of a finite group G and let χ ∈ Irr(G). Then χ_P is an
integral linear combination of characters induced from subgroups Q ≤ P such that χ(1)_p = |P : Q|."

Partial answer: `main` proves the conclusion for every finite group `G` (not assumed p-solvable) and every
character `χ` that is induced from a character `ψ` of degree prime to `p` of a subgroup `H` of `p`-power index; no
irreducibility is needed. In this case one induced character is enough: `χ_P` is induced from the restriction
of `ψ` to `Q = P ∩ H`, and `|P : Q| = |G : H| = χ(1)_p`. With `H = G` this contains all characters of degree
prime to `p`,
and it contains all characters induced from linear characters of subgroups of `p`-power index. Characters
not of this form (for instance primitive ones of degree divisible by `p`) are not covered here; for p-solvable `G` the
paper proves the conclusion for all irreducible characters. The proof is Mackey's
formula with a single double coset; the paper uses a similar reduction for imprimitive characters.

Model: characters are functions to the complex numbers, traces of representations on `ℂ^n`; `ind H θ` is the
usual sum over representatives of the left cosets of `H`.

The parent stated only some computations with 2 by 2 matrices.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2106_04818_c2

/-- `χ` is the character of a finite dimensional complex representation. -/
def IsChar {G : Type} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℂ G (Fin n → ℂ)), χ = fun g => LinearMap.trace ℂ (Fin n → ℂ) (ρ g)

open Classical in
/-- The induced function: the sum of `θ(t⁻¹ g t)` over representatives `t` of the left cosets of `H`, where `θ` is
extended by zero outside `H`. -/
noncomputable def ind {G : Type} [Group G] [Finite G] (H : Subgroup G) (θ : H → ℂ) (g : G) : ℂ :=
  ∑ᶠ c : G ⧸ H, if h : c.out⁻¹ * g * c.out ∈ H then θ ⟨c.out⁻¹ * g * c.out, h⟩ else 0

/-- The conclusion of Conjecture 5 for the character `χ` of degree `n`. -/
def IsCombination {G : Type} [Group G] [Finite G] (p : ℕ) (P : Subgroup G) (χ : G → ℂ) (n : ℕ) : Prop :=
  (fun x : P => χ x) ∈ AddSubgroup.closure
    {f : P → ℂ | ∃ (Q : Subgroup P) (θ : Q → ℂ), IsChar θ ∧ Q.index = p ^ n.factorization p ∧ f = ind Q θ}

theorem main : ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (H : Subgroup G) (a : ℕ) (ψ : H → ℂ) (m : ℕ),
    H.index = p ^ a → IsChar ψ → ψ 1 = m → ¬ p ∣ m →
      ∃ n : ℕ, ind H ψ 1 = n ∧ n.factorization p = a ∧ IsCombination p P (ind H ψ) n ∧
        (H.subgroupOf P).index = p ^ a ∧
        ∀ x : P, ind H ψ x = ind (H.subgroupOf P) (fun q => ψ ⟨((q : P) : G), q.2⟩) x := by sorry

end OMA.S_arxiv_2106_04818_c2
