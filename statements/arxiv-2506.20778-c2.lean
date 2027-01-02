-- corrects: arxiv-2506.20778
import Mathlib

/-!
# Totally asymmetric SICs over finite fields in infinitely many dimensions

Source: Joseph W. Iverson, Dustin G. Mixon, *Asymmetric SICs over finite fields*,
arXiv:2506.20778v1, Section 3, Conjecture 24: "There exist totally asymmetric SICs in infinitely
many dimensions over various finite fields. Specifically, for infinitely many choices of d, there
exists a modular Hadamard matrix H of order d for which Aut_s(H̃) is trivial, and d ≡ 8 mod p for
some prime p ≡ 3 mod 4, so that the SIC in F_{p²}^d constructed by Theorem 2 has trivial weak
automorphism group."

**What was wrong.** The earlier statement was Theorem 2 of the paper, the construction of the SIC
from a modular Hadamard matrix. The paper proves it. Symmetry was not mentioned.

**What changed.** `main` is now the conjecture in its precise form (the sentence starting with
"Specifically"). By Theorem 2 and Theorem 15(c) of the source it gives the first sentence.

Notes.
* Theorem 2: a modular Hadamard matrix over K has H_ij² = 1 and HᵀH = d·I. Here K = F_p = `ZMod p`,
  for which the SIC lives over F_{p²}.
* Section 3: H̃ is indexed by pairs, with (i,k)-th block r_k r_iᵀ, where r_i is the i-th row of H.
  So H̃((i,j),(k,l)) = H_kj H_il.
* Definition 11(b),(d): Aut_s(G) is the group of permutations π for which there are signs ε with
  G(π x, π y) = ε_x ε_y G(x,y) for all x, y. "Trivial" means that only the identity does this.
* H and the prime p may depend on d. The primes are not fixed ("over various finite fields").
* The source reports such matrices for d = 36, p = 7 (Example 23), so the condition can be met.
-/

namespace OMA.S_arxiv_2506_20778_c2

/-- A Hadamard matrix modulo `p`: entries of square `1` and `HᵀH = d·I`. -/
def IsModularHadamard {d p : ℕ} (H : Matrix (Fin d) (Fin d) (ZMod p)) : Prop :=
  (∀ i j, H i j ^ 2 = 1) ∧ H.transpose * H = (d : ZMod p) • (1 : Matrix (Fin d) (Fin d) (ZMod p))

/-- The matrix `H̃` of Section 3, indexed by pairs. -/
def tilde {d p : ℕ} (H : Matrix (Fin d) (Fin d) (ZMod p)) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) (ZMod p) :=
  Matrix.of fun x y => H y.1 x.2 * H x.1 y.2

/-- `π` is a strong automorphism of `G`: it preserves `G` up to signs `ε`. -/
def IsStrongAut {X R : Type} [Ring R] (G : Matrix X X R) (π : Equiv.Perm X) : Prop :=
  ∃ ε : X → R, (∀ x, ε x = 1 ∨ ε x = -1) ∧ ∀ x y, G (π x) (π y) = ε x * ε y * G x y

/-- Conjecture 24 of arXiv:2506.20778. -/
theorem main :
    {d : ℕ | ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ (d : ZMod p) = 8 ∧
      ∃ H : Matrix (Fin d) (Fin d) (ZMod p), IsModularHadamard H ∧
        ∀ π : Equiv.Perm (Fin d × Fin d), IsStrongAut (tilde H) π → π = 1}.Infinite := by
  sorry

end OMA.S_arxiv_2506_20778_c2
