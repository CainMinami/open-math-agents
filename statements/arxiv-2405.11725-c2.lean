-- corrects: arxiv-2405.11725
import Mathlib

/-!
Accessing non-abelian quotients of the Grothendieck-Teichmueller group via elementary tools,
https://arxiv.org/abs/2405.11725
Authors: Ivan Bortnovskyi, Vasily A. Dolgushev, Borys Holikov, Vadym Pashkovskyi.

Question: "we conjecture that the natural homomorphism from G_Q to the finite group GTSh(K, K) is surjective for every
object K of the dihedral poset" (Conjecture 5.1; the objects are K^(n), n >= 3, and K^(n) = K^(2n) for odd n).

Background result: a reduction of the conjecture for odd n. By Proposition 4.5 of the paper GTSh(K^(n), K^(n)) is, for
odd n >= 3, the semidirect product Z/n x| (Z/4n)^*, and the composite of the natural map from G_Q with the projection to
(Z/4n)^* is the cyclotomic character, which is surjective. `main` proves for every group Gamma and every homomorphism
rho from Gamma to this semidirect product that is surjective onto (Z/4n)^*:
(1) rho is surjective if and only if for every prime p dividing n there are g, h in Gamma such that rho(g h) and
    rho(h g) have different translation parts modulo p, that is, the image of rho in Z/p x| (Z/4p)^* is not abelian;
(2) surjectivity onto (Z/4n)^* alone is not enough: the section u -> (0, u) is a counterexample for each odd n >= 3. Its
    image contains (0, -1), the image of complex conjugation.
With Gamma = G_Q this says that the conjecture for K^(n), n odd, holds exactly when the arithmetical part is not abelian
modulo each prime p dividing n. That non-abelianness, hence the conjecture, stays open here; even n is not treated.
G_Q, the map from G_Q, and the identification in Proposition 4.5 are not formalised.
We did not check whether this reduction is in the literature.
The parent stated only K^(n) = K^(2n) for odd n, which says nothing on surjectivity.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2405_11725_c2

/-- `(Z/4n)^*` acts on `Z/n` by multiplication with the residue modulo `n`. -/
def act (n : ℕ) : (ZMod (4 * n))ˣ →* MulAut (Multiplicative (ZMod n)) :=
  (MulAutMultiplicative (ZMod n)).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut (ZMod n)ˣ (ZMod n)).comp (ZMod.unitsMap (Dvd.intro_left 4 rfl)))

/-- The group `Z/n ⋊ (Z/4n)^*` of Proposition 4.5; `(k, u) (l, v) = (k + u l, u v)`. -/
abbrev GTn (n : ℕ) : Type := Multiplicative (ZMod n) ⋊[act n] (ZMod (4 * n))ˣ

/-- The translation part `k` of `(k, u)`, reduced modulo a divisor `p` of `n`. -/
def transl {n p : ℕ} (h : p ∣ n) (x : GTn n) : ZMod p := ZMod.castHom h (ZMod p) (Multiplicative.toAdd x.left)

theorem main : ∀ n : ℕ, 3 ≤ n → Odd n →
    (∀ (Γ : Type) [Group Γ] (ρ : Γ →* GTn n),
      Function.Surjective (fun g => (ρ g).right) →
      (Function.Surjective ρ ↔
        ∀ (p : ℕ) (h : p ∣ n), p.Prime → ∃ g h' : Γ, transl h (ρ (g * h')) ≠ transl h (ρ (h' * g)))) ∧
    (∃ ρ : (ZMod (4 * n))ˣ →* GTn n, Function.Surjective (fun g => (ρ g).right) ∧ (ρ (-1)).left = 1 ∧
      ¬ Function.Surjective ρ) := by sorry

end OMA.S_arxiv_2405_11725_c2
