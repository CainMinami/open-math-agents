-- corrects: mo-414413-c2
import Mathlib

/-!
https://mathoverflow.net/questions/414413 asks about groups G > H > K satisfying
condition (*): for every g in G \ H, G = K g K ∪ H. Specifically, it asks:
(1) for a general theory or classification, even for finite groups;
(2) what permutational properties (*) imposes on the action of H on H/K, either alone
or together with H having trivial normal core in G; and
(3) for examples of (*) with H of trivial core that are not imprimitive rank 3 actions
(where K has exactly 3 double cosets in G and H acts 2-transitively on H/K), noting that
(*) does not appear to bound the number of double cosets of K in G.

The earlier edition `mo-414413-c2` only restated (*) as a 2-by-block-transitivity predicate
and translated trivial normal core to faithfulness of the block action, without establishing
structural consequences, properties of the action of H on H/K, or non-rank-3 trivial-core
examples.

This statement establishes all three mathematical parts:
1. General theory (see also arXiv:2211.06848, Section 2): for every G > H > K satisfying (*),
   (a) H is the largest proper subgroup of G containing K (in particular the unique maximal
       subgroup of G containing K);
   (b) if H has trivial normal core in G, then every nontrivial normal subgroup N of G
       supplements K (N ⊔ K = ⊤) and is nonabelian, and in particular G is not solvable;
   (c) if G is finite, then for every g not in H,
       (|G| - |H|) * |K ∩ g K g⁻¹| = |K|², and in particular ([G : H] - 1) * [H : K] divides |K|.
2. Action of H on H/K without trivial core: (*) imposes no restriction on the transitive
   action of H on H/K, since every group M with a proper subgroup L < M arises via a
   surjective homomorphism H → M pulling L back to K (preserving finiteness).
3. Trivial-core non-rank-3 examples and action of H on H/K with trivial core: for every n,
   there exist a finite group G and subgroups K < H < G satisfying (*) with trivial normal
   core of H in G such that K is normal in H with abelian quotient H/K, K is not maximal
   in H, H does not act 2-transitively on H/K, and K has at least max n 5 distinct double
   cosets in G (hence not rank 3, with unbounded number of double cosets).
-/

namespace OMA.S_mo_414413_c3

def DoubleCosetComplement {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  ∀ g : G, g ∉ H → ∀ x : G, x ∈ H ∨ ∃ u ∈ K, ∃ v ∈ K, x = u * g * v

theorem main :
    (∀ (G : Type) [Group G] (H K : Subgroup G), H < ⊤ → K < H → DoubleCosetComplement H K →
      (∀ M : Subgroup G, K ≤ M → M < ⊤ → M ≤ H) ∧
      (H.normalCore = ⊥ →
        (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ⊔ K = ⊤ ∧ ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) ∧
        ¬ Group.IsSolvable G) ∧
      (∀ [Fintype G],
        (∀ g : G, g ∉ H →
          (Nat.card G - Nat.card H) * Nat.card ↥(K ⊓ K.map (MulAut.conj g).toMonoidHom) =
            (Nat.card K) ^ 2) ∧
        (H.index - 1) * (K.subgroupOf H).index ∣ Nat.card K)) ∧
    (∀ (M : Type) [Group M] (L : Subgroup M), L < ⊤ →
      ∃ (G : Type) (_ : Group G) (H K : Subgroup G),
        H < ⊤ ∧ K < H ∧ DoubleCosetComplement H K ∧
        (Finite M → Finite G) ∧
        ∃ φ : H →* M, Function.Surjective φ ∧ L.comap φ = K.subgroupOf H) ∧
    (∀ n : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H K : Subgroup G),
      H < ⊤ ∧ K < H ∧ DoubleCosetComplement H K ∧
      H.normalCore = ⊥ ∧
      (K.subgroupOf H).Normal ∧
      (∀ x y : H, x * y * x⁻¹ * y⁻¹ ∈ K.subgroupOf H) ∧
      (∃ M : Subgroup G, K < M ∧ M < H) ∧
      ¬ (∀ a b c d : H ⧸ K.subgroupOf H, a ≠ b → c ≠ d → ∃ h : H, h • a = c ∧ h • b = d) ∧
      ∃ f : Fin (max n 5) → G, Pairwise fun i j => ∀ u ∈ K, ∀ v ∈ K, f i ≠ u * f j * v) := by
  sorry

end OMA.S_mo_414413_c3
