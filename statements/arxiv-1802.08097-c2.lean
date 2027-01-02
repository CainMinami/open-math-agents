-- corrects: arxiv-1802.08097
import Mathlib

/-!
# Short cyclic orbits of Young diagrams in the k by (n - k) rectangle

Source: https://arxiv.org/abs/1802.08097
Credit: @pankajarm; the setting and Corollary 3.7 are due to Alexander Kuznetsov and Maxim Smirnov.

As in the proof of Lemma 3.9 of the source, a Young diagram in `Y_{k,n}` is a binary word of length
`n` with `k` zeros, written here as the set `S ⊆ Z/n` of positions of its zeros, and the cyclic
action is rotation `S ↦ S + 1`. The rank `R_{k,n}` of `K_0` of the residual category is the number
of diagrams whose orbit is shorter than `n`, that is, fixed by a nonzero rotation.
Background result: if `S + r = S` then `|S| · r = 0` in `Z/n`; hence for `gcd(k, n) = 1` no
`k`-subset has a short orbit and all `C(n, k)` diagrams have orbit length `n`, so `R_{k,n} = 0`
(the combinatorial side of Corollary 3.7). Conjecture 3.10, on completely orthogonal exceptional
collections, is not covered; no categories are formalized.
-/

namespace OMA.S_arxiv_1802_08097_c2

/-- `S` has a short orbit under rotation: some nonzero rotation `x ↦ x + r` maps `S` onto itself. -/
def IsShortOrbit {n : ℕ} (S : Finset (ZMod n)) : Prop :=
  ∃ r : ZMod n, r ≠ 0 ∧ S.image (· + r) = S

theorem main : ∀ (n k : ℕ) [NeZero n],
    (∀ (S : Finset (ZMod n)) (r : ZMod n), S.image (· + r) = S → (S.card : ZMod n) * r = 0) ∧
    (Nat.Coprime k n →
      (∀ S : Finset (ZMod n), S.card = k → ¬ IsShortOrbit S) ∧
      Nat.card {S : Finset (ZMod n) // S.card = k ∧ ¬ IsShortOrbit S} = n.choose k) := by
  sorry

end OMA.S_arxiv_1802_08097_c2
