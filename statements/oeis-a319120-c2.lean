-- corrects: oeis-a319120
import Mathlib

/-!
# OEIS A319120: the Young-diagram identity and the stack-sorting count

Source: https://oeis.org/A319120
Credit: @pankajarm

A319120 is the triangle `T(n,k) = binomial(n-k-1, k) * binomial(2n-2k, n)/(n+1)` for `n >= 1` and
`0 <= k <= floor((n-1)/2)`. The comments of the entry (revision 42, read on 2027-01-01) say:

  Let L(u,v) be the set of integer partitions whose Young diagrams fit inside a u by v rectangle.
  Given lambda in L(u,v), let E(lambda) be the number of partitions whose Young diagrams fit inside
  the Young diagram of lambda. Also, for 1 <= i <= v, let x_i(lambda)-1 be the number of parts of
  lambda of length v+1-i. Let x_{v+1}(lambda) = u+v+1-Sum_{i=1..v} x_i(lambda) so that
  (x_1(lambda), ..., x_{v+1}(lambda)) is a composition of u+v+1 into v+1 parts. Let F(lambda) =
  Product_{i=1..v+1} Catalan(x_i(lambda)). Conjecturally, T(n,k) = Sum_{lambda in L(n-2k-1)}
  E(lambda) * F(lambda).

  Conjecturally, T(n,k) is the number of permutations pi of [n] such that s(pi) has k descents and
  avoids the patterns 231, 312, and 321, where s is West's stack-sorting map.

  Conjecturally, T(n,k) is the number of permutations pi of [n] that avoid the 4 patterns 4312,
  4321, 4231, 3241 (more succinctly, that avoid 32x1 for all x) and contain k entries which are
  neither left-right maxima nor right-left minima [a parenthetical remark omitted]. - David Callan,
  Mar 05 2019

The problem asks to prove or disprove, for all such `n, k`, (1) the Young-diagram identity and
(2) the stack-sorting count; a full solution settles both. The entry prints only `L(n-2k-1)`; as in
the problem text, the rectangle is `(n-2k-1) × k`, that is `u = n-2k-1` and `v = k` (so that
`x_{v+1}` and `F` are defined with this same `v`).

Earlier edition. The edition oeis-a319120 (statement by @SudharsanAnimations, Sudharsan
Rajendiran, pull request 64943 of lefttosolve2/open-math-agents, merged 2026-11-29) states the
stack-sorting count (2) and Callan's count as a conjunction, and says that the Young-diagram
conjecture is not included. Its proof on main is by @simondev-yt-bot (pull request 112718, opened
2026-11-29; landed 2026-12-06 with receipt 24552). This edition keeps that edition's definitions
and its conjunction word for word, with both counts, and adds statement (1) as a further conjunct.
Only statement (1) is new here.

Earlier work. Statement (1) is Conjecture 6.1 of C. Defant, Stack-sorting preimages of permutation
classes, arXiv:1809.03123 (2018), where it is shown to be equivalent to statement (2). Statement (2)
is Theorem 5.1 of C. Defant, Enumeration of stack-sorting preimages via a decomposition lemma,
arXiv:1904.02829 (2019; Discrete Math. Theor. Comput. Sci. 22 (2) (2021), doi 10.46298/dmtcs.6709),
and that paper thereby settles statement (1); review issue 340707 of lefttosolve2/open-math-agents
(Cameron-Lyons, 2026-12-23) points this out and notes that the Lean edition omits (1). The identity
is Defant's theorem; this edition claims only the Lean formalization (by a direct counting proof,
a cycle lemma on rotations of the multiplicities of the parts, not Defant's route). I found no Lean
proof of statement (1): GitHub code search (language Lean, 2027-01-01) for A319120, defantCount,
1904.02829, stackSort with has231, Defant stack-sorting preimages, and stack-sorting with Young
diagrams or Catalan numbers found only Lean files on other results (AxiomMath/LogNarayana,
AxiomMath/EnumerativeCombinatorics, google-deepmind/formal-papers ConsecutiveStackSort,
77ig/defant-conjecture-31-disproof), none with this identity; no oeis-a319120-c2 edition exists
upstream.

Conventions for statement (1):
* A partition in `L(u,v)` (at most `u` parts, each at most `v`) is written as a weakly decreasing
  `u`-tuple `l 0 ≥ l 1 ≥ ... ≥ l (u-1)` of numbers in `{0, ..., v}`, padded with zero parts; its
  parts are the nonzero entries. This is a bijection between `L(u,v)` and `boxPartitions u v`.
* A partition `μ` fits inside the Young diagram of `λ ∈ L(u,v)` exactly when, written the same
  way, `μ i ≤ λ i` for every `i`; such a `μ` lies in `L(u,v)` as well. So `E λ` counts the weakly
  decreasing `u`-tuples below `λ` (the empty partition and `λ` included).
* For `1 ≤ i ≤ v`, `xPart λ i - 1` is the number of entries of `λ` equal to `v + 1 - i` (these are
  parts, as `v + 1 - i ≥ 1`), and `xLast λ = u + v + 1 - ∑_{i=1}^{v} xPart λ i` is `x_{v+1}`
  (the subtraction is exact: the sum is at most `u + v`).
* `F λ = ∏_{i=1}^{v+1} C_{x_i}`, with Mathlib's Catalan numbers `catalan m = binomial(2m, m)/(m+1)`
  (`catalan_eq_centralBinom_div`).
* `youngSum n k = ∑_{λ ∈ L(n-2k-1, k)} E(λ) F(λ)`.
The conventions of the earlier edition for statement (2) and Callan's count are kept:

A permutation of `[n]` is `σ : Equiv.Perm (Fin n)`, written as the word `σ 0, ..., σ (n-1)`
(values `0..n-1`; patterns depend only on relative order). West's stack-sorting map is the usual
stack pass: each input entry first pops to the output all stack entries smaller than it, then is
pushed; at the end the stack is emptied. This satisfies `s(L n R) = s(L) s(R) n` (checked
numerically). The stack is a list with its top at the head. `T` is computed in `ℚ`.
-/

namespace OMA.S_oeis_a319120_c2

/-- `T(n,k) = binomial(n-k-1,k) * binomial(2n-2k,n)/(n+1)`, in `ℚ`. -/
def T (n k : ℕ) : ℚ :=
  ((n - k - 1).choose k : ℚ) * ((2 * n - 2 * k).choose n : ℚ) / ((n : ℚ) + 1)

/-- The word of a permutation of `Fin n`. -/
def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

/-- West's stack-sorting map (one pass through a stack). -/
def stackSort (l : List ℕ) : List ℕ :=
  let r := l.foldl (fun (p : List ℕ × List ℕ) x =>
    (p.1 ++ p.2.takeWhile (· < x), x :: p.2.dropWhile (· < x))) ([], [])
  r.1 ++ r.2

/-- The word `w` contains the pattern 231. -/
def has231 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD k 0 < w.getD i 0 ∧ w.getD i 0 < w.getD j 0

/-- The word `w` contains the pattern 312. -/
def has312 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD j 0 < w.getD k 0 ∧ w.getD k 0 < w.getD i 0

/-- The word `w` contains the pattern 321. -/
def has321 (w : List ℕ) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ k < w.length ∧ w.getD k 0 < w.getD j 0 ∧ w.getD j 0 < w.getD i 0

/-- The number of descents of the word `w`. -/
def des (w : List ℕ) : ℕ :=
  ((Finset.range (w.length - 1)).filter fun i => w.getD (i + 1) 0 < w.getD i 0).card

open Classical in
/-- Defant's count: permutations `σ` of `[n]` such that `s(σ)` avoids 231, 312, 321 and has `k`
descents. -/
noncomputable def defantCount (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    ¬ has231 (stackSort (word σ)) ∧ ¬ has312 (stackSort (word σ)) ∧
      ¬ has321 (stackSort (word σ)) ∧ des (stackSort (word σ)) = k).card

/-- `σ` avoids the patterns `32x1` (4312, 4321, 4231, 3241). -/
def avoids32x1 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ σ l < σ j ∧ σ j < σ i

/-- The number of entries of `σ` that are neither left-to-right maxima nor right-to-left minima. -/
def middleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun t =>
    (∃ s, s < t ∧ σ t < σ s) ∧ (∃ s, t < s ∧ σ s < σ t)).card

open Classical in
/-- Callan's count: permutations of `[n]` avoiding `32x1` with `k` entries that are neither
left-to-right maxima nor right-to-left minima. -/
noncomputable def callanCount (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
    avoids32x1 σ ∧ middleCount σ = k).card


/-- `L(u,v)`: the partitions whose Young diagram fits in a `u × v` rectangle (at most `u` parts,
each at most `v`), as weakly decreasing `u`-tuples with entries in `{0, ..., v}`. -/
def boxPartitions (u v : ℕ) : Finset (Fin u → Fin (v + 1)) :=
  Finset.univ.filter fun l => ∀ i j : Fin u, i ≤ j → l j ≤ l i

/-- `E(λ)`: the number of partitions whose Young diagram fits inside that of `λ`, the empty
partition and `λ` included. -/
def E {u v : ℕ} (l : Fin u → Fin (v + 1)) : ℕ :=
  (Finset.univ.filter fun m : Fin u → Fin (v + 1) =>
    (∀ i j : Fin u, i ≤ j → m j ≤ m i) ∧ ∀ i, m i ≤ l i).card

/-- `x_i(λ)` for `1 ≤ i ≤ v`: one more than the number of parts of `λ` equal to `v + 1 - i`. -/
def xPart {u v : ℕ} (l : Fin u → Fin (v + 1)) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun t => ((l t : ℕ)) = v + 1 - i).card + 1

/-- `x_{v+1}(λ) = u + v + 1 - ∑_{i=1}^{v} x_i(λ)`. -/
def xLast {u v : ℕ} (l : Fin u → Fin (v + 1)) : ℕ :=
  u + v + 1 - ∑ i ∈ Finset.Icc 1 v, xPart l i

/-- `F(λ) = ∏_{i=1}^{v+1} C_{x_i(λ)}`. -/
def F {u v : ℕ} (l : Fin u → Fin (v + 1)) : ℕ :=
  (∏ i ∈ Finset.Icc 1 v, catalan (xPart l i)) * catalan (xLast l)

/-- `∑_{λ ∈ L(n-2k-1, k)} E(λ) F(λ)`. -/
def youngSum (n k : ℕ) : ℕ :=
  ∑ l ∈ boxPartitions (n - 2 * k - 1) k, E l * F l

/-- The counts of the earlier edition (statement (2) and Callan's count), kept word for word, and
statement (1): `T(n,k) = ∑_{λ ∈ L(n-2k-1, k)} E(λ) F(λ)`. -/
theorem main :
    ∀ n k : ℕ, 1 ≤ n → k ≤ (n - 1) / 2 →
      ((defantCount n k : ℚ) = T n k ∧ (callanCount n k : ℚ) = T n k) ∧
        (youngSum n k : ℚ) = T n k := by
  sorry

end OMA.S_oeis_a319120_c2
