-- corrects: oeis-a271218
import Mathlib

/-!
# A271218: Burns's three asymptotics for the actual counts of symmetric linked diagrams

Source: https://oeis.org/A271218 (and https://oeis.org/A047974)
Credit: @pankajarm

A271218: Number of symmetric linked diagrams with n links and no simple link.
(Jonathan Burns, Apr 13 2016.) The formula section of the entry (oeisdata, read 2027-01-01) says:

  a(n) = 2*a(n-1) + (2n-3)*a(n-2) - (2n-5)*a(n-3) + 2*a(n-4) - a(n-5).
  a(n) = a(n-1) + 2*(n-1)*a(n-2) + a(n-3) + a(n-4) + 2*sum( k=0..n-4, a(k) ).
  a(n) ~ 2^(-1/2) * e^(-5/8) * (2n/e)^(n/2) * e^( sqrt(n/2) )  (conjectured).
  a(n)/a(n-1) ~ sqrt(2n)  (conjectured).
  a(n)/A047974(n) ~ 1/sqrt(e)  (conjectured).

The site problem defines a(n) as the number of matchings of the points 1, ..., 2n into n pairs
(links) that are unchanged by the reflection i ↦ 2n + 1 - i and have no pair {i, i + 1}, and s(n)
as the number of all such symmetric matchings (A047974), and asks for a proof or disproof of the
three asymptotic statements; a(0), a(1), ... = 1, 0, 1, 3, 12, 39, 167, 660, ...

Earlier edition. The edition oeis-a271218 (statement and proof by Robert Leshner, @rleshner, with
OpenAI Codex: pull requests 68466 and 81015 of lefttosolve2/open-math-agents, both merged on
2026-11-29; confirmed in review issue 317891 by Cameron-Lyons, 2026-12-19) proves the three
asymptotics for the sequence `Burns.diagrams` defined by Burns's five-term recurrence, compared with
the sequence `Burns.base` defined by the recurrence of A047974. It does not define either sequence
as a count of diagrams, so it does not show that the numbers it studies are the numbers the problem
asks about. This edition keeps the definitions and the statement `Burns.Statement` of that edition
word for word (as the first conjunct of `main`, credited to it) and adds what is new here: the two
counts as Lean definitions (`s` and `a` below), the proof that they equal `Burns.base` and
`Burns.diagrams`, and the three asymptotic statements for the counts themselves.

Earlier work. The five-term recurrence is stated in the entry without proof (Burns's preprint is
unpublished). Krasko and Omelchenko, Enumeration of chord diagrams without loops and parallel chords,
Electron. J. Combin. 24(3) (2017) P3.43, arXiv:1601.05073 (2016), derive by a removal argument their
recurrence (12), a_m = a_(m-1) + d(m-1) a_(m-2) - a_(m-3) + a_(m-4), for d-symmetric loopless linear
diagrams with d even, and use that flipping the right half of a 2-symmetric diagram gives a diagram
with reflection symmetry; the earlier edition cites this as the independent four-term
characterization of the auxiliary sequence of its proof.
Vaclav Kotesovec recorded the asymptotic of A047974 in the entry A047974 (2012); the earlier proof
derives it. GitHub code search (2027-01-01) for symmetric linked or chord diagrams, A271218,
A047974, Krasko Omelchenko and simple link in Lean code found no Lean count of these diagrams (the
hits are unrelated: links to Bala's note stored with A047974 in files about A000262 and A082579,
hexadecimal data, other uses of the words). None found beyond these.

Conventions.
* The points 1, ..., 2n of the site text are the elements 0, ..., 2n - 1 of `Fin (2 * n)` (point p
  is the element p - 1). A linked diagram is the map `f` sending each point to the other end of its
  link: an involution without fixed points. The reflection i ↦ 2n + 1 - i is `Fin.rev`
  (j ↦ 2n - 1 - j), and the diagram is unchanged by it exactly when `f (Fin.rev i) = Fin.rev (f i)`
  for all i. A simple link is a pair {i, i + 1}, that is, `f i = i + 1` for some i.
* `s n` and `a n` are the numbers of these maps (natural numbers), cast to ℝ in the statements.
* `a(n) ~ g(n)` is stated as `a n / g n → 1`; statement 2 is stated for n + 1 in place of n, in the
  same form as in the earlier edition.
-/

namespace OMA.S_oeis_a271218_c2

namespace Burns

/-- The total symmetric matching count A047974, by looking at the partner of
the first site in a matching folded at its reflection axis. -/
noncomputable def base : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => base (n+1)+2*((n:ℝ)+1)*base n

/-- Burns's exact five-term enumeration in A271218. Its independent four-term
linear-diagram characterization follows from Krasko & Omelchenko, Lemma 3.2,
by flipping the second half and excluding the fixed central chord. -/
noncomputable def diagrams : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 12
  | n+5 => 2*diagrams (n+4)+(2*(n:ℝ)+7)*diagrams (n+3)-
      (2*(n:ℝ)+5)*diagrams (n+2)+2*diagrams (n+1)-diagrams n

noncomputable def normDiagrams (n : ℕ) : ℝ :=
  (2:ℝ)^(-(1/2:ℝ))*Real.exp (-(5/8:ℝ))*
  (2*(n:ℝ)/Real.exp 1)^((n:ℝ)/2)*Real.exp (Real.sqrt ((n:ℝ)/2))

open Filter Topology
def Statement : Prop :=
  Tendsto (fun n=>diagrams n/normDiagrams n) atTop (𝓝 1) ∧
  Tendsto (fun n=>diagrams (n+1)/diagrams n/Real.sqrt (2*((n:ℝ)+1))) atTop (𝓝 1) ∧
  Tendsto (fun n=>diagrams n/base n) atTop (𝓝 (1/Real.sqrt (Real.exp 1)))
end Burns

/-- The symmetric linked diagrams with `n` links. The points `1, 2, …, 2n` of the site text are
the elements `0, 1, …, 2n - 1` of `Fin (2 * n)`, and a linked diagram is the map `f` that sends each
point to the other end of its link: `f` is an involution (`f (f i) = i`) without fixed points
(`f i ≠ i`). The reflection `i ↦ 2n + 1 - i` is `Fin.rev` (`j ↦ 2n - 1 - j`), and the diagram is
symmetric when its links are carried to links by it: `f (Fin.rev i) = Fin.rev (f i)`. -/
def symDiagrams (n : ℕ) : Finset (Fin (2 * n) → Fin (2 * n)) :=
  Finset.univ.filter (fun f => (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) ∧
    (∀ i, f (Fin.rev i) = Fin.rev (f i)))

/-- The symmetric linked diagrams with `n` links and no simple link: no link joins two
neighbouring points `i` and `i + 1`. -/
def noSimpleLink (n : ℕ) : Finset (Fin (2 * n) → Fin (2 * n)) :=
  (symDiagrams n).filter (fun f => ∀ i : Fin (2 * n), (f i : ℕ) ≠ (i : ℕ) + 1)

/-- `s n`: the number of symmetric linked diagrams with `n` links (A047974). -/
def s (n : ℕ) : ℕ := (symDiagrams n).card

/-- `a n`: the number of symmetric linked diagrams with `n` links and no simple link (A271218). -/
def a (n : ℕ) : ℕ := (noSimpleLink n).card

open Filter Topology

theorem main :
    Burns.Statement ∧
    (∀ n : ℕ, (s n : ℝ) = Burns.base n) ∧
    (∀ n : ℕ, (a n : ℝ) = Burns.diagrams n) ∧
    Tendsto (fun n => (a n : ℝ) / Burns.normDiagrams n) atTop (𝓝 1) ∧
    Tendsto (fun n => (a (n + 1) : ℝ) / (a n : ℝ) / Real.sqrt (2 * ((n : ℝ) + 1))) atTop (𝓝 1) ∧
    Tendsto (fun n => (a n : ℝ) / (s n : ℝ)) atTop (𝓝 (1 / Real.sqrt (Real.exp 1))) := by
  sorry

end OMA.S_oeis_a271218_c2
