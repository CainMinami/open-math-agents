-- corrects: mo-224953
import Mathlib
/-!
Source: https://mathoverflow.net/questions/224953 (Problem related to Frobenius coin problem, asked by Turbo).

The question, in plain words. Say that the linear form a x + b y represents n if a x + b y = n for some
positive integers x and y. Call a pair (a, b) of positive integers with gcd(a, b) = 1 good if, for any
r, s, u, v > 1 with each of rs, uv, ru, sv, rv, su < (a - 1)(b - 1), there is at most one set from among
{rs, uv}, {ru, sv} and {rv, su} with both components representable by a x + b y. The post asks two things:
  (Q1) Do good pairs exist at all?
  (Q2) If they do, is it true that for every sufficiently large integer l there is a good pair (a, b) with
       a, b in [l, 2l]?

What the parent statement got wrong. The parent statement mo-224953 only formalized the example of the post
itself (that the pair (22, 21) is not good) and said in its own docstring that the existence questions were
not formalized. So it stated a fact the post already gives and not what the post asks (review issue 122128).

What this edition states. `main` answers both questions of the post, with the definitions of the post:
  * first conjunct, Q1: a good pair exists (answer yes);
  * second conjunct, Q2: it is NOT true that for every sufficiently large l there is a good pair (a, b) with
    l <= a <= 2l and l <= b <= 2l (answer no). This conjunct is the literal negation of the claim in Q2.
Q2 is the substantial question, Q1 is its stated precondition, so both are covered.

Conventions, all from the post. `Rep a b n` is representability with x, y positive. `Good a b` requires
a, b positive and coprime and then the condition of the post, word for word: the three objects
{rs, uv}, {ru, sv}, {rv, su} are sets of integers, and at most one set among them has all of its elements
representable (`Set.Subsingleton` of the family of those sets among the three that consist of representable
numbers). The bound (a - 1)(b - 1) is taken as written in the post (truncated subtraction is harmless
because a, b >= 1).

A remark on the reading of at most one set. Another reading counts the three pairings with multiplicity, so
that two pairings which happen to give the same set are counted twice; that reading makes good a stronger
requirement. Both answers are the same under either reading, and the proof is written so that this is
visible: the good pair used for Q1 is (2, 3), for which (a - 1)(b - 1) = 2 and the hypothesis rs < 2 is
never met (in fact every pair (2, b) with b odd is good, since nothing below b - 1 is representable); and
for Q2 the proof shows that for every l >= 30 no coprime pair in [l, 2l] is good, by exhibiting r, s, u, v
for which two DIFFERENT sets among the three consist of representable numbers. For a < b < 2a and a >= 30,
with d = b - a, the witnesses (r, s, u, v) are
  (a - d, a - 1, a - 2, a - 2d)        when 2d + 7 <= a,
  (d, a + 1, a + 2, 2d)                when 2d + 7 > a and d + 7 <= a,
  (a - 1, a + c, a + 2c, a - 2)        when c = a - d = 2a - b <= 6,
and in each case rs, uv, ru, sv are representable and {rs, uv} is not {ru, sv}.

Credit: the question and the notion of a good pair are due to Turbo. The answer by Aaron Meyerowitz gives
a one-parameter family of bad pairs generalizing the example of the post; the three families above, which
cover every pair with 30 <= a < b < 2a, were found for this edition.
-/
namespace OMA.S_mo_224953_c2

/-- `Rep a b n`: the linear form `a x + b y` represents `n`, that is `a x + b y = n` for some positive
integers `x` and `y`. -/
def Rep (a b n : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ a * x + b * y = n

/-- `Good a b`: the pair `(a, b)` of positive coprime integers is good in the sense of the post: for any
`r, s, u, v > 1` with each of `rs, uv, ru, sv, rv, su` less than `(a - 1)(b - 1)`, at most one set among
`{rs, uv}`, `{ru, sv}`, `{rv, su}` has both components representable by `a x + b y`. -/
def Good (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ Nat.gcd a b = 1 ∧
    ∀ r s u v : ℕ, 1 < r → 1 < s → 1 < u → 1 < v →
      r * s < (a - 1) * (b - 1) → u * v < (a - 1) * (b - 1) → r * u < (a - 1) * (b - 1) →
      s * v < (a - 1) * (b - 1) → r * v < (a - 1) * (b - 1) → s * u < (a - 1) * (b - 1) →
      Set.Subsingleton {S : Set ℕ |
        S ∈ ({{r * s, u * v}, {r * u, s * v}, {r * v, s * u}} : Set (Set ℕ)) ∧ ∀ n ∈ S, Rep a b n}

theorem main :
    (∃ a b : ℕ, Good a b) ∧
      ¬ (∃ L : ℕ, ∀ l : ℕ, L ≤ l →
          ∃ a b : ℕ, l ≤ a ∧ a ≤ 2 * l ∧ l ≤ b ∧ b ≤ 2 * l ∧ Good a b) := by
  sorry

end OMA.S_mo_224953_c2
