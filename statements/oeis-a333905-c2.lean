-- corrects: oeis-a333905
import Mathlib

/-!
# A333905, the lexicographically first sequence with a concatenation divisor (corrected)

Source: https://oeis.org/A333905

The definitions are those of `oeis-a333905`: the first term has index one, the history is
stored in reverse order, and each new term is the least positive unused number for which the
last required decimal divisibility holds.

Correction. Barker's recurrence `a(n) = 2*a(n-2)` is printed for `n > 6`. At `n = 8` it fails:
`a(8) = 8` while `2*a(6) = 12`. It holds at `n = 7` and for every `n > 8`, and the statement
below says exactly that. The generating function (given coefficient by coefficient, as in the
original file) and Spezia's closed form for `n > 6` (given by its two parity cases) are
unchanged.

The same correction, with a proof, was reported earlier in issue #184240 of the repository.
-/

namespace OMA.S_oeis_a333905_c2

/-- The decimal concatenation of `x` and `y`, for `y` positive. -/
def joinDecimal (x y : ℕ) : ℕ := x * 10^(Nat.log 10 y) * 10 + y

/-- `y` may follow the (reversed) history `h`. -/
def eligible (h : List ℕ) (y : ℕ) : Bool :=
  decide (0 < y) && !(h.contains y) &&
    match h with
    | b::a::_ => decide (a ∣ joinDecimal b y)
    | _ => true

noncomputable def leastNext (h : List ℕ) : ℕ := sInf {y : ℕ | eligible h y = true}

/-- The first `n` terms, latest first. -/
noncomputable def history : ℕ → List ℕ
  | 0 => []
  | n+1 => leastNext (history n) :: history n

/-- A333905(n) for `n ≥ 1`, and `0` at `n = 0`. -/
noncomputable def seqA (n : ℕ) : ℤ := ((history n).headD 0 : ℤ)

noncomputable def lag (d n : ℕ) : ℤ := if d ≤ n then seqA (n-d) else 0

/-- The coefficients of `x*(1 + 2*x + x^2 - x^4 - 2*x^5 - 4*x^7)`. -/
def numerator (n : ℕ) : ℤ :=
  if n=1 then 1 else if n=2 then 2 else if n=3 then 1 else if n=5 then -1
  else if n=6 then -2 else if n=8 then -4 else 0

theorem main :
    (∀ n : ℕ, lag 0 n - 2*lag 2 n = numerator n) ∧
    (seqA 7 = 2*seqA 5 ∧ ∀ n : ℕ, 8 < n → seqA n = 2*seqA (n-2)) ∧
    (∀ k : ℕ, seqA (2*k+7) = 10*(2:ℤ)^k ∧
      seqA (2*k+8) = 8*(2:ℤ)^k) := by
  sorry

end OMA.S_oeis_a333905_c2
