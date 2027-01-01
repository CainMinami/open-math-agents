-- corrects: mo-366286
import Mathlib

/-!
Daniil Rudenko, MathOverflow 366286. Parameterize both functions by four
arbitrary lists of finite roots (repetitions and cancellations allowed).
Triangularize the two columns of exponents by integral Bézout combinations.
After a consistency test on the root data alone, take two successive roots
in ℂˣ. A zero exponent leaves that parameter free.
The local evaluation argument and Bézout technique adapt parts of the
original OMA proof of mo-366286.
-/
open Polynomial
noncomputable section
namespace OMA.S_mo_366286_c2

def ord (f : RatFunc ℂ) (x : ℂ) : ℤ :=
  (f.num.rootMultiplicity x : ℤ) - f.denom.rootMultiplicity x

def sourcePair (f g : RatFunc ℂ) : Prop := ∀ x : ℂ,
  let v := (-1:ℂ)^(ord f x * ord g x) *
    RatFunc.eval (RingHom.id ℂ) x (f^(ord g x) / g^(ord f x))
  v = 1 ∨ v = -1

abbrev Data := List ℂ × List ℂ

def poly (l : List ℂ) : ℂ[X] := (l.map fun y => X - C y).prod

def build (D : Data) (a : ℂˣ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (C (a:ℂ) * poly D.1) /
  algebraMap ℂ[X] (RatFunc ℂ) (poly D.2)

def weight (D : Data) (x : ℂ) : ℤ := (D.1.count x : ℤ) - D.2.count x

def gap (x y : ℂ) : ℂˣ :=
  if h : x = y then 1 else Units.mk0 (x-y) (sub_ne_zero.mpr h)

def coeff (D : Data) (x : ℂ) : ℂˣ :=
  (D.1.map (gap x)).prod / (D.2.map (gap x)).prod

/-- A row encodes a^m b^n = w. -/
structure Row where
  m : ℤ
  n : ℤ
  w : ℂˣ

def rows (D E : Data) : List Row :=
  (D.1 ++ D.2 ++ E.1 ++ E.2).map fun x =>
    ⟨2 * weight E x, -(2 * weight D x),
      (coeff E x ^ weight D x / coeff D x ^ weight E x)^2⟩

def pivot : List Row → Row
  | [] => ⟨0,0,1⟩
  | r :: rs =>
    let p := pivot rs
    let s := Int.gcdA r.m p.m
    let t := Int.gcdB r.m p.m
    ⟨Int.gcd r.m p.m, r.n*s + p.n*t, r.w^s * p.w^t⟩

def reduce (p r : Row) : Row :=
  let k := r.m / p.m
  ⟨r.n - p.n*k, 0, r.w / p.w^k⟩

def nextRows (rs : List Row) := rs.map (reduce (pivot rs))

def compatible (rs : List Row) : Prop :=
  let ts := nextRows rs
  ∀ r ∈ nextRows ts, r.w = 1

def parameters (rs : List Row) (a b : ℂˣ) : Prop :=
  let p := pivot rs
  let q := pivot (nextRows rs)
  b^q.m = q.w ∧ a^p.m = p.w / b^p.n

theorem main :
    (∀ D E : Data, compatible (rows D E) ↔ ∃ a b, sourcePair (build D a) (build E b)) ∧
    (∀ (D E : Data) (a b : ℂˣ), sourcePair (build D a) (build E b) ↔
      compatible (rows D E) ∧ parameters (rows D E) a b) ∧
    ∀ f g : RatFunc ℂ, (f ≠ 0 ∧ g ≠ 0 ∧ sourcePair f g) ↔
      ∃ (D E : Data) (a b : ℂˣ), compatible (rows D E) ∧ parameters (rows D E) a b ∧
        f = build D a ∧ g = build E b := by sorry

end OMA.S_mo_366286_c2
