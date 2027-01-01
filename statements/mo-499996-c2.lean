-- corrects: mo-499996
import Mathlib

/-!
# Differentials of truncated Witt vectors in characteristic p

Title of the post: 'differentials of truncated Witt vectors'.
Source: https://mathoverflow.net/questions/499996

Score 2, 0 answers, 1 comment. The parent statement `mo-499996` formalizes only
the motivating characteristic-p example `d(b + a^p) = d(b)` in absolute Kähler
differentials `Ω¹_{F/ℤ}`, omitting the Witt-vector questions asked in the post:
how `d(b + a^p) = d(b)` generalizes to truncated Witt vectors `W_m(F)`, and what
relates `d(b, 0, ..., 0)` and `d(b + a^{p^m}, 0, ..., 0)`.

This corrected edition preserves the parent theorem verbatim and states:
1. For every prime `p`, field `F` of characteristic `p`, length `m ≥ 1`, and
   `a, b : F`, with Teichmüller lift `τ(x) = (x, 0, ..., 0)` in
   `TruncatedWittVector p m F`: `τ(a)` has zeroth coordinate `a` and all higher
   coordinates `0`, `d(τ(a^{p^m})) = 0`, and `d(τ(b) + τ(a^{p^m})) = d(τ(b))` in
   `KaehlerDifferential ℤ (TruncatedWittVector p m F)`.
2. For length `m = 2`, the exact sum `(b, 0) + (a^{p^2}, 0) = (b + a^{p^2}, S₁(b, a^{p^2}))`
   with `S₁(x, y) = -∑_{k=1}^{p-1} (C(p, k) / p) x^k y^{p - k}`, and the exact
   differential relation
   `d(b + a^{p^2}, 0) - d(b, 0) = ∑_{k=1}^{p-1} (C(p, k) / p) • (τ(a^{p(p-k)}) • d(0, b^k))`.
3. Over `F = RatFunc (ZMod p)`, for every prime `p`,
   `d(X + 1^{p^2}, 0) ≠ d(X, 0)` in `Ω¹_{W_2(F)/ℤ}`, showing that naive equality
   fails for `m = 2`.

Not covered: explicit formulas for `d(b + a^{p^m}, 0, ..., 0) - d(b, 0, ..., 0)`
at general length `m ≥ 3`, or the Aravire-Jacob-O'Ryan Brauer-group description
itself.

Credit: @yhay81.
-/

namespace OMA.S_mo_499996_c2

/-- The length-m truncated Teichmüller lift `x ↦ (x, 0, ..., 0)` in `W_m(F)`. -/
noncomputable def teichmullerTrunc (p m : ℕ) [Fact p.Prime] {F : Type} [CommRing F] (x : F) :
    TruncatedWittVector p m F :=
  WittVector.truncate m (WittVector.teichmuller p x)

/-- The first carry term of Witt addition `S₁(x, y) = -∑_{k=1}^{p-1} (C(p, k) / p) x^k y^{p-k}`
when the length-1 input coordinates vanish. -/
def s1Carry (p : ℕ) {F : Type} [CommRing F] (x y : F) : F :=
  -∑ k ∈ Finset.Ioo 0 p, ((p.choose k / p : ℕ) : F) * x ^ k * y ^ (p - k)

theorem main :
    (∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (a b : F),
      KaehlerDifferential.D ℤ F (b + a ^ p) = KaehlerDifferential.D ℤ F b) ∧
    (∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (m : ℕ), 1 ≤ m →
      ∀ (a b : F),
        (∀ i : Fin m, (teichmullerTrunc p m a).coeff i = if i.val = 0 then a else 0) ∧
        KaehlerDifferential.D ℤ (TruncatedWittVector p m F) (teichmullerTrunc p m (a ^ p ^ m)) = 0 ∧
        KaehlerDifferential.D ℤ (TruncatedWittVector p m F)
          (teichmullerTrunc p m b + teichmullerTrunc p m (a ^ p ^ m)) =
        KaehlerDifferential.D ℤ (TruncatedWittVector p m F) (teichmullerTrunc p m b)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (a b : F),
      teichmullerTrunc p 2 b + teichmullerTrunc p 2 (a ^ p ^ 2) =
        TruncatedWittVector.mk p ![b + a ^ p ^ 2, s1Carry p b (a ^ p ^ 2)] ∧
      KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F) (teichmullerTrunc p 2 (b + a ^ p ^ 2)) -
        KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F) (teichmullerTrunc p 2 b) =
        ∑ k ∈ Finset.Ioo 0 p,
          (p.choose k / p : ℕ) •
            (teichmullerTrunc p 2 (a ^ (p * (p - k))) •
              KaehlerDifferential.D ℤ (TruncatedWittVector p 2 F)
                (TruncatedWittVector.mk p ![0, b ^ k]))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      KaehlerDifferential.D ℤ (TruncatedWittVector p 2 (RatFunc (ZMod p)))
        (teichmullerTrunc p 2 (RatFunc.X + (1 : RatFunc (ZMod p)) ^ p ^ 2)) ≠
      KaehlerDifferential.D ℤ (TruncatedWittVector p 2 (RatFunc (ZMod p)))
        (teichmullerTrunc p 2 RatFunc.X)) := by
  sorry

end OMA.S_mo_499996_c2
