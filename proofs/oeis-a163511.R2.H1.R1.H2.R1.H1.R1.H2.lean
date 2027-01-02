import OMAReductions.R_oeis_a163511_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Parts of this file are adapted from the merged proof of oeis-a163511.R1.H4.R1.H1.R1.H2.R1.H1
-- by @jdehorty: https://github.com/lefttosolve2/open-math-agents/pull/405644

-- Parts of this file are adapted from proofs/OeisA231577.conjecture.R1.H1.R1.H2.R1.H2.lean
-- by @KoaOkano: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA231577.conjecture.R1.H1.R1.H2.R1.H2.lean
-- (the elliptic curve verifier below; that file's own notice follows unchanged)

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/

namespace Hex.ECPP



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  letI : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end Hex.ECPP

namespace JacECPP

open WeierstrassCurve Hex.ECPP

/-- Jacobian doubling on `y^2 = x^3 + a x + b` modulo `n`; no division. -/
def jdbl (n a X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let YY := Y*Y % n
  let S := X*(4*YY) % n
  let ZZ := Z*Z % n
  let M := (3*(X*X % n) + a*(ZZ*ZZ % n)) % n
  let X3 := (M*M + 2*(n - S)) % n
  (X3, (M*(S + n - X3) + 8*(n - YY*YY % n)) % n, Y*(2*Z) % n)

/-- Mixed addition of the Jacobian point `(X, Y, Z)` and the affine point `(x, y)`. -/
def jadd (n x y X Y Z : ℕ) : ℕ × ℕ × ℕ :=
  let ZZ := Z*Z % n
  let H := x*ZZ % n + (n - X)
  let r := (y*Z % n)*ZZ % n + (n - Y)
  let HH := H*H % n
  let HHH := H*HH % n
  let V := X*HH % n
  let X3 := (r*r + (n - HHH) + 2*(n - V)) % n
  (X3, (r*(V + n - X3) + (n - Y*HHH % n)) % n, Z*H % n)

/-- One binary digit of the scalar: double, then add the base point if the digit is set. -/
def jstep (n a x y q k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let d := jdbl n a s.1 s.2.1 s.2.2
  cond (q.testBit k) (jadd n x y d.1 d.2.1 d.2.2) d

/-- Process the digits `k-1, ..., 0` of `q`. Stops early when the third coordinate vanishes. -/
def lad (n a x y q : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | k+1, s =>
    let t := jstep n a x y q k s
    cond (Nat.beq t.2.2 0) t (lad n a x y q k t)

section field

variable {p n a b : ℕ} [Fact p.Prime]

theorem cast_n (hp : p ∣ n) : ((n : ℕ) : ZMod p) = 0 :=
  (ZMod.natCast_eq_zero_iff n p).mpr hp

theorem cast_nsub (hp : p ∣ n) {t : ℕ} (h : t ≤ n) : (((n - t : ℕ)) : ZMod p) = -(t : ZMod p) := by
  rw [Nat.cast_sub h, cast_n hp, zero_sub]

theorem cast_addnsub (hp : p ∣ n) {t : ℕ} (u : ℕ) (h : t ≤ n) :
    (((u + n - t : ℕ)) : ZMod p) = (u : ZMod p) - t := by
  rw [Nat.cast_sub (by omega), Nat.cast_add, cast_n hp, add_zero]

/-- The Jacobian triple `s` represents the affine point `V` over `ZMod p`; coordinates are reduced. -/
def Inv (p n a b : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point) : Prop :=
  s.1 < n ∧ s.2.1 < n ∧
  ∃ (x y : ZMod p) (h : (shortCurve p a b).toAffine.Nonsingular x y),
    V = .some _ _ h ∧ (s.2.2 : ZMod p) ≠ 0 ∧
      (s.1 : ZMod p) = x * (s.2.2 : ZMod p)^2 ∧ (s.2.1 : ZMod p) = y * (s.2.2 : ZMod p)^3

theorem jdbl_Z (hp : p ∣ n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.2 : ZMod p) = 2 * (Y : ZMod p) * Z := by
  simp only [jdbl, cast_mod hp, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem jdbl_X (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1]
  ring

theorem jdbl_Y (hp : p ∣ n) (hn : 0 < n) (X Y Z : ℕ) :
    ((jdbl n a X Y Z).2.1 : ZMod p) =
      (3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4) *
        (4 * X * (Y : ZMod p)^2 - ((3 * (X : ZMod p)^2 + a * (Z : ZMod p)^4)^2 - 8 * X * (Y : ZMod p)^2))
        - 8 * (Y : ZMod p)^4 := by
  have h1 : X * (4 * (Y * Y % n)) % n ≤ n := (Nat.mod_lt _ hn).le
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jdbl, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp h1,
    cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem two_ne (hp3 : 3 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

theorem jdbl_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hz : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jdbl n a X Y Z) (V + V) := by
  obtain ⟨-, -, x, y, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY
  have h2 := two_ne (p := p) hp3
  rw [jdbl_Z hp] at hz
  have hYne : (Y : ZMod p) ≠ 0 := by
    intro h0; apply hz; rw [h0]; ring
  have hy : y ≠ 0 := by
    intro h0; apply hYne; rw [hY, h0]; ring
  have hneg : y ≠ (shortCurve p a b).toAffine.negY x y := by
    intro e
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero] at e
    have : (2 : ZMod p) * y = 0 := by linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h2 h
    · exact hy h
  have hxy' : ¬(x = x ∧ y = (shortCurve p a b).toAffine.negY x y) := fun e => hneg e.2
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x x y y := ⟨_, rfl⟩
  have hℓ : ℓ * (2 * y) = 3 * x^2 + a := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hneg]
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    have hd : y - -y = 2 * y := by ring
    rw [hd, div_mul_cancel₀ _ (mul_ne_zero h2 hy)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hxy hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jdbl_Z hp]; exact hz
  · rw [jdbl_X hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^8) * (3 * x^2 + a + 2 * y * ℓ)) * hℓ
  · rw [jdbl_Y hp hn, jdbl_Z hp, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^12) *
      (12 * x * y^2 - (3 * x^2 + a)^2 - (3 * x^2 + a) * (2 * y * ℓ) - (2 * y * ℓ)^2)) * hℓ

theorem jdbl_X_lt (hn : 0 < n) (X Y Z : ℕ) : (jdbl n a X Y Z).1 < n := Nat.mod_lt _ hn

theorem jadd_Z (hp : p ∣ n) (x y : ℕ) {X : ℕ} (Y Z : ℕ) (hX : X ≤ n) :
    ((jadd n x y X Y Z).2.2 : ZMod p) = (Z : ZMod p) * ((x : ZMod p) * (Z : ZMod p)^2 - X) := by
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, cast_nsub hp hX]
  ring

theorem jadd_X (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
        - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _)]
  ring

theorem jadd_Y (hp : p ∣ n) (hn : 0 < n) (x y : ℕ) {X Y : ℕ} (Z : ℕ) (hX : X ≤ n) (hY : Y ≤ n) :
    ((jadd n x y X Y Z).2.1 : ZMod p) =
      ((y : ZMod p) * (Z : ZMod p)^3 - Y) *
        (X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2 -
          (((y : ZMod p) * (Z : ZMod p)^3 - Y)^2 - ((x : ZMod p) * (Z : ZMod p)^2 - X)^3
            - 2 * X * ((x : ZMod p) * (Z : ZMod p)^2 - X)^2))
        - Y * ((x : ZMod p) * (Z : ZMod p)^2 - X)^3 := by
  have h2 : ∀ t : ℕ, t % n ≤ n := fun t => (Nat.mod_lt _ hn).le
  simp only [jadd, cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_nsub hp hX,
    cast_nsub hp hY, cast_nsub hp (h2 _), cast_addnsub hp _ (h2 _)]
  ring

theorem jadd_inv (hp : p ∣ n) (hn : 0 < n) {x y X Y Z : ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b (X, Y, Z) V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jadd n x y X Y Z).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jadd n x y X Y Z) (V + .some _ _ hW) := by
  obtain ⟨hXn, hYn, x₁, y₁, hxy, rfl, hZ, hX, hY⟩ := h
  simp only at hZ hX hY hXn hYn
  rw [jadd_Z hp x y Y Z hXn.le] at hz
  have hne : x₁ ≠ (x : ZMod p) := by
    intro e
    apply hz
    rw [hX, e]; ring
  have hxy' : ¬(x₁ = (x : ZMod p) ∧ y₁ = (shortCurve p a b).toAffine.negY x y) := fun e => hne e.1
  obtain ⟨ℓ, hdef⟩ : ∃ ℓ, ℓ = (shortCurve p a b).toAffine.slope x₁ x y₁ y := ⟨_, rfl⟩
  have hℓ : ℓ * (x₁ - x) = y₁ - y := by
    rw [hdef, WeierstrassCurve.Affine.slope, if_neg hne, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  refine ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, _, _,
    (shortCurve p a b).toAffine.nonsingular_add hxy hW hxy',
    WeierstrassCurve.Affine.Point.add_some hxy', ?_, ?_, ?_⟩
  · rw [jadd_Z hp x y Y Z hXn.le]; exact hz
  · rw [jadd_X hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addX, shortCurve, zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^6) * ((y₁ - y) + ℓ * (x₁ - x))) * hℓ
  · rw [jadd_Y hp hn x y Z hXn.le hYn.le, jadd_Z hp x y Y Z hXn.le, ← hdef]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortCurve,
      zero_mul, sub_zero, add_zero]
    rw [hX, hY]
    linear_combination (-((Z : ZMod p)^9) *
      ((y₁ - y)^2 + (y₁ - y) * (ℓ * (x₁ - x)) + (ℓ * (x₁ - x))^2 - 3 * x₁ * (x₁ - x)^2
        + (x₁ - x)^3)) * hℓ

theorem jstep_inv (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    {V : (shortCurve p a b).toAffine.Point} (h : Inv p n a b s V)
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (hz : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0) :
    Inv p n a b (jstep n a x y q k s)
      (V + V + (if q.testBit k then .some _ _ hW else 0)) := by
  obtain ⟨X, Y, Z⟩ := s
  unfold jstep at hz ⊢
  cases hb : q.testBit k
  · simp only [hb, cond_false, Bool.false_eq_true, if_false, add_zero] at hz ⊢
    exact jdbl_inv hp hn hp3 h hz
  · simp only [hb, cond_true, if_true] at hz ⊢
    have hd : ((jdbl n a X Y Z).2.2 : ZMod p) ≠ 0 := by
      intro h0
      apply hz
      rw [jadd_Z hp x y _ _ (jdbl_X_lt hn X Y Z).le, h0, zero_mul]
    exact jadd_inv hp hn (jdbl_inv hp hn hp3 h hd) hW hz

theorem jstep_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q k : ℕ} {s : ℕ × ℕ × ℕ}
    (h0 : (s.2.2 : ZMod p) = 0) : ((jstep n a x y q k s).2.2 : ZMod p) = 0 := by
  have hd : ((jdbl n a s.1 s.2.1 s.2.2).2.2 : ZMod p) = 0 := by
    rw [jdbl_Z hp, h0, mul_zero]
  unfold jstep
  cases hb : q.testBit k
  · simpa only [hb, cond_false] using hd
  · simp only [hb, cond_true]
    rw [jadd_Z hp x y _ _ (jdbl_X_lt hn _ _ _).le, hd, zero_mul]

theorem lad_Z0 (hp : p ∣ n) (hn : 0 < n) {x y q : ℕ} :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ), (s.2.2 : ZMod p) = 0 →
      ((lad n a x y q k s).2.2 : ZMod p) = 0
  | 0, s, h0 => by simpa only [lad] using h0
  | k+1, s, h0 => by
    have ht := jstep_Z0 (a := a) (x := x) (y := y) (q := q) (k := k) hp hn h0
    unfold lad
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false]
      exact lad_Z0 hp hn k _ ht
    · simpa only [hb, cond_true] using ht

theorem lad_rep (hp : p ∣ n) (hn : 0 < n) (hp3 : 3 < p) {x y q : ℕ}
    (hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p)) :
    ∀ (k : ℕ) (s : ℕ × ℕ × ℕ) (V : (shortCurve p a b).toAffine.Point),
      Inv p n a b s V → ((lad n a x y q k s).2.2 : ZMod p) ≠ 0 →
      Inv p n a b (lad n a x y q k s)
        ((2^k) • V + (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point))
  | 0, s, V, h, _ => by
    simpa only [lad, pow_zero, one_nsmul, Nat.mod_one, zero_nsmul, add_zero] using h
  | k+1, s, V, h, hz => by
    unfold lad at hz ⊢
    cases hb : Nat.beq (jstep n a x y q k s).2.2 0
    · simp only [hb, cond_false] at hz ⊢
      have ht : ((jstep n a x y q k s).2.2 : ZMod p) ≠ 0 := fun h0 => hz (lad_Z0 hp hn k _ h0)
      have hstep := jstep_inv hp hn hp3 h hW ht
      have hrec := lad_rep hp hn hp3 hW k _ _ hstep hz
      have hscalar : (2^k) • (V + V + (if q.testBit k then
            (.some _ _ hW : (shortCurve p a b).toAffine.Point) else 0)) +
          (q % 2^k) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) =
          (2^(k+1)) • V + (q % 2^(k+1)) • (.some _ _ hW : (shortCurve p a b).toAffine.Point) := by
        rw [bit_mod_succ]
        cases hbit : q.testBit k
        · simp [pow_succ, mul_nsmul, nsmul_add, two_nsmul]
        · simp [pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
          abel
      rw [← hscalar]
      exact hrec
    · simp only [hb, cond_true] at hz
      exact absurd (by rw [Nat.eq_of_beq_eq_true hb, Nat.cast_zero]) hz

end field

/-- One ECPP link: `(x, y)` lies on `y^2 = x^3 + a x + b` modulo `n` (with `b` recovered from the
point), the curve is nonsingular, and `(q - 1) • (x, y) = -(x, y)` modulo every prime factor of `n`. -/
def jcheck (n a x y q : ℕ) : Bool :=
  let b := (y*y + (n - (x*x*x + a*x) % n)) % n
  let s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1)
  let ZZ := s.2.2*s.2.2 % n
  decide (3 < n) && (n % 6 == 1 || n % 6 == 5) && decide (x < n) && decide (y < n) &&
  decide (2 < q) &&
  (Nat.gcd ((4*a*a*a + 27*b*b) % n) n == 1) && decide (4*n < (q-1)*(q-1)) &&
  (Nat.gcd s.2.2 n == 1) && ((x*ZZ + (n - s.1)) % n == 0) &&
  (Nat.gcd ((y*s.2.2 % n)*ZZ + (n - s.2.1)) n == 1)

theorem cast_ne_zero_of_gcd {p n t : ℕ} (hpp : p.Prime) (hp : p ∣ n) (h : Nat.gcd t n = 1) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ t := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.dvd_gcd hd hp
  rw [h] at this
  exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

theorem log2_split {e : ℕ} (he : e ≠ 0) : 2 ^ Nat.log2 e + e % 2 ^ Nat.log2 e = e := by
  have h1 := Nat.log2_self_le he
  have h2 := Nat.lt_log2_self (n := e)
  have h3 : e - 2 ^ Nat.log2 e < 2 ^ Nat.log2 e := by
    rw [pow_succ] at h2; omega
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h3]
  omega

theorem jsound (n a x y q : ℕ) (hq : q.Prime) (h : jcheck n a x y q = true) : n.Prime := by
  simp only [jcheck, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hm⟩, hxn⟩, hyn⟩, hq2⟩, hdisc⟩, hsize⟩, hgZ⟩, hH⟩, hgr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  have hp : p ∣ n := Nat.minFac_dvd n
  haveI : Fact p.Prime := ⟨hpp⟩
  have hn : 0 < n := by omega
  have hp3 := prime_divisor_gt_three hpp hp hm
  set b := (y*y + (n - (x*x*x + a*x) % n)) % n with hb
  set s := lad n a x y (q-1) (Nat.log2 (q-1)) (x, y, 1) with hs
  have hbcast : (b : ZMod p) = (y : ZMod p)^2 - ((x : ZMod p)^3 + a * x) := by
    rw [hb, cast_mod hp, Nat.cast_add, cast_nsub hp (Nat.mod_lt _ hn).le, cast_mod hp]
    push_cast
    ring
  -- the curve is elliptic modulo p
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    have := cast_ne_zero_of_gcd hpp hp hdisc
    rw [cast_mod hp] at this
    intro h0
    apply this
    push_cast
    linear_combination h0
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hz' : ((16 : ℕ) : ZMod p) = 0 := by exact_mod_cast hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz'
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := hpp.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  haveI : (shortCurve p a b).toAffine.IsElliptic := by
    apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
    rw [WeierstrassCurve.Δ_of_isShortNF]
    dsimp [shortCurve]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h16) hD)
  -- the base point
  have heq : (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp [shortCurve]
    simp only [zero_mul, add_zero]
    rw [hbcast]
    ring
  have hW : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  let W : (shortCurve p a b).toAffine.Point := .some _ _ hW
  have hW0 : W ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hW
  have hinit : Inv p n a b (x, y, 1) W :=
    ⟨hxn, hyn, _, _, hW, rfl, by simp, by simp, by simp⟩
  have hZ : (s.2.2 : ZMod p) ≠ 0 := cast_ne_zero_of_gcd hpp hp hgZ
  have hrep := lad_rep hp hn hp3 hW (Nat.log2 (q-1)) _ _ hinit hZ
  have he : q - 1 ≠ 0 := by omega
  have hscal : (2 ^ Nat.log2 (q-1)) • W + ((q-1) % 2 ^ Nat.log2 (q-1)) • W = (q-1) • W := by
    rw [← add_nsmul, log2_split he]
  rw [hscal] at hrep
  obtain ⟨hXn, hYn, x₁, y₁, h₁, hV, -, hX, hY⟩ := hrep
  -- the final point has the abscissa of the base point and a different ordinate
  have hHc := congrArg (fun t : ℕ => (t : ZMod p)) hH
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at hHc
  rw [cast_nsub hp hXn.le, hX] at hHc
  have hx : x₁ = (x : ZMod p) := by
    have h0 : ((x : ZMod p) - x₁) * (s.2.2 : ZMod p)^2 = 0 := by linear_combination hHc
    rcases mul_eq_zero.mp h0 with h | h
    · exact (sub_eq_zero.mp h).symm
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hZ
  have hrc := cast_ne_zero_of_gcd hpp hp hgr
  simp only [cast_mod hp, Nat.cast_add, Nat.cast_mul] at hrc
  rw [cast_nsub hp hYn.le, hY] at hrc
  have hy : y₁ ≠ (y : ZMod p) := by
    intro e
    apply hrc
    rw [e]; ring
  have hneg : y₁ = (shortCurve p a b).toAffine.negY x y :=
    (WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.left hW.left hx).resolve_left hy
  have hsum : (q - 1) • W + W = 0 := by
    rw [hV]
    exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx hneg
  have hzero : q • W = 0 := by
    have e : q = (q - 1) + 1 := by omega
    rw [e, succ_nsmul]
    exact hsum
  have hl := prime_order_le_card hq hW0 hzero
  have hu := card_short_le p a b
  have hpn : p * p ≤ n := by
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    simpa [pow_two] using this
  have hq1 : q - 1 ≤ 2 * p := by omega
  have : (q - 1) * (q - 1) ≤ 4 * n := by
    calc (q - 1) * (q - 1) ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hq1 hq1
      _ = 4 * (p * p) := by ring
      _ ≤ 4 * n := by omega
  omega

end JacECPP

namespace PartialOrderPrime

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega


def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (pmf (Nat.size F + 1) b F N == 1) &&
  L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (pmf (Nat.size F+1) b F N == 1) &&
    L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,pmf_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end PartialOrderPrime

namespace PrefixEightPrime

def commonMultiple : ℕ := 0x165d0f09d97c66797b2ee65ba85697c957c147bb1ffb2587188c75fb2507c9d96b7212faec6f3b5816b681cea14faaac4250d4ba94fdca3ab18c11a087913d45b1793a881d539a45bad82c879279a62988fdf0be27104ce652a41fd626386decabdddee3e2a7ef2379b125b5d64ef16a3d05eb199440e45c6a12301b8e56dfb43d874c5099a53d9075e0cfb98b448755fdd3427b0d90d90a8037cb4d926f6b9b90d065524519fd92e2183a6c705d9df2e36ba01891d8fe44f5708dc2cd6a3980df0e94c66d8322083966910eb1e60209b392c15f7ba03bc0598ad68ffb87407e932c73a8229c0e1523b129751f354eaadf780d5623c3ca69e356a0925b946a536a64cffb9ce71fb785af3334a844aee3f7c1306e21316fe962b354fafe86e39a5c9b27a4c811fd3fddfd6f703e16c73223c6b5e3f43aa3fd26cdc0534bf46aca1b6f8e659e457e66c37c5245034c69e509507d7168063fbf2cb3091ac90a7c74661ea8d9f49fd228d8dc88445f8aa6d4b505af713ace13c4cfdd0533fb005f13148b59700f13f570bdfe78e496e8caa03b53292ff8589c6d8670e28c420798854213615df32aba31783d10cd4e2054bd17f9a95c2ac4bbf65692abd5eb562a5a81694674e54f7b3dcd01bd3df1e1c54aa808a49ea0ee522cfb78f6b262f5c1b94302b6caf1f2b911be89b7d00da43a762844663b6547d9c9586e8ae79974eb4f79194c0c37dc94a4d6533fa27aaf0ae98b3e8bb5191845f9ea69f83c6216da552a78db869361b9fbb53ec11b7fe877f429d40a2c62f38f54464813fb861b5aa09e21103246eb505234329913dda252359d9f860fd58f58ea01e70acd5a6d173a763ca5a16c81d2c6e2e47f87a65b80c2729789dd259232b7d8bc971225092299d3b44ab98c69bae3e935c2492e1de0ddcf3f08d1dd14245f4db2d9e27e2184fa4df678cbcf56645d26a1a53d6760ce15d7b02a6c43b1019d2b2baff58d63b4d80716ae9224f2b209aace10f67b1d050c42cbbb3444934238e2d8abcdcaa20bf37598cb77b87f4b000064c8798d18e4b6d5c631ca8e6577723e89092d195c446efbf6399aee2a24cfc836fde8422c45549eb9edb8eeec75fabbf5321c69aec8cf157a8a7609665d82dc7b9c862ff27550e8108385eeb31d4028a3cf05f78d451b4f4b84039fba30b15604bf47191e31bd9263ad1de73f8317c8d6e4ccf3708ad11038b2000018bdc00bd2743113a3f4477e80024b3c3042b564d72fc229ae5ff9afb0abc21e14584e625002bad5a4d2240fe3393fd23556a0eb55a87763ac93217c0c54bac7f9830fc35551eebf5aa2dbbe59fa1b8b56bda24a5af2f833baa0a7aff6fe1e93a2e267e1d290bf13301e71987c5a058cdc1dacb090b37f11220904a0203d872850c2864bc76404367a0134c65cd4ee53d090bda07df56e53e928fb852610bdde1059001453030939011a0cc990bacf7d24a71b331add2dbeec79fe9e39860692f406911a603295ee5699ace033eb4112adf0f7ec0e12ac87b17650a2f1b2384e2b292d58b5fb62951120de94174246c12d034c463a5a2da21a7f41043147d8361586c5b08b33087be85f7085c68ee17b3728c2946948508a9055d566bcfab9acec606891e28d68e6e3f6269e1347d1e5fa660d21c20cd1c8e96c65cffc63d78b1a67ccb9e2f63690f88b1ac48965d1d7ef9c96db7d829b43b8e04095e28e7c107006fa8a2fb2c7b84ae4a864f03a279318dafc58806867f50bd3ae7537c089fbc3cc0534514c4e9be348d52f2e7bc9bf67e5dc0d0ecdd3c614bae0888b8217293b72aade393f5e137c657c2fb4976ee91b1bf4d3827ea3d7562bd0a85ed82e88278124685f305f0aed9f90f999acd9cffefc6da7cc643aea515116de8de467545b5116fe01e44a0aecdb582e5dda023f33a3835b2231d020b3c21a1122cf89b359eac400e895783b0fe5c33f6667b9131dfb85ca6d0dc4540d546c76e7e37bf51f2c85fcb5f93c8af2e9322604c17a39136e614bc77464c711fe8e2a2f6fa88403205db2f155a486a3367f122ea4df43acd655a21fc0e4de5b29d1017dfee50f60407836c7c4f4c5f14bfc995fedee2d9ba4381345ebce2ae48a12f3fc97fc15eb3ccafb783e6a3214b991d5ae424c153c1d3acd332e076662f674fba972bade5ebea38ffc891d071d71aa0b9859fc4041c7573f2322c5f01ffd7b6e455934a496a4ed2af7dd1c7d12598d611ecbf547bb3ccbbff855ab96c2ae1689ef2eadd67873df9d954732c2fee2110688f7360093c3c5696b78add14f5c53f7fdbb120648fc171df693ce99b3c73f19e9933849b44a087f6129db3d543aff1af9a0c98d2c6b709e8d6acfa969faed44c6da4c131c2315c5e22af10b981e33aa96f5c2dc68bf039fffa6eb1041bb11776d1a03a61d998cd09c206859a0b445c2147a26f0358e152b2e9bb1ea3abb23a8480fbb6b1d1fc61dd1c2f52f4d2cecfc77d6c223ff6fec633cca06ed7b9fb9e3d15c4a6e50de710bb8a0319a57d98cb50c39684dad86ecbcefd71272473d806c9a400606822bd0167e455d29261275e8d9b576c1ad42c794d5b37b43b97b32bd3a5324cf5652f3f63fa8edaa7e182a8e0079621ffaffadfadfcf08b76476e4e1586f1993e56c7ac0e6203b1a496f0443726b73552ba0a6992bb05935b709cf493d824d5b23f3e90958000b5cfbe8c2b0ed99141134c53ac39783ed4d2139d0c293660102cf12858df3048f68a195cfa4768037d35fce14a2276036affd696da4d0c363cdb1d3aa8bbecc8d90fb51211f5af8667781a1d4ed0c828e3a44220a15ff16dd9703fb3ad6323f3258caafc9796914d80d8d020c535a1fb43fe847a070c6dd88bc25948221236950bb6770704c9e59121c33e6ce41c5da2a2a8eff3e5ffbc3048cae5eff1f11ab45313cf5d804030facb57624059df36c304b06fd72681ec0f1d7415ee84d78787184262cdc237ca8f49534c0bf036f29e6a3881a121dd0c140b16468e51f50fa1b8fce7812f22f94805b040f25c8482dc95fb92a43e01cfba80ac49668f9aee2414d27c1676a05a7067f1dd4d114e1b25b1dcd1e05cd968d3147731ab48dd351c9008897cd72ba506cc2789c259109ed951202f1dd490982099b954079c1f35332d8af003a941dd01c1d8afb1adf49f5e78f9c74e38c52bf247cd9c825877bcb7031c97c73a2e7c31b681dc381ebaf022d7bffe9d466366199318e40f22105afdfc031d99f45e58193ee3f9885a7a54319fdb1c39cd2c386a78790066923c704cb6596afac5b8ecacdb9dccff5e8e37d97836a536ae04c6824ac30cde8a32aa589e913ef87a3f052bc9d7a11aca8e7a8e9b6a440044f6a4c2e43fbe2b552af8a16cc0a392b24207269f49a9e602ac4693cf8b869abeaccc1577e85fc6a034710ed55de172f2fffe87042e92aebd720145bcc1f09b2145e043e6e3d1430e31020c40bb8bab7fc4e3d39ffb630d6acb110fc74a2343f00912e2c2d182e4f4f091ab26375971a7548966df7bca1da318ed9b22e1e5b52e7db7d9dd7efa53b90485df1a22e7323f612260b79069d007fa01a65fcd3e12b236812a2060bd328f2e131971212f181143a86e8cfbba000cf17ca3c39572629aaf4a87a0964703bb6827ba146220d28cf45e7f7dc2d77ad4ad6a9ba86be1d9b5feabcabf385f19a6f429c4e508134adbb4c895ddd65186bf368cf5932665dcf638c63e7d4cdfa1439d63f208c8a00c38b30c3ebcc9a2bf6eb9ab4e227e4931d652e215731f5f2400e615de0124d9915b9bd92f3eebfba3353130d5750c6797781efd5a870b051f89d3b62ad7b4c9623c7d54921f6d0ca74845816831353359f88a7b091a33a4ea6460cd369df986c40d37bc2a59ac2b045a349e4a6c664bdb5a55e90378ab20afbc97a54ef8c9555a3ee90b1e4ec8d18b5d535d773a80fa677760c7b1d38c01513de9b36339156a751a6bc12115f7f13fa4580d4cb5907fac59dea7cab27158409622d55e788c6bd0a1f1c1cbb69282f87d01959724f3b3ca524471f738aae755dc708abd8df14611377435839c1b4a0bdea93ef69d142563258e070c545f23ee04f3c854c1372a320de091c75acc3d5e5e233ce946b5765ac80fc1b741292ac0cde7a8052b8945bf8b1ebb26b21a92e27acbdce1f8c84000

def shortMultiple : ℕ := 13353756090997411579403749204440236542538872688049072000

def shortTest (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime else
    decide (p ≤ 16384) && (Nat.gcd p shortMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked :
    ((List.range 128).all fun i => shortMultiple%(i+1)==0)=true := by decide +kernel

theorem short_sound (p : ℕ) (h : shortTest p=true) : p.Prime := by
  unfold shortTest at h
  split at h
  · simpa using h
  · rename_i hlarge
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    by_contra hc
    let q := p.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
    change q^2 ≤ p at hs
    have bound : q ≤ 128 := by nlinarith [h.1]
    have hq0 := hq.pos
    have hmem : q-1 ∈ List.range 128 := List.mem_range.mpr (by omega)
    have div := List.all_eq_true.mp short_checked (q-1) hmem
    have dq : q ∣ shortMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
    have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
    exact hq.not_dvd_one (h.2 ▸ bad)

def midTest (p : ℕ) : Bool :=
  decide (p < 268435456) && (Nat.gcd p commonMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem common_checked :
    ((List.range 16384).all fun i => commonMultiple%(i+1)==0)=true := by decide +kernel

theorem mid_sound (p : ℕ) (hlarge : ¬ p ≤ 16384) (h : midTest p=true) : p.Prime := by
  simp only [midTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  by_contra hc
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  change q^2 ≤ p at hs
  have bound : q ≤ 16384 := by nlinarith [h.1]
  have hq0 := hq.pos
  have hmem : q-1 ∈ List.range 16384 := List.mem_range.mpr (by omega)
  have div := List.all_eq_true.mp common_checked (q-1) hmem
  have dq : q ∣ commonMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
  exact hq.not_dvd_one (h.2 ▸ bad)

/-- This file has no third tier: every prime above 2^28 carries its own certificate. -/
def bigTest (_p : ℕ) : Bool := false

theorem big_sound (p : ℕ) (_hlarge : ¬ p ≤ 16384) (h : bigTest p=true) : p.Prime := by
  simp [bigTest] at h

def smallTest (p : ℕ) : Bool :=
  if p ≤ 16384 then shortTest p else
    if p < 268435456 then midTest p else bigTest p

theorem small_sound (p : ℕ) (h : smallTest p=true) : p.Prime := by
  unfold smallTest at h
  split at h
  · exact short_sound _ h
  · rename_i hlarge
    split at h
    · exact mid_sound _ hlarge h
    · exact big_sound _ hlarge h

def PrimeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | x::xs => x.1.Prime ∧ PrimeFactors xs

theorem everyFactor (fs : List (ℕ × ℕ)) (h : PrimeFactors fs) : ∀ j ∈ fs, j.1.Prime := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 _ hj

def factorCheck (fs : List (ℕ × ℕ)) := fs.all (fun w => smallTest w.1)

theorem bySmallOrders (p g : ℕ) (fs : List (ℕ × ℕ))
    (h : (PartialOrderPrime.test p g fs && factorCheck fs)=true) : p.Prime := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht,hf⟩ := h
  exact PartialOrderPrime.sound ht (fun w hw => small_sound _ (List.all_eq_true.mp hf w hw))

def PrimeEntries : List ℕ → Prop
  | [] => True
  | p::ps => p.Prime ∧ PrimeEntries ps

theorem everyEntry (ps : List ℕ) (h : PrimeEntries ps) : ∀ p ∈ ps, p.Prime := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 _ hp

def certified {p : ℕ} (hp : p.Prime) : {p : ℕ // p.Prime} := ⟨p,hp⟩

theorem mapped_primes (ps : List {p : ℕ // p.Prime}) : PrimeEntries (ps.map Subtype.val) := by
  induction ps with
  | nil => trivial
  | cons p ps ih => exact ⟨p.property,ih⟩

theorem order_cert (p g : ℕ) (fs : List (ℕ × ℕ)) (ps : List {p : ℕ // p.Prime})
    (h : (PartialOrderPrime.test p g fs &&
      fs.all (fun w => smallTest w.1 || (ps.map Subtype.val).contains w.1))=true) : p.Prime := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨ht,hf⟩ := h
  apply PartialOrderPrime.sound ht
  intro w hw
  have h2 := List.all_eq_true.mp hf w hw
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h2
  rcases h2 with hs | hp
  · exact small_sound _ hs
  · exact everyEntry _ (mapped_primes ps) _ hp

/-! Primality certificates: elliptic-curve (ECPP) links and p-1 order certificates.
Every theorem is proved by `decide +kernel` alone.
In scope: JacECPP.jsound, order_cert, certified and small_sound of the ECPP verifier.
This block sits inside namespace PrefixEightPrime (or the consumer's namespace) where
order_cert and certified are defined; `end PrefixEightPrime` closes it afterwards. -/

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p1 : Nat.Prime 0x27400645c46181b :=
  order_cert _ 2 [(2,1), (5,1), (31,1), (251,1), (0x6f913,1), (0x4bdb17,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p2 : Nat.Prime 0x1076f88ba75db602ff49dd :=
  order_cert _ 2 [(2,2), (7,1), (17,1), (0x39c13,1), (0x27400645c46181b,1)] [certified p1] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p3 : Nat.Prime 0x78708be10e88d893174dc7cadd1f :=
  JacECPP.jsound _ 0x749dbc43901ad9d38036fe66f69a 0x3c8727bd1aac228bd9fceac5acdd 0x7daf0a9ca3dc2ffb665894f888d _ p2 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p4 : Nat.Prime 0x3d1c3859686bcd1e16e0708dacce2cbb2f5b4d9 :=
  order_cert _ 3 [(2,3), (23,1), (1439,1), (0x20267dd,1), (0x78708be10e88d893174dc7cadd1f,1)] [certified p3] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p5 : Nat.Prime 0x18671be8a0f2d03da7c731ed61ec65beded6639928a4035308e06d7 :=
  JacECPP.jsound _ 0x12b96860b554e4073de109c3bbfe6996d5640f0dc4d78b36a41a4a1 0x9e669ef35539b9761e8864b4ca21746154397b4635690aacf17189 0x139433649d8957d461993d9a7bb16c9fdaea4fd8808fbc2248f0b33 _ p4 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p6 : Nat.Prime 0x153720eb :=
  order_cert _ 2 [(2,1), (3,1), (937,1), (63311,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p7 : Nat.Prime 0x60d10b93ac223f8b9edf :=
  order_cert _ 5 [(2,1), (3,1), (7,1), (0x29ebdf,1), (0xa9dc87,1), (0x153720eb,1)] [certified p6] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p8 : Nat.Prime 0x2b6373332771aa26ff157a96f7 :=
  JacECPP.jsound _ 0x1d75b486dfae8376056060e563 0x1b4e178584169e65f77e01dcd2 0x1d5384c3cb0b3355aaead68c47 _ p7 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p9 : Nat.Prime 0xa5a4fe31e41e799683a606bd8d571c9d :=
  order_cert _ 2 [(2,2), (5,3), (53,1), (2417,1), (0x2b6373332771aa26ff157a96f7,1)] [certified p8] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p10 : Nat.Prime 0x5d6eceb9583208891c05d7f14f0750cdb68f :=
  order_cert _ 13 [(2,1), (3,1), (61,1), (101,1), (0xa5a4fe31e41e799683a606bd8d571c9d,1)] [certified p9] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p11 : Nat.Prime 0xb8b12208d7b2cf52ccdc4a9f56d53c108277b38f0cf46e5 :=
  order_cert _ 2 [(2,2), (0x23b25,1), (0x38b482b,1), (0x5d6eceb9583208891c05d7f14f0750cdb68f,1)] [certified p10] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p12 : Nat.Prime 0x26d74762f798ad0f20fe6daa579260b4889d21837f975a12c636f0421b3117 :=
  JacECPP.jsound _ 0x21a60cdcd0893efd4967cb57d617f027de507e44034f058ada89e14add1bdf 0x2308a1b9e07f8b68bab7d41b2b31de575bd73db99e01cff8ae1f6752bdf4a5 0x14f73d1f79f6b15fe42d14b66803d3e5a750a79fd277780c642db30f5e2ee6 _ p11 (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p13 : Nat.Prime 0x72efcc4b1d :=
  order_cert _ 23 [(2,2), (3,1), (5,1), (11,1), (13267,1), (56377,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p14 : Nat.Prime 0x21303da081dc022c2688b1 :=
  order_cert _ 13 [(2,4), (3,1), (7,1), (127,1), (293,1), (1193,1), (5449,1), (0x72efcc4b1d,1)] [certified p13] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p15 : Nat.Prime 0x49cd7c1f :=
  order_cert _ 3 [(2,1), (3,4), (89,1), (157,1), (547,1)] [] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p16 : Nat.Prime 0x43eb3d80fba70d7 :=
  order_cert _ 11 [(2,1), (11,1), (71,1), (89,1), (1777,1), (0x49cd7c1f,1)] [certified p15] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p17 : Nat.Prime 0x10116ac4b42c3f55937689 :=
  order_cert _ 3 [(2,3), (29,2), (9439,1), (0x43eb3d80fba70d7,1)] [certified p16] (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 400000000 in
private theorem p18 : Nat.Prime 0x176c1ec84d45d5a8f4d2104c9aa962f1 :=
  JacECPP.jsound _ 0xb9d7957dc22dd316d32dce926e41131 0xc57cd12a3b96c0f6f2b95de8ce6e49 0x40f9f9352f2788de97442644e6228d4 _ p17 (by decide +kernel)

-- 0x18671be8a0f2d03da7c731ed61ec65beded6639928a4035308e06d7 : Nat.Prime 0x18671be8a0f2d03da7c731ed61ec65beded6639928a4035308e06d7  proved by p5
-- 0x26d74762f798ad0f20fe6daa579260b4889d21837f975a12c636f0421b3117 : Nat.Prime 0x26d74762f798ad0f20fe6daa579260b4889d21837f975a12c636f0421b3117  proved by p12
-- 0x21303da081dc022c2688b1 : Nat.Prime 0x21303da081dc022c2688b1  proved by p14
-- 0x176c1ec84d45d5a8f4d2104c9aa962f1 : Nat.Prime 0x176c1ec84d45d5a8f4d2104c9aa962f1  proved by p18

end PrefixEightPrime

open PrefixEightPrime in
lemma ecppprime1 : Nat.Prime 160619474372352289412737508720216839225805656328990879953332340439 := p5

open PrefixEightPrime in
lemma ecppprime2 : Nat.Prime 68625988504811774259364670661552948915363901845035416371912463477873783063 := p12

open PrefixEightPrime in
lemma ecppprime3 : Nat.Prime 40122362455616221971122353 := p14

open PrefixEightPrime in
lemma ecppprime4 : Nat.Prime 31133636305610209482201109050392404721 := p18

namespace Aux

/-- Fueled binary modular exponentiation. The fuel decreases structurally, so
the kernel reduces `fpow` quickly, and fuel `e` suffices because each step
halves the exponent. -/
def fpow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k + 1, a, e, m =>
      if e = 0 then 1 % m else
        let u := fpow k a (e / 2) m
        (u * u * (if e % 2 = 0 then 1 else a)) % m

lemma fpow_spec (fuel a e m : ℕ) (h : e < 2 ^ fuel) : fpow fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this
    simp [fpow]
  | succ k ih =>
    rw [fpow]
    by_cases he : e = 0
    · subst he
      simp
    rw [if_neg he]
    have hlt : e / 2 < 2 ^ k := by
      rw [pow_succ] at h
      have : e / 2 < e := by omega
      omega
    rw [ih (e / 2) hlt]
    have hm : (if e % 2 = 0 then 1 else a) = a ^ (e % 2) := by
      by_cases hh : e % 2 = 0
      · simp [hh]
      · simp [hh, show e % 2 = 1 by omega]
    rw [hm]
    have hA : (a ^ (e / 2) % m) * (a ^ (e / 2) % m) * a ^ (e % 2)
        ≡ a ^ (e / 2) * a ^ (e / 2) * a ^ (e % 2) [MOD m] :=
      ((Nat.mod_modEq _ m).mul (Nat.mod_modEq _ m)).mul (Nat.ModEq.refl _)
    refine hA.trans ?_
    rw [← pow_add, ← pow_add, show e / 2 + e / 2 + e % 2 = e by omega]

/-- Modular exponentiation with the exponent as its own fuel. -/
def modPow (a e m : ℕ) : ℕ := fpow e a e m

lemma modPow_eq (a e m : ℕ) : modPow a e m = a ^ e % m :=
  fpow_spec e a e m (Nat.lt_two_pow_self)

/-- The residue value on the right of the congruence. -/
def cval (p r : ℕ) : ℕ := if r = 0 then 2 ^ (p - 1) else 3 * 2 ^ (r - 1) - 1

/-- The single-prime test at the residue `r`. -/
def testQ (p q r : ℕ) : Bool :=
  let c := cval p r % q
  decide (c ≠ 0) && decide (modPow c ((q - 1) / p) q ≠ 1)

/-- The covering test for a list of primes. -/
def coverTest (p : ℕ) (Q : List ℕ) : Bool :=
  (List.range p).all (fun r => Q.any (fun q => testQ p q r))

lemma testQ_spec {p q r : ℕ} (h : testQ p q r = true) :
    cval p r % q ≠ 0 ∧ modPow (cval p r % q) ((q - 1) / p) q ≠ 1 := by
  simp only [testQ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

lemma coverTest_spec {p : ℕ} {Q : List ℕ} {r : ℕ} (h : coverTest p Q = true) (hr : r < p) :
    ∃ q ∈ Q, cval p r % q ≠ 0 ∧ modPow (cval p r % q) ((q - 1) / p) q ≠ 1 := by
  unfold coverTest at h
  have h1 := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  rw [List.any_eq_true] at h1
  obtain ⟨q, hq, ht⟩ := h1
  exact ⟨q, hq, testQ_spec ht⟩

/-- No `u` has `u^p ≡ c_r (mod 2^p - 1)` when `c_r` is not a `p`-th power
modulo a prime factor `q` of `2^p - 1`. -/
lemma no_root {p q u r : ℕ} (hp0 : 0 < p) (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1)
    (hpe : p * ((q - 1) / p) = q - 1)
    (hc1 : cval p r % q ≠ 0)
    (hc2 : modPow (cval p r % q) ((q - 1) / p) q ≠ 1)
    (hcong : u ^ p % (2 ^ p - 1) = cval p r % (2 ^ p - 1)) : False := by
  have hq1 : 1 < q := by have := hq.two_le; omega
  set e := (q - 1) / p with he
  have hmq : u ^ p % q = cval p r % q := by
    have h1 : u ^ p ≡ cval p r [MOD (2 ^ p - 1)] := hcong
    exact h1.of_dvd hdvd
  by_cases hqu : q ∣ u
  · have h0 : u ^ p % q = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow hqu (by omega))
    exact hc1 (hmq ▸ h0)
  · haveI : Fact q.Prime := ⟨hq⟩
    have hmod : (u : ZMod q) ^ (q - 1) = 1 := by
      refine ZMod.pow_card_sub_one_eq_one ?_
      intro hu
      exact hqu ((ZMod.natCast_eq_zero_iff u q).mp hu)
    have hfer : u ^ (q - 1) % q = 1 % q :=
      (ZMod.natCast_eq_natCast_iff (u ^ (q - 1)) 1 q).mp (by simpa using hmod)
    have hmq' : u ^ p ≡ cval p r [MOD q] := hmq
    have hpeq : (u ^ p) ^ e % q = (cval p r) ^ e % q := hmq'.pow e
    have hpow : (u ^ p) ^ e = u ^ (q - 1) := by
      rw [← pow_mul, show p * e = q - 1 from hpe]
    rw [hpow] at hpeq
    have hone : (cval p r) ^ e % q = 1 % q := by rw [← hpeq, hfer]
    have hrhs : (cval p r % q) ^ e % q = (cval p r) ^ e % q :=
      (Nat.mod_modEq (cval p r) q).pow e
    have hmod1 : modPow (cval p r % q) e q = 1 := by
      rw [modPow_eq, hrhs, hone, Nat.mod_eq_of_lt hq1]
    exact hc2 hmod1

/-- A prime dividing a product of primes occurs in the list. -/
lemma prime_mem_of_dvd_prod {r : ℕ} {L : List ℕ} (hr : r.Prime)
    (hpr : ∀ a ∈ L, a.Prime) (h : r ∣ L.prod) : r ∈ L := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide : 0 < 1) h) (by have := hr.two_le; omega)
  | cons a l ih =>
    rw [List.prod_cons] at h
    rcases hr.dvd_mul.mp h with ha | hl
    · have hap : a.Prime := hpr a (List.mem_cons_self ..)
      have he : r = a := (Nat.prime_dvd_prime_iff_eq hr hap).mp ha
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx)) hl)

/-- The Lucas primality test in the form used by the generated certificates. -/
lemma prime_of_lucas (q a : ℕ) (hq2 : 2 ≤ q)
    (h1 : modPow a (q - 1) q = 1 % q)
    (rs : List ℕ) (hprod : q - 1 = rs.prod)
    (hpr : ∀ r ∈ rs, r.Prime)
    (h2 : ∀ r ∈ rs, modPow a ((q - 1) / r) q ≠ 1 % q) : q.Prime := by
  haveI : NeZero q := ⟨by omega⟩
  apply lucas_primality q (a : ZMod q)
  · have h1' : a ^ (q - 1) ≡ 1 [MOD q] := by rw [modPow_eq] at h1; exact h1
    rw [← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff (a ^ (q - 1)) 1 q).mpr h1'
  · intro r hr hd
    have hmem : r ∈ rs := by
      apply prime_mem_of_dvd_prod hr hpr
      rw [← hprod]; exact hd
    intro heq
    apply h2 r hmem
    rw [modPow_eq]
    exact (ZMod.natCast_eq_natCast_iff (a ^ ((q - 1) / r)) 1 q).mp (by simpa using heq)

end Aux

namespace Aux

lemma prime_1021 : Nat.Prime 1021 := by
  refine Aux.prime_of_lucas 1021 10 (by norm_num) (by decide +kernel) [2, 2, 3, 5, 17] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1103 : Nat.Prime 1103 := by
  refine Aux.prime_of_lucas 1103 5 (by norm_num) (by decide +kernel) [2, 19, 29] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1171 : Nat.Prime 1171 := by
  refine Aux.prime_of_lucas 1171 2 (by norm_num) (by decide +kernel) [2, 3, 3, 5, 13] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1193 : Nat.Prime 1193 := by
  refine Aux.prime_of_lucas 1193 3 (by norm_num) (by decide +kernel) [2, 2, 2, 149] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1201 : Nat.Prime 1201 := by
  refine Aux.prime_of_lucas 1201 11 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 3, 5, 5] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1289 : Nat.Prime 1289 := by
  refine Aux.prime_of_lucas 1289 6 (by norm_num) (by decide +kernel) [2, 2, 2, 7, 23] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1579 : Nat.Prime 1579 := by
  refine Aux.prime_of_lucas 1579 3 (by norm_num) (by decide +kernel) [2, 3, 263] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_2399 : Nat.Prime 2399 := by
  refine Aux.prime_of_lucas 2399 11 (by norm_num) (by decide +kernel) [2, 11, 109] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_2633 : Nat.Prime 2633 := by
  refine Aux.prime_of_lucas 2633 3 (by norm_num) (by decide +kernel) [2, 2, 2, 7, 47] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_2729 : Nat.Prime 2729 := by
  refine Aux.prime_of_lucas 2729 3 (by norm_num) (by decide +kernel) [2, 2, 2, 11, 31] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3163 : Nat.Prime 3163 := by
  refine Aux.prime_of_lucas 3163 3 (by norm_num) (by decide +kernel) [2, 3, 17, 31] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3307 : Nat.Prime 3307 := by
  refine Aux.prime_of_lucas 3307 2 (by norm_num) (by decide +kernel) [2, 3, 19, 29] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3361 : Nat.Prime 3361 := by
  refine Aux.prime_of_lucas 3361 22 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 2, 3, 5, 7] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3407 : Nat.Prime 3407 := by
  refine Aux.prime_of_lucas 3407 5 (by norm_num) (by decide +kernel) [2, 13, 131] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3469 : Nat.Prime 3469 := by
  refine Aux.prime_of_lucas 3469 2 (by norm_num) (by decide +kernel) [2, 2, 3, 17, 17] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3911 : Nat.Prime 3911 := by
  refine Aux.prime_of_lucas 3911 13 (by norm_num) (by decide +kernel) [2, 5, 17, 23] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_4523 : Nat.Prime 4523 := by
  refine Aux.prime_of_lucas 4523 5 (by norm_num) (by decide +kernel) [2, 7, 17, 19] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_4663 : Nat.Prime 4663 := by
  refine Aux.prime_of_lucas 4663 3 (by norm_num) (by decide +kernel) [2, 3, 3, 7, 37] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_4799 : Nat.Prime 4799 := by
  refine Aux.prime_of_lucas 4799 7 (by norm_num) (by decide +kernel) [2, 2399] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · norm_num
    · exact prime_2399
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · decide +kernel
    · decide +kernel
lemma prime_5333 : Nat.Prime 5333 := by
  refine Aux.prime_of_lucas 5333 2 (by norm_num) (by decide +kernel) [2, 2, 31, 43] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5347 : Nat.Prime 5347 := by
  refine Aux.prime_of_lucas 5347 3 (by norm_num) (by decide +kernel) [2, 3, 3, 3, 3, 3, 11] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5431 : Nat.Prime 5431 := by
  refine Aux.prime_of_lucas 5431 3 (by norm_num) (by decide +kernel) [2, 3, 5, 181] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5527 : Nat.Prime 5527 := by
  refine Aux.prime_of_lucas 5527 5 (by norm_num) (by decide +kernel) [2, 3, 3, 307] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5641 : Nat.Prime 5641 := by
  refine Aux.prime_of_lucas 5641 14 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 5, 47] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5653 : Nat.Prime 5653 := by
  refine Aux.prime_of_lucas 5653 5 (by norm_num) (by decide +kernel) [2, 2, 3, 3, 157] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_7349 : Nat.Prime 7349 := by
  refine Aux.prime_of_lucas 7349 2 (by norm_num) (by decide +kernel) [2, 2, 11, 167] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_7541 : Nat.Prime 7541 := by
  refine Aux.prime_of_lucas 7541 2 (by norm_num) (by decide +kernel) [2, 2, 5, 13, 29] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_11491 : Nat.Prime 11491 := by
  refine Aux.prime_of_lucas 11491 3 (by norm_num) (by decide +kernel) [2, 3, 5, 383] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_11783 : Nat.Prime 11783 := by
  refine Aux.prime_of_lucas 11783 5 (by norm_num) (by decide +kernel) [2, 43, 137] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_12011 : Nat.Prime 12011 := by
  refine Aux.prime_of_lucas 12011 2 (by norm_num) (by decide +kernel) [2, 5, 1201] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1201
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_13229 : Nat.Prime 13229 := by
  refine Aux.prime_of_lucas 13229 2 (by norm_num) (by decide +kernel) [2, 2, 3307] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3307
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_22109 : Nat.Prime 22109 := by
  refine Aux.prime_of_lucas 22109 2 (by norm_num) (by decide +kernel) [2, 2, 5527] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5527
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_29401 : Nat.Prime 29401 := by
  refine Aux.prime_of_lucas 29401 13 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 5, 5, 7, 7] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_63691 : Nat.Prime 63691 := by
  refine Aux.prime_of_lucas 63691 15 (by norm_num) (by decide +kernel) [2, 3, 5, 11, 193] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_66863 : Nat.Prime 66863 := by
  refine Aux.prime_of_lucas 66863 5 (by norm_num) (by decide +kernel) [2, 101, 331] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_67187 : Nat.Prime 67187 := by
  refine Aux.prime_of_lucas 67187 2 (by norm_num) (by decide +kernel) [2, 7, 4799] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4799
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_71593 : Nat.Prime 71593 := by
  refine Aux.prime_of_lucas 71593 5 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 19, 157] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_75913 : Nat.Prime 75913 := by
  refine Aux.prime_of_lucas 75913 5 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 3163] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3163
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_86743 : Nat.Prime 86743 := by
  refine Aux.prime_of_lucas 86743 3 (by norm_num) (by decide +kernel) [2, 3, 3, 61, 79] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_101089 : Nat.Prime 101089 := by
  refine Aux.prime_of_lucas 101089 31 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_147449 : Nat.Prime 147449 := by
  refine Aux.prime_of_lucas 147449 3 (by norm_num) (by decide +kernel) [2, 2, 2, 7, 2633] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2633
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_164963 : Nat.Prime 164963 := by
  refine Aux.prime_of_lucas 164963 2 (by norm_num) (by decide +kernel) [2, 7, 11783] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_11783
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_214499 : Nat.Prime 214499 := by
  refine Aux.prime_of_lucas 214499 2 (by norm_num) (by decide +kernel) [2, 23, 4663] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4663
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_242483 : Nat.Prime 242483 := by
  refine Aux.prime_of_lucas 242483 2 (by norm_num) (by decide +kernel) [2, 31, 3911] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_3911
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_314953 : Nat.Prime 314953 := by
  refine Aux.prime_of_lucas 314953 13 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 11, 1193] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1193
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_432589 : Nat.Prime 432589 := by
  refine Aux.prime_of_lucas 432589 2 (by norm_num) (by decide +kernel) [2, 2, 3, 13, 47, 59] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_436097 : Nat.Prime 436097 := by
  refine Aux.prime_of_lucas 436097 3 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 2, 2, 2, 3407] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3407
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_727183 : Nat.Prime 727183 := by
  refine Aux.prime_of_lucas 727183 3 (by norm_num) (by decide +kernel) [2, 3, 3, 71, 569] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_804259 : Nat.Prime 804259 := by
  refine Aux.prime_of_lucas 804259 2 (by norm_num) (by decide +kernel) [2, 3, 3, 7, 13, 491] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1394711 : Nat.Prime 1394711 := by
  refine Aux.prime_of_lucas 1394711 26 (by norm_num) (by decide +kernel) [2, 5, 211, 661] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1730357 : Nat.Prime 1730357 := by
  refine Aux.prime_of_lucas 1730357 2 (by norm_num) (by decide +kernel) [2, 2, 432589] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_432589
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_3690437 : Nat.Prime 3690437 := by
  refine Aux.prime_of_lucas 3690437 2 (by norm_num) (by decide +kernel) [2, 2, 173, 5333] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5333
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_4684123 : Nat.Prime 4684123 := by
  refine Aux.prime_of_lucas 4684123 3 (by norm_num) (by decide +kernel) [2, 3, 3, 3, 86743] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_86743
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5688127 : Nat.Prime 5688127 := by
  refine Aux.prime_of_lucas 5688127 3 (by norm_num) (by decide +kernel) [2, 3, 3, 43, 7349] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7349
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_7812551 : Nat.Prime 7812551 := by
  refine Aux.prime_of_lucas 7812551 13 (by norm_num) (by decide +kernel) [2, 5, 5, 37, 41, 103] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_17661023 : Nat.Prime 17661023 := by
  refine Aux.prime_of_lucas 17661023 5 (by norm_num) (by decide +kernel) [2, 1171, 7541] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · exact prime_1171
    · exact prime_7541
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_20407993 : Nat.Prime 20407993 := by
  refine Aux.prime_of_lucas 20407993 5 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 11, 23, 3361] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3361
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_70431197 : Nat.Prime 70431197 := by
  refine Aux.prime_of_lucas 70431197 2 (by norm_num) (by decide +kernel) [2, 2, 11, 11, 11, 13229] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_13229
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_193396319 : Nat.Prime 193396319 := by
  refine Aux.prime_of_lucas 193396319 7 (by norm_num) (by decide +kernel) [2, 17, 5688127] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_5688127
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_203459639 : Nat.Prime 203459639 := by
  refine Aux.prime_of_lucas 203459639 11 (by norm_num) (by decide +kernel) [2, 17, 19, 314953] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_314953
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_211932277 : Nat.Prime 211932277 := by
  refine Aux.prime_of_lucas 211932277 5 (by norm_num) (by decide +kernel) [2, 2, 3, 17661023] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_17661023
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_326562679 : Nat.Prime 326562679 := by
  refine Aux.prime_of_lucas 326562679 3 (by norm_num) (by decide +kernel) [2, 3, 3, 3, 3, 13, 29, 5347] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5347
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_756209897 : Nat.Prime 756209897 := by
  refine Aux.prime_of_lucas 756209897 3 (by norm_num) (by decide +kernel) [2, 2, 2, 13, 1289, 5641] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1289
    · exact prime_5641
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_852133201 : Nat.Prime 852133201 := by
  refine Aux.prime_of_lucas 852133201 17 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 3, 5, 5, 157, 4523] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4523
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1218757957 : Nat.Prime 1218757957 := by
  refine Aux.prime_of_lucas 1218757957 5 (by norm_num) (by decide +kernel) [2, 2, 3, 13, 7812551] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7812551
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1468976569 : Nat.Prime 1468976569 := by
  refine Aux.prime_of_lucas 1468976569 13 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 911, 67187] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_67187
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_2328563701 : Nat.Prime 2328563701 := by
  refine Aux.prime_of_lucas 2328563701 2 (by norm_num) (by decide +kernel) [2, 2, 3, 3, 3, 3, 5, 5, 23, 29, 431] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5875906277 : Nat.Prime 5875906277 := by
  refine Aux.prime_of_lucas 5875906277 2 (by norm_num) (by decide +kernel) [2, 2, 1468976569] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1468976569
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_7068569257 : Nat.Prime 7068569257 := by
  refine Aux.prime_of_lucas 7068569257 5 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 3, 7, 97, 191, 757] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_15242475217 : Nat.Prime 15242475217 := by
  refine Aux.prime_of_lucas 15242475217 11 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 3, 53, 271, 22109] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22109
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_18023719939 : Nat.Prime 18023719939 := by
  refine Aux.prime_of_lucas 18023719939 2 (by norm_num) (by decide +kernel) [2, 3, 7, 5653, 75913] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5653
    · exact prime_75913
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_60726444167 : Nat.Prime 60726444167 := by
  refine Aux.prime_of_lucas 60726444167 5 (by norm_num) (by decide +kernel) [2, 157, 193396319] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_193396319
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_106451721241 : Nat.Prime 106451721241 := by
  refine Aux.prime_of_lucas 106451721241 7 (by norm_num) (by decide +kernel) [2, 2, 2, 3, 5, 1103, 804259] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1103
    · exact prime_804259
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_112522002707 : Nat.Prime 112522002707 := by
  refine Aux.prime_of_lucas 112522002707 2 (by norm_num) (by decide +kernel) [2, 12011, 4684123] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · norm_num
    · exact prime_12011
    · exact prime_4684123
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_146953205551 : Nat.Prime 146953205551 := by
  refine Aux.prime_of_lucas 146953205551 3 (by norm_num) (by decide +kernel) [2, 3, 3, 5, 5, 326562679] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_326562679
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_164504919713 : Nat.Prime 164504919713 := by
  refine Aux.prime_of_lucas 164504919713 3 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 2, 7, 199, 3690437] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3690437
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1654058017289 : Nat.Prime 1654058017289 := by
  refine Aux.prime_of_lucas 1654058017289 3 (by norm_num) (by decide +kernel) [2, 2, 2, 157, 5431, 242483] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5431
    · exact prime_242483
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1817825866271 : Nat.Prime 1817825866271 := by
  refine Aux.prime_of_lucas 1817825866271 7 (by norm_num) (by decide +kernel) [2, 5, 17, 139, 761, 101089] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_101089
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_38174238830803 : Nat.Prime 38174238830803 := by
  refine Aux.prime_of_lucas 38174238830803 3 (by norm_num) (by decide +kernel) [2, 3, 353, 18023719939] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_18023719939
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_535006138814359 : Nat.Prime 535006138814359 := by
  refine Aux.prime_of_lucas 535006138814359 3 (by norm_num) (by decide +kernel) [2, 3, 149, 257, 2328563701] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2328563701
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_1006899372850711 : Nat.Prime 1006899372850711 := by
  refine Aux.prime_of_lucas 1006899372850711 7 (by norm_num) (by decide +kernel) [2, 3, 5, 164963, 203459639] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_164963
    · exact prime_203459639
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_25707142489064167 : Nat.Prime 25707142489064167 := by
  refine Aux.prime_of_lucas 25707142489064167 5 (by norm_num) (by decide +kernel) [2, 3, 3, 3, 13, 3469, 71593, 147449] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3469
    · exact prime_71593
    · exact prime_147449
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_26986333437777017 : Nat.Prime 26986333437777017 := by
  refine Aux.prime_of_lucas 26986333437777017 3 (by norm_num) (by decide +kernel) [2, 2, 2, 89, 137, 227, 1218757957] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1218757957
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_544746695517252923 : Nat.Prime 544746695517252923 := by
  refine Aux.prime_of_lucas 544746695517252923 2 (by norm_num) (by decide +kernel) [2, 887, 2729, 112522002707] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2729
    · exact prime_112522002707
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_10894933910345058461 : Nat.Prime 10894933910345058461 := by
  refine Aux.prime_of_lucas 10894933910345058461 3 (by norm_num) (by decide +kernel) [2, 2, 5, 544746695517252923] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_544746695517252923
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_21789867820690116923 : Nat.Prime 21789867820690116923 := by
  refine Aux.prime_of_lucas 21789867820690116923 2 (by norm_num) (by decide +kernel) [2, 10894933910345058461] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · norm_num
    · exact prime_10894933910345058461
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · decide +kernel
    · decide +kernel
lemma prime_61654440233248340616559 : Nat.Prime 61654440233248340616559 := by
  refine Aux.prime_of_lucas 61654440233248340616559 7 (by norm_num) (by decide +kernel) [2, 3, 3, 7, 193, 1394711, 1817825866271] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1394711
    · exact prime_1817825866271
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_5272122424631112473919174709 : Nat.Prime 5272122424631112473919174709 := by
  refine Aux.prime_of_lucas 5272122424631112473919174709 6 (by norm_num) (by decide +kernel) [2, 2, 3, 577, 756209897, 1006899372850711] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_756209897
    · exact prime_1006899372850711
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_172768293618482115228229856003 : Nat.Prime 172768293618482115228229856003 := by
  refine Aux.prime_of_lucas 172768293618482115228229856003 2 (by norm_num) (by decide +kernel) [2, 13, 13, 11491, 1730357, 25707142489064167] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11491
    · exact prime_1730357
    · exact prime_25707142489064167
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_443986517867884505878629378943727 : Nat.Prime 443986517867884505878629378943727 := by
  refine Aux.prime_of_lucas 443986517867884505878629378943727 7 (by norm_num) (by decide +kernel) [2, 13, 41, 79, 5272122424631112473919174709] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_5272122424631112473919174709
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_790213628135575388966168143142483 : Nat.Prime 790213628135575388966168143142483 := by
  refine Aux.prime_of_lucas 790213628135575388966168143142483 2 (by norm_num) (by decide +kernel) [2, 70431197, 146953205551, 38174238830803] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num
    · exact prime_70431197
    · exact prime_146953205551
    · exact prime_38174238830803
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_950730248890788022133396044477987 : Nat.Prime 950730248890788022133396044477987 := by
  refine Aux.prime_of_lucas 950730248890788022133396044477987 2 (by norm_num) (by decide +kernel) [2, 3, 349, 1021, 20407993, 21789867820690116923] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1021
    · exact prime_20407993
    · exact prime_21789867820690116923
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_79638304766856507377778616296087448490695649 : Nat.Prime 79638304766856507377778616296087448490695649 := by
  refine Aux.prime_of_lucas 79638304766856507377778616296087448490695649 3 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 2, 11, 37, 167, 211932277, 172768293618482115228229856003] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_211932277
    · exact prime_172768293618482115228229856003
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_4884164093883941177660049098586324302977543600799 : Nat.Prime 4884164093883941177660049098586324302977543600799 := by
  refine Aux.prime_of_lucas 4884164093883941177660049098586324302977543600799 7 (by norm_num) (by decide +kernel) [2, 7, 199, 433, 63691, 66863, 950730248890788022133396044477987] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_63691
    · exact prime_66863
    · exact prime_950730248890788022133396044477987
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_450122470065779747569067591270642666322821996987747 : Nat.Prime 450122470065779747569067591270642666322821996987747 := by
  refine Aux.prime_of_lucas 450122470065779747569067591270642666322821996987747 2 (by norm_num) (by decide +kernel) [2, 7, 13, 29401, 106451721241, 790213628135575388966168143142483] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29401
    · exact prime_106451721241
    · exact prime_790213628135575388966168143142483
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_26828803997912886929710867041891989490486893845712448833 : Nat.Prime 26828803997912886929710867041891989490486893845712448833 := by
  refine Aux.prime_of_lucas 26828803997912886929710867041891989490486893845712448833 3 (by norm_num) (by decide +kernel) [2, 2, 2, 2, 2, 2, 197, 433, 1193, 1579, 5875906277, 443986517867884505878629378943727] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1193
    · exact prime_1579
    · exact prime_5875906277
    · exact prime_443986517867884505878629378943727
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
lemma prime_248927757868131890277330541567820045256364273970773286542188386932989391 : Nat.Prime 248927757868131890277330541567820045256364273970773286542188386932989391 := by
  refine Aux.prime_of_lucas 248927757868131890277330541567820045256364273970773286542188386932989391 7 (by norm_num) (by decide +kernel) [2, 3, 5, 271, 214499, 436097, 727183, 450122470065779747569067591270642666322821996987747] (by decide) ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_214499
    · exact prime_436097
    · exact prime_727183
    · exact prime_450122470065779747569067591270642666322821996987747
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

end Aux

open Aux in
set_option maxRecDepth 4000 in
lemma obstruction_27 : ∀ p u r : ℕ, p ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) → r < p →
    u ^ p % (2 ^ p - 1) = Aux.cval p r % (2 ^ p - 1) → False := by
  intro p u r hmem hr hcong
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hcov : Aux.coverTest 151 [165799] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 151) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 151) (q := 165799) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 157 [852133201, 60726444167, 1654058017289] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 157) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl | rfl
    · exact Aux.no_root (p := 157) (q := 852133201) (u := u) (r := r) (by norm_num) (Aux.prime_852133201) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 157) (q := 60726444167) (u := u) (r := r) (by norm_num) (Aux.prime_60726444167) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 157) (q := 1654058017289) (u := u) (r := r) (by norm_num) (Aux.prime_1654058017289) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 163 [150287] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 163) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 163) (q := 150287) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 167 [2349023, 79638304766856507377778616296087448490695649] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 167) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 167) (q := 2349023) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 167) (q := 79638304766856507377778616296087448490695649) (u := u) (r := r) (by norm_num) (Aux.prime_79638304766856507377778616296087448490695649) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 173 [1505447] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 173) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 173) (q := 1505447) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 179 [359, 1433] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 179) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 179) (q := 359) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 179) (q := 1433) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 181 [43441] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 181) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 181) (q := 43441) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 191 [383, 7068569257] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 191) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 191) (q := 383) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 191) (q := 7068569257) (u := u) (r := r) (by norm_num) (Aux.prime_7068569257) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 193 [13821503, 61654440233248340616559] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 193) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 193) (q := 13821503) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 193) (q := 61654440233248340616559) (u := u) (r := r) (by norm_num) (Aux.prime_61654440233248340616559) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 197 [26828803997912886929710867041891989490486893845712448833] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 197) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 197) (q := 26828803997912886929710867041891989490486893845712448833) (u := u) (r := r) (by norm_num) (Aux.prime_26828803997912886929710867041891989490486893845712448833) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 199 [164504919713, 4884164093883941177660049098586324302977543600799] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 199) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 199) (q := 164504919713) (u := u) (r := r) (by norm_num) (Aux.prime_164504919713) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 199) (q := 4884164093883941177660049098586324302977543600799) (u := u) (r := r) (by norm_num) (Aux.prime_4884164093883941177660049098586324302977543600799) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 211 [15193] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 211) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 211) (q := 15193) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 223 [18287] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 223) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 223) (q := 18287) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 227 [26986333437777017] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 227) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 227) (q := 26986333437777017) (u := u) (r := r) (by norm_num) (Aux.prime_26986333437777017) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 229 [20492753] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 229) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 229) (q := 20492753) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 233 [1399] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 233) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 233) (q := 1399) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 239 [176383] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 239) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 239) (q := 176383) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 241 [160619474372352289412737508720216839225805656328990879953332340439] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 241) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 241) (q := 160619474372352289412737508720216839225805656328990879953332340439) (u := u) (r := r) (by norm_num) (ecppprime1) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 251 [503, 54217] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 251) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 251) (q := 503) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 251) (q := 54217) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 257 [535006138814359] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 257) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 257) (q := 535006138814359) (u := u) (r := r) (by norm_num) (Aux.prime_535006138814359) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 263 [23671] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 263) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 263) (q := 23671) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 269 [13822297, 68625988504811774259364670661552948915363901845035416371912463477873783063] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 269) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 269) (q := 13822297) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 269) (q := 68625988504811774259364670661552948915363901845035416371912463477873783063) (u := u) (r := r) (by norm_num) (ecppprime2) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 271 [15242475217, 248927757868131890277330541567820045256364273970773286542188386932989391] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 271) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl | rfl
    · exact Aux.no_root (p := 271) (q := 15242475217) (u := u) (r := r) (by norm_num) (Aux.prime_15242475217) (by decide) (by decide) hc1 hc2 hcong
    · exact Aux.no_root (p := 271) (q := 248927757868131890277330541567820045256364273970773286542188386932989391) (u := u) (r := r) (by norm_num) (Aux.prime_248927757868131890277330541567820045256364273970773286542188386932989391) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 277 [31133636305610209482201109050392404721] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 277) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 277) (q := 31133636305610209482201109050392404721) (u := u) (r := r) (by norm_num) (ecppprime4) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 281 [80929] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 281) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 281) (q := 80929) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 283 [9623] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 283) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 283) (q := 9623) (u := u) (r := r) (by norm_num) (by norm_num) (by decide) (by decide) hc1 hc2 hcong
  · have hcov : Aux.coverTest 293 [40122362455616221971122353] = true := by decide +kernel
    obtain ⟨q, hqmem, hc1, hc2⟩ := Aux.coverTest_spec hcov (p := 293) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqmem
    rcases hqmem with rfl
    · exact Aux.no_root (p := 293) (q := 40122362455616221971122353) (u := u) (r := r) (by norm_num) (ecppprime3) (by decide) (by decide) hc1 hc2 hcong

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a163511_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro p u y hgt hle hp h7 hu hodd hcong hA hB hC
  have hmem : p ∈ ([151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) := by
    interval_cases p <;> first | decide | (norm_num at hp)
  obtain ⟨r, hr, hc⟩ := hcong
  exact (obstruction_27 p u r hmem hr hc).elim
