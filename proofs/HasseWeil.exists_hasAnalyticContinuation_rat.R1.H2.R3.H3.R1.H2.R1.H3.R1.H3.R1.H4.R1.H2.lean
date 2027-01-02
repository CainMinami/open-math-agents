import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_nonsingular_nsmul_eq_zero_and_two_nsmul_ne_zero_of_eval_prePsi_eq_zero.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a51dc7e914b5c91bcc0620e29da9bfbf8e5780a3/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H2.R1.H2.R1.H3.lean

/-!
# The Frobenius equation on the orbit of one torsion point

The orbit generates a finite subgroup. Only finitely many rational
primes can divide denominators of its coordinates. At all other good
primes, injective reduction transports the Frobenius equation back to
the orbit.
-/

namespace TorsionOrbit

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup IsDiscreteValuationRing Ideal
open scoped Classical WithZero

/-- Find one nonzero point over a number field. -/
def H1 : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.Δ ≠ 0 → ∀ l : ℕ, l = 5 ∨ l = 7 →
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
    ∀ (L : Type) [Field L] [NumberField L] [Algebra D L] [DecidableEq L],
    ∃ Q : (E.baseChange L).toAffine.Point, Q ≠ 0 ∧ l • Q = 0

/-- Close the orbit under addition and restrict the action. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) (l : ℕ) [Fact l.Prime]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (P : (E.baseChange L).toAffine.Point), P ≠ 0 → l • P = 0 →
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Finite X) (_ : Nontrivial X)
      (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm X) (T : X →+ (E.baseChange L).toAffine.Point),
      (∀ x : X, l • x = 0) ∧ Function.Injective T ∧
      ∀ (σ : L ≃ₐ[ℚ] L) x, Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T x) = T (ρ σ x)

/-- Specialise an arbitrary finite subgroup away from a finite set. -/
def H3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let E := W.baseChange ℚ
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
      (S : AddSubgroup (E.baseChange L).toAffine.Point) [Finite S],
    ∃ B : ℕ, ∀ (q : ℕ) [Fact q.Prime], B < q →
      ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (Ideal.span {(q : ℤ)}))
        (_ : Finite (𝓞 L ⧸ Q)),
      let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
      let V := W.map (Int.castRingHom (ZMod q))
      let K := AlgebraicClosure (ZMod q)
      let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom (ZMod q) K)
      V.Δ ≠ 0 ∧ E.LFunction q = (q : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ) ∧
      ∃ r : S →+ (V.baseChange K).toAffine.Point, Function.Injective r ∧
        ∀ P Q : S, Affine.Point.map (W' := E.toAffine) σ.toAlgHom P.val = Q.val → F (r P) = r Q

/-- The finite field Frobenius equation on torsion of either order. -/
def H4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 < p → ∀ l : ℕ, l = 5 ∨ l = 7 →
    ∀ E : WeierstrassCurve (ZMod p), E.Δ ≠ 0 →
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    ∀ P : (E.baseChange L).toAffine.Point, l • P = 0 →
      F (F P) + p • P = ((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) • F P

set_option maxHeartbeats 1100000 in
theorem combine : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro existsPoint orbit specialise quadratic W hd E l _ hl
  have he : E.Δ ≠ 0 := by
    simp [E, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, hd]
  obtain ⟨D,fD,nD,hP⟩ := existsPoint E he l hl
  refine ⟨D,fD,nD,?_⟩
  intro L _ _ _ _ _
  obtain ⟨P,hp,ht⟩ := hP L
  obtain ⟨X,xa,xf,xn,ρ,T,hX,hi,hρ⟩ := orbit E l L P hp ht
  haveI fin : Finite T.range := Finite.of_surjective T.rangeRestrict T.rangeRestrict_surjective
  obtain ⟨B,hB⟩ := specialise W hd L T.range
  refine ⟨X,xa,xf,xn,ρ,T,hX,hi,hρ,max B 7,?_⟩
  intro q hq hq' Q hQ hw hfin σ x
  letI : Fact q.Prime := ⟨hq⟩
  let V := W.map (Int.castRingHom (ZMod q))
  let K := AlgebraicClosure (ZMod q)
  let F := Affine.Point.map (W' := V.toAffine) (FiniteField.frobeniusAlgHom (ZMod q) K)
  obtain ⟨hv,hc,r,hr,fr⟩ := hB q (by omega) Q hQ hw hfin
  let f := r.comp T.rangeRestrict
  have hf (y) : F (f y) = f (ρ σ y) := fr _ _ (hρ σ y)
  have hm : l • f x = 0 := by rw [← map_nsmul, hX, map_zero]
  have law := quadratic q (by omega) l hl V hv (f x) hm
  change F (F (f x)) + q • f x = ((q : ℤ) + 1 - (Nat.card V.toAffine.Point : ℤ)) • F (f x) at law
  rw [hf, hf, ← hc] at law
  have hf' : Function.Injective f := hr.comp (fun _ _ h => hi (congrArg Subtype.val h))
  apply hf'
  rw [map_add, map_nsmul, map_zsmul]
  exact law

end TorsionOrbit

namespace TorsionOrbit.Finitepoint5or7

-- The quadratic lifting argument is adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Points of order five and seven via duplication

The x-coordinate of doubling is x − u/d, where u is the 3-division
polynomial and d is the square of the tangent denominator. The polynomial
d⁴ − l u d² + u³ has degree twelve and every root has exact period two
under this map. At seven, the fourth and third multiples instead share
an abscissa. At five, 4P has the same abscissa as P. The positive sign
would give 3P = 0 and make the abscissa fixed, so 4P = −P.
-/

namespace SmallTorsion

open Polynomial WeierstrassCurve

noncomputable section

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable (E : WeierstrassCurve K) [E.IsElliptic]

private def tangent (x : K) := 6 * x ^ 2 + E.b₂ * x + E.b₄

private lemma relation (x : K) :
    4 * E.Ψ₃.eval x = (12 * x + E.b₂) * E.Ψ₂Sq.eval x - tangent E x ^ 2 := by
  simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  linear_combination E.b_relation

private lemma liftX (x : K) : ∃ y : K, E.toAffine.Nonsingular x y := by
  let q : K[X] := X ^ 2 + C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
  have hq : q.degree = 2 := by unfold q; compute_degree!
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (by rw [hq]; norm_num)
  refine ⟨y, Affine.equation_iff_nonsingular.mp ?_⟩
  rw [Affine.equation_iff]
  simp only [q, IsRoot, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hy
  linear_combination hy

private lemma denom {x y : K} (h : E.toAffine.Nonsingular x y) :
    E.Ψ₂Sq.eval x = (y - E.toAffine.negY x y) ^ 2 := by
  have he := (Affine.equation_iff ..).mp h.1
  simp only [Ψ₂Sq, eval_add, eval_mul, eval_pow, eval_X, eval_C, b₂, b₄, b₆, Affine.negY]
  linear_combination -4 * he

private lemma no_common (x : K) (hd : E.Ψ₂Sq.eval x = 0) (hu : E.Ψ₃.eval x = 0) :
    False := by
  obtain ⟨y, hy⟩ := liftX E x
  have hr := relation E x
  rw [hd, hu] at hr
  have hl : tangent E x = 0 := sq_eq_zero_iff.mp (by linear_combination hr)
  rw [denom E hy] at hd
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hd)
  rcases ((Affine.nonsingular_iff ..).mp hy).2 with hn | hn
  · apply hn
    simp only [tangent, b₂, b₄] at hl
    unfold Affine.negY at he
    linear_combination (1 / 2 : K) * (E.a₁ * he - hl)
  · exact hn he

variable [DecidableEq K]

private lemma double_x {x y : K} (h : E.toAffine.Nonsingular x y) (hd : E.Ψ₂Sq.eval x ≠ 0) :
    ∃ (z : K) (hz : E.toAffine.Nonsingular (x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x) z),
      Affine.Point.some x y h + Affine.Point.some x y h = Affine.Point.some _ z hz := by
  have hy : y ≠ E.toAffine.negY x y := fun he => hd (by rw [denom E h, sub_eq_zero.mpr he]; norm_num)
  have hg : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hx : E.toAffine.addX x x (E.toAffine.slope x x y y) =
      x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy, denom E h]
    have hr := relation E x
    rw [denom E h] at hr
    simp only [tangent, b₂, b₄, Affine.negY] at hr
    field_simp
    unfold Affine.negY
    linear_combination (1 / 4 : K) * hr
  rw [← hx]
  exact ⟨_, _, Affine.Point.add_self_of_Y_ne (h₁ := h) hy⟩

private lemma cycle :
    ∃ x : K, E.Ψ₂Sq.eval x ≠ 0 ∧
      let z := x - E.Ψ₃.eval x / E.Ψ₂Sq.eval x
      z ≠ x ∧ E.Ψ₂Sq.eval z ≠ 0 ∧ z - E.Ψ₃.eval z / E.Ψ₂Sq.eval z = x := by
  let l : K[X] := 6 * X ^ 2 + C E.b₂ * X + C E.b₄
  let g := E.Ψ₂Sq ^ 4 - l * E.Ψ₃ * E.Ψ₂Sq ^ 2 + E.Ψ₃ ^ 3
  have hg : g.degree = 12 := by
    unfold g l
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (by rw [hg]; norm_num)
  have he : E.Ψ₂Sq.eval x ^ 4 - tangent E x * E.Ψ₃.eval x * E.Ψ₂Sq.eval x ^ 2 +
      E.Ψ₃.eval x ^ 3 = 0 := by
    simpa only [IsRoot, g, l, tangent, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C, eval_ofNat] using hx
  have hd : E.Ψ₂Sq.eval x ≠ 0 := by
    intro h
    apply no_common E x h
    simpa [h] using he
  have hu : E.Ψ₃.eval x ≠ 0 := by
    intro h
    apply hd
    simpa [h] using he
  refine ⟨x, hd, ?_⟩
  let t := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have hshift (r : K) : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hh : E.Ψ₃.eval (x + t) = t * E.Ψ₂Sq.eval (x + t) := by
    rw [← sub_eq_zero, hshift]
    unfold t
    field_simp
    linear_combination -E.Ψ₃.eval x * he
  have hd' : E.Ψ₂Sq.eval (x + t) ≠ 0 := fun h =>
    no_common E _ h (by rw [hh, h, mul_zero])
  simp only [sub_eq_add_neg]
  change x + t ≠ x ∧ E.Ψ₂Sq.eval (x + t) ≠ 0 ∧
    x + t + -(E.Ψ₃.eval (x + t) / E.Ψ₂Sq.eval (x + t)) = x
  refine ⟨fun h => (neg_ne_zero.mpr (div_ne_zero hu hd)) (add_left_cancel (h.trans (add_zero x).symm)), hd', ?_⟩
  rw [hh, mul_div_cancel_right₀ _ hd', ← sub_eq_add_neg, add_sub_cancel_right]

theorem exists_five : ∃ P : E.toAffine.Point, P ≠ 0 ∧ (5 : ℕ) • P = 0 := by
  obtain ⟨x, hd, hn, hd', he⟩ := cycle E
  obtain ⟨y, h⟩ := liftX E x
  obtain ⟨z, hz, htwo⟩ := double_x E h hd
  obtain ⟨w, hw, hfour⟩ := double_x E hz hd'
  let P := Affine.Point.some x y h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero _
  refine ⟨P, hp, ?_⟩
  rw [← htwo] at hfour
  rcases (Affine.Point.X_eq_iff (h₁ := hw) (h₂ := h)).mp he with eq | eq
  · exfalso
    apply hn
    apply (Affine.Point.X_eq_iff (h₁ := hz) (h₂ := h)).mpr
    right
    rw [← htwo]
    apply eq_neg_of_add_eq_zero_left
    change P + P + P = 0
    change P + P + (P + P) = _ at hfour
    have h3 : P + P + P + P = 0 + P := by rw [add_assoc (P + P) P P, hfour, eq, zero_add]
    exact add_right_cancel h3
  · change (5 : ℕ) • P = 0
    calc
      _ = (P + P + (P + P)) + P := by abel
      _ = 0 := by rw [hfour, eq, neg_add_cancel]

/-!
# A point of order seven via duplication and addition

Write d = Ψ₂², u = Ψ₃ and a = d² − (d′/2)u. The abscissas of 3P
and 4P coincide at roots of u⁶ + u³d²a − d²a³. None of d, u or a
vanishes there. Equality of the points themselves would give P = 0.
-/

private lemma triple_x {x y z r : K} (h : E.toAffine.Nonsingular x y)
    (hq : E.toAffine.Nonsingular (x + r) z) (hr : r ≠ 0)
    (htwo : Affine.Point.some _ _ h + Affine.Point.some _ _ h = Affine.Point.some _ _ hq) :
    ∃ (t w : K) (ht : E.toAffine.Nonsingular t w),
      Affine.Point.some _ _ h + Affine.Point.some _ _ hq = Affine.Point.some _ _ ht ∧
      (t - x) * r ^ 2 = E.Ψ₂Sq.eval x + tangent E x * r := by
  have hx : x ≠ x + r := fun e => hr (add_left_cancel (e.symm.trans (add_zero x).symm))
  have hs : -Affine.Point.some _ _ h + Affine.Point.some _ _ hq = Affine.Point.some _ _ h := by
    rw [← htwo]
    abel
  rw [Affine.Point.neg_some, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq] at hs
  refine ⟨_, _, _, Affine.Point.add_of_X_ne (h₁ := h) (h₂ := hq) hx, ?_⟩
  have slope_r (b : K) : E.toAffine.slope x (x + r) b z * r = z - b := by
    rw [Affine.slope_of_X_ne hx, show x - (x + r) = -r by ring, div_neg_eq_neg_div,
      neg_mul, div_mul_cancel₀ _ hr, neg_sub]
  let s := E.toAffine.slope x (x + r) y z
  let q := E.toAffine.slope x (x + r) (E.toAffine.negY x y) z
  calc
    _ = (E.toAffine.addX x (x + r) s + E.toAffine.addX x (x + r) q - 2 * x) * r ^ 2 := by
      rw [show E.toAffine.addX x (x + r) q = x from hs.1]
      unfold s
      ring
    _ = (s * r) ^ 2 + E.a₁ * (s * r) * r + (q * r) ^ 2 + E.a₁ * (q * r) * r -
        2 * (E.a₂ + 3 * x + r) * r ^ 2 := by
      unfold Affine.addX
      ring
    _ = _ := by
      unfold s q
      rw [slope_r, slope_r]
      have hp := (Affine.equation_iff ..).mp h.1
      have hp' := (Affine.equation_iff ..).mp hq.1
      simp only [Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
        b₂, b₄, b₆, Affine.negY]
      linear_combination 2 * hp + 2 * hp'

private lemma root_seven :
    ∃ x : K, E.Ψ₂Sq.eval x ≠ 0 ∧ E.Ψ₃.eval x ≠ 0 ∧
      let d := E.Ψ₂Sq.eval x
      let u := E.Ψ₃.eval x
      let a := d ^ 2 - tangent E x * u
      a ≠ 0 ∧ u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3 = 0 := by
  let l : K[X] := 6 * X ^ 2 + C E.b₂ * X + C E.b₄
  let A := E.Ψ₂Sq ^ 2 - l * E.Ψ₃
  let g := E.Ψ₃ ^ 6 + E.Ψ₃ ^ 3 * E.Ψ₂Sq ^ 2 * A - E.Ψ₂Sq ^ 2 * A ^ 3
  have hg : g.degree = 24 := by
    unfold g A l
    rw [Ψ₂Sq, Ψ₃]
    compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root g (by rw [hg]; norm_num)
  let d := E.Ψ₂Sq.eval x
  let u := E.Ψ₃.eval x
  let a := d ^ 2 - tangent E x * u
  have he : u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3 = 0 := by
    simpa only [IsRoot, g, A, l, a, d, u, tangent, eval_add, eval_sub, eval_mul, eval_pow,
      eval_X, eval_C, eval_ofNat] using hx
  have hd : d ≠ 0 := by
    intro h
    apply no_common E x h
    simpa [h] using he
  have ha : a ≠ 0 := by
    intro h
    have hu : u = 0 := by simpa [h] using he
    apply hd
    simpa [a, hu] using h
  have hu : u ≠ 0 := by
    intro h
    exact (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 3 ha)) (by simpa [h] using he)
  exact ⟨x, hd, hu, ha, he⟩

private lemma same_x {d u l b d' u' r x t : K}
    (hd : d ≠ 0) (hu : u ≠ 0) (ha : d ^ 2 - l * u ≠ 0)
    (he : u ^ 6 + u ^ 3 * d ^ 2 * (d ^ 2 - l * u) - d ^ 2 * (d ^ 2 - l * u) ^ 3 = 0)
    (hr : r * d = -u) (hb : 4 * u = b * d - l ^ 2)
    (hs : d' = d + 2 * l * r + b * r ^ 2 + 4 * r ^ 3)
    (hv : u' - r * d' = u + 2 * d * r + l * r ^ 2 - r ^ 4)
    (ht : (t - x) * r ^ 2 = d + l * r) :
    d' ≠ 0 ∧ x + r - u' / d' = t := by
  let a := d ^ 2 - l * u
  change a ≠ 0 at ha
  change u ^ 6 + u ^ 3 * d ^ 2 * a - d ^ 2 * a ^ 3 = 0 at he
  have hD : d ^ 3 * d' = a ^ 2 := by
    calc
      _ = d ^ 4 + 2 * l * d ^ 2 * (r * d) + b * d * (r * d) ^ 2 + 4 * (r * d) ^ 3 := by
        rw [hs]
        ring
      _ = _ := by
        rw [hr]
        unfold a
        linear_combination -u ^ 2 * hb
  have hd' : d' ≠ 0 := fun e => pow_ne_zero 2 ha (by rw [← hD, e, mul_zero])
  have hU : d ^ 4 * (u' - r * d') = -u * (d ^ 2 * a + u ^ 3) := by
    calc
      _ = u * d ^ 4 + 2 * d ^ 4 * (r * d) + l * d ^ 2 * (r * d) ^ 2 - (r * d) ^ 4 := by
        rw [hv]
        ring
      _ = _ := by
        rw [hr]
        unfold a
        ring
  have h3 : (t - x) * u ^ 2 = d * a := by
    calc
      _ = ((t - x) * r ^ 2) * d ^ 2 := by
        rw [show u ^ 2 = (r * d) ^ 2 by rw [hr, neg_sq]]
        ring
      _ = d ^ 3 + l * d * (r * d) := by rw [ht]; ring
      _ = _ := by rw [hr]; unfold a; ring
  have h4 : (x + r - u' / d' - x) * d * a ^ 2 = u * (d ^ 2 * a + u ^ 3) := by
    have hz : (x + r - u' / d' - x) * d' = -(u' - r * d') := by
      rw [show x + r - u' / d' - x = r - u' / d' by ring, sub_mul, div_mul_cancel₀ _ hd', neg_sub]
    calc
      _ = d ^ 4 * ((x + r - u' / d' - x) * d') := by rw [← hD]; ring
      _ = _ := by rw [hz, mul_neg, hU, neg_mul, neg_neg]
  refine ⟨hd', ?_⟩
  have hx : x + r - u' / d' - x = t - x := by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) (mul_ne_zero hd (pow_ne_zero 2 ha)))
    calc
      _ = u ^ 2 * ((x + r - u' / d' - x) * d * a ^ 2) := by ring
      _ = ((t - x) * u ^ 2) * d * a ^ 2 := by
        rw [h4, h3]
        linear_combination he
      _ = _ := by ring
  linear_combination hx

theorem exists_seven : ∃ P : E.toAffine.Point, P ≠ 0 ∧ (7 : ℕ) • P = 0 := by
  obtain ⟨x, hd, hu, ha, he⟩ := root_seven E
  obtain ⟨y, h⟩ := liftX E x
  let r := -(E.Ψ₃.eval x / E.Ψ₂Sq.eval x)
  have hr : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero hu hd)
  have hdv : r * E.Ψ₂Sq.eval x = -E.Ψ₃.eval x := by
    unfold r
    rw [neg_mul, div_mul_cancel₀ _ hd]
  obtain ⟨z, hz, htwo⟩ : ∃ (z : K) (hz : E.toAffine.Nonsingular (x + r) z),
      Affine.Point.some _ _ h + Affine.Point.some _ _ h = Affine.Point.some _ _ hz := by
    simpa only [r, sub_eq_add_neg] using double_x E h hd
  obtain ⟨t, w, ht, hthree, htr⟩ := triple_x E h hz hr htwo
  have hs : E.Ψ₂Sq.eval (x + r) = E.Ψ₂Sq.eval x + 2 * tangent E x * r +
      (12 * x + E.b₂) * r ^ 2 + 4 * r ^ 3 := by
    simp only [Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have hv : E.Ψ₃.eval (x + r) - r * E.Ψ₂Sq.eval (x + r) =
      E.Ψ₃.eval x + 2 * E.Ψ₂Sq.eval x * r + tangent E x * r ^ 2 - r ^ 4 := by
    simp only [Ψ₃, Ψ₂Sq, tangent, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  obtain ⟨hd', hx⟩ := same_x hd hu ha he hdv (relation E x) hs hv htr
  obtain ⟨v, hv', hfour⟩ := double_x E hz hd'
  let P := Affine.Point.some _ _ h
  have hp : P ≠ 0 := Affine.Point.some_ne_zero _
  refine ⟨P, hp, ?_⟩
  rcases (Affine.Point.X_eq_iff (h₁ := hv') (h₂ := ht)).mp hx with eq | eq
  · exfalso
    have hqp := add_right_cancel (hfour.trans (eq.trans hthree.symm))
    exact hp (add_right_cancel ((htwo.trans hqp).trans (zero_add P).symm))
  · calc
      _ = (P + P + (P + P)) + (P + (P + P)) := by abel
      _ = 0 := by
        unfold P
        rw [htwo, hfour, hthree, eq, neg_add_cancel]

end
end SmallTorsion

namespace FinitePoint

open WeierstrassCurve

/-- The two coordinates generate a number field over which the torsion
point is defined. Every extension of that field preserves the point's
nonvanishing and torsion relation. -/
theorem descend (E : WeierstrassCurve ℚ) (l : ℕ) [DecidableEq (AlgebraicClosure ℚ)]
    (P : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0) :
    ∃ (D : Type) (_ : Field D) (_ : NumberField D),
      ∀ (L : Type) [Field L] [NumberField L] [Algebra D L] [DecidableEq L],
        ∃ Q : (E.baseChange L).toAffine.Point, Q ≠ 0 ∧ l • Q = 0 := by
  rcases P with (_ | ⟨x, y, h⟩)
  · exact (hp rfl).elim
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.isAlgebraic ℚ using 1 <;> first | rfl | exact Subsingleton.elim _ _
  let D := IntermediateField.adjoin ℚ ({x, y} : Set (AlgebraicClosure ℚ))
  haveI : FiniteDimensional ℚ D :=
    IntermediateField.finiteDimensional_adjoin_pair
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral) ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral)
  let a : D := ⟨x, IntermediateField.mem_adjoin_pair_left ℚ x y⟩
  let b : D := ⟨y, IntermediateField.mem_adjoin_pair_right ℚ x y⟩
  have hD : (E.baseChange D).toAffine.Nonsingular a b :=
    (E.toAffine.baseChange_nonsingular D.val.injective a b).mp h
  let Q : (E.baseChange D).toAffine.Point := .some a b hD
  have hQ : l • Q = 0 := by
    have he : Affine.Point.map (W' := E.toAffine) D.val Q = .some x y h := rfl
    apply Affine.Point.map_injective (W' := E.toAffine) D.val
    rw [map_nsmul, he, map_zero]
    exact ht
  refine ⟨D, inferInstance, NumberField.of_module_finite ℚ D, ?_⟩
  intro L _ _ _ _
  let j : D →ₐ[ℚ] L := (algebraMap D L).toRatAlgHom
  let f := Affine.Point.map (W' := E.toAffine) j
  have hf : Function.Injective f := Affine.Point.map_injective (W' := E.toAffine) j
  refine ⟨f Q, (map_ne_zero_iff f hf).mpr (Affine.Point.some_ne_zero hD), ?_⟩
  rw [← map_nsmul, hQ, map_zero]

end FinitePoint

open WeierstrassCurve

theorem prove : TorsionOrbit.H1 := by
  classical
  intro E he l hl
  let K := AlgebraicClosure ℚ
  haveI : (E.baseChange K).IsElliptic := by
    rw [isElliptic_iff, isUnit_iff_ne_zero, WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap ℚ K).injective).mpr he
  have hp : ∃ P : (E.baseChange K).toAffine.Point, P ≠ 0 ∧ l • P = 0 := by
    rcases hl with rfl|rfl
    · exact SmallTorsion.exists_five _
    · exact SmallTorsion.exists_seven _
  obtain ⟨P, hne, hP⟩ := hp
  exact FinitePoint.descend E l P hne hP

end TorsionOrbit.Finitepoint5or7

namespace TorsionOrbit.Action57

namespace OrbitModule

open WeierstrassCurve

/-- The Galois orbit of a nonzero torsion point generates a nontrivial finite
group of the same bounded exponent, stable under every automorphism. -/
theorem exists_action (E : WeierstrassCurve ℚ) (l : ℕ) [Fact l.Prime]
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] [DecidableEq L]
    (P : (E.baseChange L).toAffine.Point) (hp : P ≠ 0) (ht : l • P = 0) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Finite X) (_ : Nontrivial X)
      (ρ : (L ≃ₐ[ℚ] L) →* Equiv.Perm X) (T : X →+ (E.baseChange L).toAffine.Point),
      (∀ x : X, l • x = 0) ∧ Function.Injective T ∧
        ∀ (σ : L ≃ₐ[ℚ] L) (x : X),
          Affine.Point.map (W' := E.toAffine) σ.toAlgHom (T x) = T (ρ σ x) := by
  let M := (E.baseChange L).toAffine.Point
  let a (σ : L ≃ₐ[ℚ] L) : M →+ M := Affine.Point.map (W' := E.toAffine) σ.toAlgHom
  have h₁ (x : M) : a 1 x = x := by cases x <;> rfl
  have hmul (σ τ : L ≃ₐ[ℚ] L) (x : M) : a (σ * τ) x = a σ (a τ x) := by
    cases x <;> rfl
  let X := AddSubgroup.closure (Set.range fun σ => a σ P)
  have hP : P ∈ X := AddSubgroup.subset_closure ⟨1, h₁ P⟩
  have hne : Nontrivial X :=
    ⟨⟨⟨P, hP⟩, 0, fun h => hp (congrArg Subtype.val h)⟩⟩
  have hX : X ≤ AddSubgroup.torsionBy M l := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨σ, rfl⟩
    apply (AddSubgroup.torsionBy.nsmul_iff (n := l)).mpr
    rw [← map_nsmul, ht, map_zero]
  have kill (x : X) : l • x = 0 :=
    Subtype.ext ((AddSubgroup.torsionBy.nsmul_iff (n := l)).mp (hX x.property))
  have hfin : Finite X := AddCommGroup.finite_of_fg_isAddTorsion X fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨l, (Fact.out : l.Prime).pos, kill x⟩
  have stable (σ : L ≃ₐ[ℚ] L) : X ≤ X.comap (a σ) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨τ, rfl⟩
    change a σ (a τ P) ∈ X
    exact AddSubgroup.subset_closure ⟨σ * τ, hmul σ τ P⟩
  letI : MulAction (L ≃ₐ[ℚ] L) X :=
    { smul := fun σ x => ⟨a σ x.val, stable σ x.property⟩
      one_smul := fun x => Subtype.ext (h₁ x.val)
      mul_smul := fun σ τ x => Subtype.ext (hmul σ τ x.val) }
  exact ⟨X, inferInstance, hfin, hne, MulAction.toPermHom (L ≃ₐ[ℚ] L) X, X.subtype,
    kill, Subtype.coe_injective, fun _ _ => rfl⟩

end OrbitModule

theorem prove : TorsionOrbit.H2 := OrbitModule.exists_action

end TorsionOrbit.Action57

namespace TorsionOrbit.Reduce57

/-!
# Injective specialisation at all sufficiently large primes

The finite subgroup has coordinates integral away from a finite set.
Specialise the chord identities to obtain the group homomorphism. A
local residue map intertwines the given arithmetic Frobenius with the
power map. Finally compare the point count with the Euler coefficient.
-/

namespace GoodPrimePointCount

open IsDedekindDomain NumberField WeierstrassCurve IsDiscreteValuationRing IsLocalRing
open IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped Classical

private lemma residueField_card_eq_prime (v : HeightOneSpectrum (RingOfIntegers ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma localPolynomial_coeff_zero {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPolynomial R).coeff 0 = 1 := by
  unfold WeierstrassCurve.localPolynomial
  split_ifs <;> simp

private lemma localPowerSeries_constantCoeff {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) :
    (W.localPowerSeries R).constantCoeff = 1 := by
  unfold WeierstrassCurve.localPowerSeries
  have h0 : ((W.localPolynomial R : PowerSeries ℤ)).constantCoeff = 1 := by
    rw [Polynomial.constantCoeff_coe, localPolynomial_coeff_zero]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) *
      PowerSeries.invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1 h0
  have hc := congrArg PowerSeries.constantCoeff hmul
  rw [map_mul, map_one, h0, one_mul] at hc
  exact hc

private lemma coeff_one_invOfUnit_quad (a q : ℤ) :
    (PowerSeries.invOfUnit ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ) 1).coeff 1 = a := by
  set P : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
  have h0 : P.constantCoeff = 1 := by simp [P]
  have hmul : P * PowerSeries.invOfUnit P 1 = 1 := PowerSeries.mul_invOfUnit P 1 h0
  have hc0 : (PowerSeries.invOfUnit P 1).coeff 0 = 1 := by
    have := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, h0, one_mul] at this
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using this
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at hc1
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at hc1
  have hP0 : P.coeff 0 = 1 := by simp [P]
  have hP1 : P.coeff 1 = -a := by
    simp only [P, Polynomial.coeff_coe, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_one, one_ne_zero, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    norm_num
  rw [hP0, hP1, hc0] at hc1
  linarith

private lemma eval_LFunction_at_prime (E : WeierstrassCurve ℚ) {p : ℕ} (hp : p.Prime)
    (v₀ : HeightOneSpectrum (RingOfIntegers ℚ))
    (hv₀ : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p) :
    E.LFunction p =
      (E.baseChange (v₀.adicCompletion ℚ)).localEulerFactor (v₀.adicCompletionIntegers ℚ) p := by
  let F : HeightOneSpectrum (RingOfIntegers ℚ) → ArithmeticFunction ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ)
  have hF1 : ∀ v, F v 1 = 1 := fun v => by
    unfold F WeierstrassCurve.localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply_one, localPowerSeries_constantCoeff]
  have hF_of_gt : ∀ (n : ℕ) (v : HeightOneSpectrum (RingOfIntegers ℚ)),
      n < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) →
      F v n = (1 : ArithmeticFunction ℤ) n := by
    intro n v hlt
    rcases n with _ | _ | m
    · simp
    · simpa using hF1 v
    · have hq1 : 1 < Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by omega
      unfold F WeierstrassCurve.localEulerFactor
      rw [ArithmeticFunction.ofPowerSeries_apply hq1, Function.extend_apply', Pi.zero_apply,
        ArithmeticFunction.one_apply_ne (by omega)]
      rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
      · have hle : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤
            Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ (k + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero k) _
        omega
  have htend : ∀ n : ℕ, ∀ᶠ v in Filter.cofinite, F v n = (1 : ArithmeticFunction ℤ) n := by
    intro n
    rw [Filter.eventually_cofinite]
    have hfin : {v : HeightOneSpectrum (RingOfIntegers ℚ) |
        Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ n}.Finite := by
      have hsub : {v : HeightOneSpectrum (RingOfIntegers ℚ) |
          Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≤ n} ⊆
          (fun v : HeightOneSpectrum (RingOfIntegers ℚ) =>
            Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) ⁻¹' Set.Iic n :=
        fun _ hv => hv
      refine (Set.Finite.preimage ?_ (Set.finite_Iic n)).subset hsub
      intro v₁ _ v₂ _ h
      dsimp only at h
      rw [residueField_card_eq_prime v₁, residueField_card_eq_prime v₂] at h
      exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
    refine hfin.subset fun v hv => ?_
    by_contra hnot
    simp only [Set.mem_setOf_eq, not_le] at hnot
    exact hv (hF_of_gt n v hnot)
  have hprod_ev := ArithmeticFunction.tendsTo_eulerProduct_of_tendsTo F htend p
  rw [Filter.eventually_atTop] at hprod_ev
  obtain ⟨t, ht⟩ := hprod_ev
  let s : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) := insert v₀ t
  have hs_eq : (∏ v ∈ s, F v) p = ArithmeticFunction.eulerProduct F p :=
    ht s (Finset.subset_insert v₀ t)
  change ArithmeticFunction.eulerProduct F p = F v₀ p
  rw [← hs_eq]
  have hne_zero : ∀ v : HeightOneSpectrum (RingOfIntegers ℚ), v ≠ v₀ → F v p = 0 := by
    intro v hv
    have hq_prime : (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).Prime := by
      rw [residueField_card_eq_prime v]; exact (Rat.HeightOneSpectrum.primesEquiv v).2
    have hq_ne : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ p := by
      intro heq; apply hv
      apply Rat.HeightOneSpectrum.primesEquiv.injective; apply Subtype.ext
      rw [← residueField_card_eq_prime v, heq, ← hv₀, residueField_card_eq_prime v₀]
    unfold F WeierstrassCurve.localEulerFactor
    rw [ArithmeticFunction.ofPowerSeries_apply hq_prime.one_lt, Function.extend_apply', Pi.zero_apply]
    rintro ⟨k, hk⟩
    rcases k with _ | _ | k
    · simp at hk; exact hp.ne_one hk.symm
    · simp at hk; exact hq_ne hk
    · have hge : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ^ 2 ≤ p := by
        rw [← hk]
        exact Nat.pow_le_pow_right hq_prime.pos (by omega)
      have hdvd : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ∣ p := by
        rw [← hk]; exact dvd_pow_self _ (by omega)
      exact hq_ne ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd)
  have hmul_prime : ∀ g h : ArithmeticFunction ℤ, (g * h) p = g 1 * h p + g p * h 1 := by
    intro g h
    have hdiv : Nat.divisorsAntidiagonal p = {(1, p), (p, 1)} := by
      ext ⟨a, b⟩
      simp only [Nat.mem_divisorsAntidiagonal, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, hp.ne_zero, and_true]
      constructor
      · rintro ⟨hab, _⟩
        have ha : a ∣ p := ⟨b, hab.symm⟩
        rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl
        · left; exact ⟨rfl, by simpa using hab⟩
        · right; exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hab)⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [hp.ne_zero]
    rw [ArithmeticFunction.mul_apply, hdiv,
      Finset.sum_pair (by intro hEq; exact hp.ne_one (Prod.mk.inj hEq).1.symm)]
  have hrest : ∀ u : Finset (HeightOneSpectrum (RingOfIntegers ℚ)),
      v₀ ∉ u → (∏ v ∈ u, F v) 1 = 1 ∧ (∏ v ∈ u, F v) p = 0 := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      simp [ArithmeticFunction.one_apply_ne hp.ne_one]
    | insert a u ha ih =>
      intro hv0
      have hav0 : a ≠ v₀ := fun h => hv0 (h ▸ Finset.mem_insert_self a u)
      have hv0u : v₀ ∉ u := fun h => hv0 (Finset.mem_insert_of_mem h)
      obtain ⟨ih1, ihp⟩ := ih hv0u
      rw [Finset.prod_insert ha]
      refine ⟨?_, ?_⟩
      · rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
          hF1 a, ih1, one_mul]
      · rw [hmul_prime, hF1 a, ihp, hne_zero a hav0, ih1]
        ring
  have hs_split : s = insert v₀ (s.erase v₀) := (Finset.insert_erase (Finset.mem_insert_self v₀ t)).symm
  rw [hs_split, Finset.prod_insert (Finset.notMem_erase v₀ s), hmul_prime]
  obtain ⟨h1, hp0⟩ := hrest (s.erase v₀) (Finset.notMem_erase v₀ s)
  rw [h1, hp0, hF1 v₀]
  ring

private lemma card_point_map_equiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    Nat.card (W.map e.toRingHom).toAffine.Point = Nat.card W.toAffine.Point := by
  have hinj : Function.Injective e.toRingHom := e.injective
  refine Nat.card_congr
    { toFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (e.symm x) (e.symm y) (by
            rw [← W.toAffine.map_nonsingular hinj]
            simpa using h)
      invFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (e x) (e y) ((W.toAffine.map_nonsingular hinj x y).mpr h)
      left_inv := fun P => by cases P <;> simp
      right_inv := fun P => by cases P <;> simp }

private lemma equation_fwd {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) (h : (C • W).toAffine.Equation x y) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) := by
  rw [WeierstrassCurve.Affine.equation_iff'] at h ⊢
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val] at h
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hmul : (C.u : F) ^ 6 *
      (y ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
        (x ^ 3 + (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
            3 * C.r ^ 2 - 2 * C.s * C.t) * x +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
            C.t ^ 2 - C.r * C.t * W.a₁))) = 0 := by
    rw [h, mul_zero]
  rw [← hmul]
  field_simp [hu]
  ring

private lemma card_point_variableChange_of_isElliptic {F : Type*} [Field F]
    (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  haveI : (C • W).IsElliptic := inferInstance
  have heq_bwd : ∀ x y : F, W.toAffine.Equation x y →
      (C • W).toAffine.Equation (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
        (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) := by
    intro x y h
    have hinv := equation_fwd (C • W) C⁻¹ x y (by rwa [inv_smul_smul])
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    convert hinv using 1 <;>
    · simp only [WeierstrassCurve.VariableChange.inv_def, Units.val_inv_eq_inv_val]
      field_simp [hu]
      ring
  refine Nat.card_congr
    { toFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
            ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
            (W.toAffine.equation_iff_nonsingular.mp
              (equation_fwd W C x y ((C • W).toAffine.equation_iff_nonsingular.mpr h)))
      invFun := fun P =>
        match P with
        | .zero => .zero
        | .some x y h => .some (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
            (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t))
            ((C • W).toAffine.equation_iff_nonsingular.mp
              (heq_bwd x y (W.toAffine.equation_iff_nonsingular.mpr h)))
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> (field_simp [hu]; ring)
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          constructor <;> (field_simp [hu]; ring) }

private lemma variableChange_integral_of_integral_val_le_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) (C : VariableChange K)
    [hW : W.IsIntegral R] [hCW : (C • W).IsIntegral R]
    (hu : valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) ≤ 1) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) C.r ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.s ≤ 1 ∧
      valuation K (IsDiscreteValuationRing.maximalIdeal R) C.t ≤ 1 := by
  let val : Valuation K (WithZero (Multiplicative ℤ)) :=
    valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hmem : ∀ a : K, (∃ x : R, algebraMap R K x = a) → val a ≤ 1 := by
    rintro a ⟨x, rfl⟩
    exact valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) x
  have ha1 : val W.a₁ ≤ 1 := hmem _ ⟨(W.integralModel R).a₁, integralModel_a₁_eq R W⟩
  have ha2 : val W.a₂ ≤ 1 := hmem _ ⟨(W.integralModel R).a₂, integralModel_a₂_eq R W⟩
  have ha3 : val W.a₃ ≤ 1 := hmem _ ⟨(W.integralModel R).a₃, integralModel_a₃_eq R W⟩
  have ha4 : val W.a₄ ≤ 1 := hmem _ ⟨(W.integralModel R).a₄, integralModel_a₄_eq R W⟩
  have ha6 : val W.a₆ ≤ 1 := hmem _ ⟨(W.integralModel R).a₆, integralModel_a₆_eq R W⟩
  have ha1' : val (C • W).a₁ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₁, integralModel_a₁_eq R (C • W)⟩
  have ha2' : val (C • W).a₂ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₂, integralModel_a₂_eq R (C • W)⟩
  have ha3' : val (C • W).a₃ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₃, integralModel_a₃_eq R (C • W)⟩
  have ha4' : val (C • W).a₄ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₄, integralModel_a₄_eq R (C • W)⟩
  have ha6' : val (C • W).a₆ ≤ 1 := hmem _ ⟨((C • W).integralModel R).a₆, integralModel_a₆_eq R (C • W)⟩
  have hmul_le : ∀ n : ℕ, ∀ x : K, val x ≤ 1 → val ((C.u : K) ^ n * x) ≤ 1 := by
    intro n x hx; rw [map_mul, map_pow]; exact mul_le_one' (pow_le_one₀ zero_le' hu) hx
  have heq1 : val (W.a₁ + 2 * C.s) ≤ 1 := by
    have h : (C.u : K) * (C • W).a₁ = W.a₁ + 2 * C.s := by
      simp [WeierstrassCurve.variableChange_a₁, ← mul_assoc]
    rw [← h]; simpa using hmul_le 1 _ ha1'
  have heq2 : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) ≤ 1 := by
    have h : (C.u : K) ^ 2 * (C • W).a₂ = W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2 := by
      simp only [WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 2 _ ha2'
  have heq3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 3 * (C • W).a₃ = W.a₃ + C.r * W.a₁ + 2 * C.t := by
      simp only [WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 3 _ ha3'
  have heq4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
      3 * C.r ^ 2 - 2 * C.s * C.t) ≤ 1 := by
    have h : (C.u : K) ^ 4 * (C • W).a₄ = W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
        (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
      simp only [WeierstrassCurve.variableChange_a₄, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 4 _ ha4'
  have heq6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
      C.r * C.t * W.a₁) ≤ 1 := by
    have h : (C.u : K) ^ 6 * (C • W).a₆ = W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
        C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁ := by
      simp only [WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
    rw [← h]; exact hmul_le 6 _ ha6'
  have h2le : val (2 : K) ≤ 1 := hmem _ ⟨(2 : R), map_ofNat _ 2⟩
  have h3le : val (3 : K) ≤ 1 := hmem _ ⟨(3 : R), map_ofNat _ 3⟩
  have hadd_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a + b) < val c :=
    fun {a b _} ha hb => (val.map_add a b).trans_lt (max_lt ha hb)
  have hsub_lt : ∀ {a b c : K}, val a < val c → val b < val c → val (a - b) < val c :=
    fun {a b _} ha hb => (val.map_sub a b).trans_lt (max_lt ha hb)
  have hs_le_r : val C.s > 1 → val C.s ^ 2 ≤ val C.r := by
    intro hs; by_contra hlt; push Not at hlt
    have h1 : val (3 * C.r) < val (C.s ^ 2) := by
      rw [map_mul, map_pow]; exact (mul_le_of_le_one_left zero_le' h3le).trans_lt hlt
    have h2 : val (W.a₂ - C.s * W.a₁) < val (C.s ^ 2) := by
      refine hsub_lt (ha2.trans_lt (by rw [map_pow]; exact one_lt_pow₀ hs (by norm_num))) ?_
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans hs) hs)
    have hsum : val (W.a₂ - C.s * W.a₁ + 3 * C.r) < val (-(C.s ^ 2)) := by
      rw [Valuation.map_neg]; exact hadd_lt h2 h1
    have hdom : val (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) = val (C.s ^ 2) := by
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right val hsum, Valuation.map_neg]
    rw [hdom, map_pow] at heq2; exact not_lt_of_ge heq2 (one_lt_pow₀ hs (by norm_num))
  have ht_le_r : val C.t > 1 → val C.t ^ 2 ≤ val C.r ^ 3 := by
    intro ht; by_contra hlt; push Not at hlt
    have hr_lt_t : val C.r < val C.t := by
      by_contra hge; push Not at hge
      have h3 : val C.t ^ 3 ≤ val C.r ^ 3 := pow_le_pow_left' hge 3
      have h23 : val C.t ^ 2 < val C.t ^ 3 := pow_lt_pow_right₀ ht (by norm_num)
      exact not_lt_of_ge (h23.le.trans h3) hlt
    have h_a6 : val W.a₆ < val (C.t ^ 2) := ha6.trans_lt (by rw [map_pow]; exact one_lt_pow₀ ht (by norm_num))
    have h_ra4 : val (C.r * W.a₄) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha4).trans_lt
        (hr_lt_t.trans (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht))
    have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_right zero_le' ha2).trans_lt (pow_lt_pow_left₀ hr_lt_t zero_le' (by norm_num))
    have h_r3 : val (C.r ^ 3) < val (C.t ^ 2) := by rw [map_pow, map_pow]; exact hlt
    have h_ta3 : val (C.t * W.a₃) < val (C.t ^ 2) := by
      rw [map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (lt_mul_of_one_lt_right (zero_lt_one.trans ht) ht)
    have h_rta1 : val (C.r * C.t * W.a₁) < val (C.t ^ 2) := by
      rw [map_mul, map_mul, map_pow, sq]
      exact (mul_le_of_le_one_right zero_le' ha1).trans_lt (mul_lt_mul_of_pos_right hr_lt_t (zero_lt_one.trans ht))
    have hrest : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
        C.r * C.t * W.a₁) < val (-(C.t ^ 2)) := by
      rw [Valuation.map_neg]
      exact hsub_lt (hsub_lt (hadd_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_r3) h_ta3) h_rta1
    have hrew : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
        C.r * C.t * W.a₁ =
        (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.r * C.t * W.a₁) +
          (-(C.t ^ 2)) := by ring
    rw [hrew, Valuation.map_add_eq_of_lt_right val hrest, Valuation.map_neg, map_pow] at heq6
    exact not_lt_of_ge heq6 (one_lt_pow₀ ht (by norm_num))
  have hr : val C.r ≤ 1 := by
    by_contra hr_gt; push Not at hr_gt
    have hs_sq_le : val C.s ^ 2 ≤ val C.r := by
      by_cases hs : val C.s > 1
      · exact hs_le_r hs
      · push Not at hs; exact (pow_le_one₀ zero_le' hs).trans hr_gt.le
    have ht_sq_le : val C.t ^ 2 ≤ val C.r ^ 3 := by
      by_cases ht : val C.t > 1
      · exact ht_le_r ht
      · push Not at ht; exact (pow_le_one₀ zero_le' ht).trans (one_lt_pow₀ hr_gt (by norm_num)).le
    by_cases h3unit : val (3 : K) = 1
    · have h2lt : val (2 : K) < 1 ∨ val (2 : K) = 1 := lt_or_eq_of_le h2le
      have h_2st : val (2 * C.s * C.t) < val (3 * C.r ^ 2) := by
        rw [map_mul, map_mul, map_mul, map_pow, h3unit, one_mul]
        rcases h2lt with h2l | h2e
        · have hst2 : (val C.s * val C.t) ^ 2 ≤ (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ val C.r * val C.r ^ 3 := mul_le_mul' hs_sq_le ht_sq_le
              _ = val C.r ^ 4 := by rw [← pow_succ']
          have hst : val C.s * val C.t ≤ val C.r ^ 2 := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge hst2 (pow_lt_pow_left₀ hgt zero_le' (by norm_num))
          calc val (2 : K) * val C.s * val C.t = val (2 : K) * (val C.s * val C.t) := mul_assoc _ _ _
            _ ≤ val (2 : K) * val C.r ^ 2 := mul_le_mul_of_nonneg_left hst zero_le'
            _ < 1 * val C.r ^ 2 := mul_lt_mul_of_pos_right h2l (pow_pos (zero_lt_one.trans hr_gt) 2)
            _ = val C.r ^ 2 := one_mul _
        · have hs1 : val C.s ≤ 1 := by
            by_contra hs_gt; push Not at hs_gt
            have h2s : val (2 * C.s) = val C.s := by rw [map_mul, h2e, one_mul]
            have hlt_a1 : val W.a₁ < val (2 * C.s) := by rw [h2s]; exact ha1.trans_lt hs_gt
            have hdom : val (W.a₁ + 2 * C.s) = val (2 * C.s) :=
              Valuation.map_add_eq_of_lt_right val hlt_a1
            rw [hdom, h2s] at heq1; exact not_lt_of_ge heq1 hs_gt
          have hst2 : (val C.s * val C.t) ^ 2 < (val C.r ^ 2) ^ 2 := by
            rw [mul_pow, ← pow_mul]
            calc val C.s ^ 2 * val C.t ^ 2 ≤ 1 * val C.r ^ 3 :=
                  mul_le_mul' (pow_le_one₀ zero_le' hs1) ht_sq_le
              _ = val C.r ^ 3 := one_mul _
              _ < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
          have hst : val C.s * val C.t < val C.r ^ 2 := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (pow_le_pow_left' hge 2) hst2
          rw [h2e, one_mul]; exact hst
      have h3r2 : val (3 * C.r ^ 2) = val C.r ^ 2 := by rw [map_mul, map_pow, h3unit, one_mul]
      have hs_lt_r : val C.s < val C.r := by
        by_contra hge; push Not at hge
        have : val C.r ^ 2 ≤ val C.s ^ 2 := pow_le_pow_left' hge 2
        have hlt : val C.r < val C.r ^ 2 := by
          simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)
        exact not_lt_of_ge (this.trans hs_sq_le) hlt
      have ht_lt_r2 : val C.t < val C.r ^ 2 := by
        by_contra hge; push Not at hge
        have : val C.r ^ 4 ≤ val C.t ^ 2 := by have := pow_le_pow_left' hge 2; rwa [← pow_mul] at this
        have hlt : val C.r ^ 3 < val C.r ^ 4 := pow_lt_pow_right₀ hr_gt (by norm_num)
        exact not_lt_of_ge (this.trans ht_sq_le) hlt
      have hrs_lt_r2 : val (C.r * C.s) < val C.r ^ 2 := by
        rw [map_mul, sq]; exact mul_lt_mul_of_pos_left hs_lt_r (zero_lt_one.trans hr_gt)
      have h_a4 : val W.a₄ < val (3 * C.r ^ 2) := by
        rw [h3r2]; exact ha4.trans_lt (one_lt_pow₀ hr_gt (by norm_num))
      have h_sa3 : val (C.s * W.a₃) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha3).trans_lt
          (hs_lt_r.trans (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_2ra2 : val (2 * C.r * W.a₂) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha2).trans_lt
          ((mul_le_of_le_one_left zero_le' h2le).trans_lt
            (by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 2)))
      have h_ta1 : val ((C.t + C.r * C.s) * W.a₁) < val (3 * C.r ^ 2) := by
        rw [h3r2, map_mul]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((val.map_add C.t (C.r * C.s)).trans_lt (max_lt ht_lt_r2 hrs_lt_r2))
      have hrest4 : val (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ -
          2 * C.s * C.t) < val (3 * C.r ^ 2) :=
        hsub_lt (hsub_lt (hadd_lt (hsub_lt h_a4 h_sa3) h_2ra2) h_ta1) h_2st
      have hrew4 : W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 -
          2 * C.s * C.t =
          (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ - 2 * C.s * C.t) +
            3 * C.r ^ 2 := by ring
      rw [hrew4, Valuation.map_add_eq_of_lt_right val hrest4, h3r2] at heq4
      exact not_lt_of_ge heq4 (one_lt_pow₀ hr_gt (by norm_num))
    · have h3lt : val (3 : K) < 1 := lt_of_le_of_ne h3le h3unit
      have h2unit : val (2 : K) = 1 := by
        refine le_antisymm h2le (le_of_not_gt fun h2lt => ?_)
        have h1lt : val (1 : K) < 1 := by
          have : (1 : K) = 3 - 2 := by norm_num
          rw [this]; exact (val.map_sub (3 : K) (2 : K)).trans_lt (max_lt h3lt h2lt)
        exact h1lt.ne (map_one val)
      have ht_le_r1 : val C.t ≤ val C.r := by
        by_contra ht_gt; push Not at ht_gt
        have h2t : val (2 * C.t) = val C.t := by rw [map_mul, h2unit, one_mul]
        have h_a3 : val W.a₃ < val (2 * C.t) := by rw [h2t]; exact ha3.trans_lt (hr_gt.trans ht_gt)
        have h_ra1 : val (C.r * W.a₁) < val (2 * C.t) := by
          rw [h2t, map_mul]; exact (mul_le_of_le_one_right zero_le' ha1).trans_lt ht_gt
        have hrest3 : val (W.a₃ + C.r * W.a₁) < val (2 * C.t) := hadd_lt h_a3 h_ra1
        have hdom3 : val (W.a₃ + C.r * W.a₁ + 2 * C.t) = val (2 * C.t) :=
          Valuation.map_add_eq_of_lt_right val hrest3
        rw [hdom3, h2t] at heq3; exact not_lt_of_ge heq3 (hr_gt.trans ht_gt)
      have hr3 : val (C.r ^ 3) = val C.r ^ 3 := map_pow val C.r 3
      have hr13 : val C.r < val C.r ^ 3 := by simpa using pow_lt_pow_right₀ hr_gt (by norm_num : 1 < 3)
      have hr23 : val C.r ^ 2 < val C.r ^ 3 := pow_lt_pow_right₀ hr_gt (by norm_num)
      have h_a6 : val W.a₆ < val (C.r ^ 3) := ha6.trans_lt (by rw [hr3]; exact one_lt_pow₀ hr_gt (by norm_num))
      have h_ra4 : val (C.r * W.a₄) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha4).trans_lt hr13
      have h_r2a2 : val (C.r ^ 2 * W.a₂) < val (C.r ^ 3) := by
        rw [map_mul, map_pow, hr3]; exact (mul_le_of_le_one_right zero_le' ha2).trans_lt hr23
      have h_ta3 : val (C.t * W.a₃) < val (C.r ^ 3) := by
        rw [map_mul, hr3]; exact (mul_le_of_le_one_right zero_le' ha3).trans_lt (ht_le_r1.trans_lt hr13)
      have h_t2 : val (C.t ^ 2) < val (C.r ^ 3) := by
        rw [map_pow, hr3]; exact (pow_le_pow_left' ht_le_r1 2).trans_lt hr23
      have h_rta1 : val (C.r * C.t * W.a₁) < val (C.r ^ 3) := by
        rw [map_mul, map_mul, hr3]
        exact (mul_le_of_le_one_right zero_le' ha1).trans_lt
          ((mul_le_mul_of_nonneg_left ht_le_r1 zero_le').trans_lt (by rwa [← sq]))
      have hrest6 : val (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁) < val (C.r ^ 3) :=
        hsub_lt (hsub_lt (hsub_lt (hadd_lt (hadd_lt h_a6 h_ra4) h_r2a2) h_ta3) h_t2) h_rta1
      have hrew6 : W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ - C.t ^ 2 -
          C.r * C.t * W.a₁ =
          (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ - C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁) +
            C.r ^ 3 := by ring
      rw [hrew6, Valuation.map_add_eq_of_lt_right val hrest6, hr3] at heq6
      exact not_lt_of_ge heq6 (one_lt_pow₀ hr_gt (by norm_num))
  have hs : val C.s ≤ 1 := by
    by_contra hs_gt; push Not at hs_gt
    exact not_lt_of_ge ((hs_le_r hs_gt).trans hr) (one_lt_pow₀ hs_gt (by norm_num))
  have ht : val C.t ≤ 1 := by
    by_contra ht_gt; push Not at ht_gt
    exact not_lt_of_ge ((ht_le_r ht_gt).trans (pow_le_one₀ zero_le' hr)) (one_lt_pow₀ ht_gt (by norm_num))
  exact ⟨hr, hs, ht⟩

end GoodPrimePointCount

open WeierstrassCurve

set_option maxHeartbeats 1300000 in
private lemma point_count :
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
      (W.baseChange ℚ).LFunction p =
        (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
  classical
  intro W hΔ p hp hndvd
  let p' : Nat.Primes := ⟨p, hp⟩
  let v₀ : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p'
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v₀
  have hqp : (q : ℕ) = p := by
    change ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ))
      ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p') : ℕ) = p
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).apply_symm_apply p']
  let : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hv₀_card : Nat.card (IsLocalRing.ResidueField (v₀.adicCompletionIntegers ℚ)) = p := by
    rw [GoodPrimePointCount.residueField_card_eq_prime v₀, hqp]
  have hL_eval : (W.baseChange ℚ).LFunction p =
      ((W.baseChange ℚ).baseChange (v₀.adicCompletion ℚ)).localEulerFactor
        (v₀.adicCompletionIntegers ℚ) p :=
    GoodPrimePointCount.eval_LFunction_at_prime (W.baseChange ℚ) hp v₀ hv₀_card
  let R := v₀.adicCompletionIntegers ℚ
  let K := v₀.adicCompletion ℚ
  let WK : WeierstrassCurve K := (W.baseChange ℚ).baseChange K
  let Wmin : WeierstrassCurve K := WK.minimal R
  have hIntWK : WK.IsIntegral R := by
    refine WeierstrassCurve.isIntegral_of_exists_lift R
      ⟨(W.a₁ : R), ?_⟩ ⟨(W.a₂ : R), ?_⟩ ⟨(W.a₃ : R), ?_⟩ ⟨(W.a₄ : R), ?_⟩ ⟨(W.a₆ : R), ?_⟩
    all_goals simp [WK, WeierstrassCurve.baseChange]
  let e₁ : R ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v₀).toRingEquiv
  let e : IsLocalRing.ResidueField R ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  have hWK_Δ : WK.Δ = algebraMap R K (W.Δ : R) := by
    simp [WK, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
  have hval_WK : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) WK.Δ = 1 := by
    rw [hWK_Δ]
    refine le_antisymm (IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _)
      (le_of_not_gt fun hlt => ?_)
    have hmem : (W.Δ : R) ∈ IsLocalRing.maximalIdeal R :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
        (IsDiscreteValuationRing.maximalIdeal R) (W.Δ : R)).mp hlt
    have hres : IsLocalRing.residue R (W.Δ : R) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    have hz : (W.Δ : ZMod q) = 0 := by
      have h0 : e (IsLocalRing.residue R (W.Δ : R)) = 0 := by rw [hres, map_zero]
      simpa using h0
    have hdvd : ((q : ℕ) : ℤ) ∣ W.Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ q).mp hz
    rw [hqp] at hdvd
    exact hndvd hdvd
  let C : WeierstrassCurve.VariableChange K := (WK.exists_isMinimal R).choose
  have hCW : C • WK = Wmin := rfl
  have hWmin_min : Wmin.IsMinimal R := inferInstance
  have hCW_int : (C • WK).IsIntegral R := by rw [hCW]; infer_instance
  have hval_min : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) Wmin.Δ = 1 := by
    have hle : WeierstrassCurve.valuation_Δ_aux R WK ≤ WeierstrassCurve.valuation_Δ_aux R Wmin := by
      have hCinv : C⁻¹ • Wmin = WK := by rw [← hCW, inv_smul_smul]
      by_cases h : WeierstrassCurve.valuation_Δ_aux R Wmin ≤ WeierstrassCurve.valuation_Δ_aux R WK
      · simpa only [one_smul, hCinv] using
          hWmin_min.val_Δ_maximal.2 (show (C⁻¹ • Wmin).IsIntegral R by rw [hCinv]; exact hIntWK)
            (by simpa only [one_smul, hCinv] using h)
      · exact le_of_not_ge h
    have hle' : (WeierstrassCurve.valuation_Δ_aux R WK : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux R Wmin : WithZero (Multiplicative ℤ)) := hle
    rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R WK,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R Wmin, hval_WK] at hle'
    exact le_antisymm (by
      rw [← WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral R Wmin]
      exact (WeierstrassCurve.valuation_Δ_aux R Wmin).2) hle'
  have hgood : Wmin.HasGoodReduction R := { toIsMinimal := hWmin_min, goodReduction := hval_min }
  have hu_inv_val : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
    have hmul : (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) ^ 12 = 1 := by
      have h := congrArg (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R)) (show Wmin.Δ = ((C.u⁻¹ : Kˣ) : K) ^ 12 * WK.Δ by
          rw [← hCW, WeierstrassCurve.variableChange_Δ])
      rw [hval_min, map_mul, map_pow, hval_WK, mul_one] at h
      exact h.symm
    rcases lt_trichotomy (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K)) 1 with hlt | heq | hgt
    · exact absurd hmul (pow_lt_one₀ zero_le' hlt (by norm_num)).ne
    · exact heq
    · exact absurd hmul (one_lt_pow₀ hgt (by norm_num)).ne'
  have hu_val : IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
    have hprod : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) *
        IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) ((C.u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [hu_inv_val, mul_one] at hprod
  have hCrst := GoodPrimePointCount.variableChange_integral_of_integral_val_le_one
    (R := R) WK C hu_val.le
  obtain ⟨uR, huR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_val.le
  obtain ⟨uInvR, huInvR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu_inv_val.le
  obtain ⟨rR, hrR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.1
  obtain ⟨sR, hsR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.2.1
  obtain ⟨tR, htR⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hCrst.2.2
  have huUnit : uR * uInvR = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, huR, huInvR, Units.mul_inv]
  let uUnit : Rˣ := ⟨uR, uInvR, huUnit, by rw [mul_comm]; exact huUnit⟩
  let CR : WeierstrassCurve.VariableChange R := ⟨uUnit, rR, sR, tR⟩
  let CRes : WeierstrassCurve.VariableChange (IsLocalRing.ResidueField R) :=
    CR.map (IsLocalRing.residue R)
  have hWmin_int_eq : Wmin.integralModel R = CR • (W.map (Int.castRingHom R)) := by
    have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
    have hbase : (Wmin.integralModel R).baseChange K = (CR • (W.map (Int.castRingHom R))).baseChange K := by
      rw [WeierstrassCurve.baseChange_integralModel_eq, WeierstrassCurve.baseChange,
        ← WeierstrassCurve.map_variableChange, ← hCW]
      have hCRK : CR.map (algebraMap R K) = C := by
        apply WeierstrassCurve.VariableChange.ext
        · exact Units.ext huR
        · exact hrR
        · exact hsR
        · exact htR
      have hWK_eq : (W.map (Int.castRingHom R)).map (algebraMap R K) = WK := by
        apply WeierstrassCurve.ext <;> simp [WK, WeierstrassCurve.baseChange]
      rw [hCRK, hWK_eq]
    apply WeierstrassCurve.ext
    · exact hinj (congrArg WeierstrassCurve.a₁ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₂ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₃ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₄ hbase)
    · exact hinj (congrArg WeierstrassCurve.a₆ hbase)
  have hred_eq : Wmin.reduction R = CRes • ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)) := by
    unfold WeierstrassCurve.reduction
    rw [hWmin_int_eq, ← WeierstrassCurve.map_variableChange]
  have hred_ell : ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)).IsElliptic := by
    have h1 : (Wmin.reduction R).IsElliptic :=
      (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
    rw [hred_eq] at h1
    have h2 : (CRes⁻¹ • (CRes • ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)))).IsElliptic :=
      inferInstance
    rwa [inv_smul_smul] at h2
  have hcard_eq : Nat.card (Wmin.reduction R).toAffine.Point =
      Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    haveI : Fact p.Prime := ⟨hp⟩
    rw [hred_eq, GoodPrimePointCount.card_point_variableChange_of_isElliptic]
    let e' : IsLocalRing.ResidueField R ≃+* ZMod p := e.trans (ZMod.ringEquivCongr hqp)
    have hmap : ((W.map (Int.castRingHom R)).map (IsLocalRing.residue R)).map e'.toRingHom =
        W.map (Int.castRingHom (ZMod p)) := by
      apply WeierstrassCurve.ext <;> simp [e', e]
    rw [← GoodPrimePointCount.card_point_map_equiv e', hmap]
  have hpoly : WK.localPolynomial R =
      1 - Polynomial.C ((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) *
        Polynomial.X + Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
    unfold WeierstrassCurve.localPolynomial
    rw [if_pos hgood, hv₀_card, hcard_eq]
  rw [hL_eval]
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  rw [hpoly, hv₀_card]
  have hofP : ArithmeticFunction.ofPowerSeries p
      (PowerSeries.invOfUnit ((1 - Polynomial.C ((p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1) p =
      (PowerSeries.invOfUnit ((1 - Polynomial.C ((p : ℤ) + 1 -
        (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) * Polynomial.X +
        Polynomial.C (p : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1).coeff 1 := by
    simpa [pow_one] using ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt _ 1
  rw [hofP, GoodPrimePointCount.coeff_one_invOfUnit_quad]

namespace Eventual

open WeierstrassCurve IsDedekindDomain NumberField

/-- A finite subgroup has integral affine coordinates above every sufficiently
large rational prime. Bound the residue characteristics of all exceptional places. -/
theorem integral (L : Type) [Field L] (W : WeierstrassCurve L) [NumberField L]
    [DecidableEq L] (T : AddSubgroup W.toAffine.Point) [Finite T] :
    ∃ B : ℕ, ∀ q : ℕ, q.Prime → B < q →
      ∀ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)})),
      ∀ x y : L, ∀ h : W.toAffine.Nonsingular x y,
        Affine.Point.some _ _ h ∈ T → w.valuation L x ≤ 1 ∧ w.valuation L y ≤ 1 := by
  let coords : W.toAffine.Point → L × L
    | .zero => (0, 0)
    | .some x y _ => (x, y)
  let bad (P : T) := HeightOneSpectrum.Support (𝓞 L) (coords P.val).1 ∪
    HeightOneSpectrum.Support (𝓞 L) (coords P.val).2
  have hf : (⋃ P : T, bad P).Finite := Set.finite_iUnion fun P =>
    (HeightOneSpectrum.Support.finite (𝓞 L) (coords P.val).1).union
      (HeightOneSpectrum.Support.finite (𝓞 L) (coords P.val).2)
  let p (w : HeightOneSpectrum (𝓞 L)) := ringChar (𝓞 L ⧸ w.asIdeal)
  obtain ⟨B, hB⟩ := Set.finite_iff_bddAbove.mp (hf.image p)
  refine ⟨B, ?_⟩
  intro q hq hb w hw x y h hm
  have he : p w = q := by
    apply CharP.ringChar_of_prime_eq_zero hq
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal) q, Ideal.Quotient.eq_zero_iff_mem]
    have hx := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(q : ℤ)}) (q : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_natCast] at hx
    exact hx
  let P : T := ⟨Affine.Point.some x y h, hm⟩
  have hg : w ∉ bad P := fun ha =>
    hb.not_ge (hB ⟨w, Set.mem_iUnion.mpr ⟨P, ha⟩, he⟩)
  change ¬ (1 < w.valuation L x ∨ 1 < w.valuation L y) at hg
  simpa only [not_or, not_lt] using hg

end Eventual

namespace ValRes

open NumberField IsDedekindDomain

theorem specialise (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [NumberField L]
    [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] [Finite (𝓞 L ⧸ w.asIdeal)] :
    let R : Subring L := (w.valuation L).valuationSubring.toSubring
    let σ := arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    ∃ φ : R →+* AlgebraicClosure (ZMod p), (∀ x : L, IsIntegral R x → x ∈ R) ∧
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p := by
  intro R σ
  have hi (x : L) (hx : IsIntegral R x) : x ∈ R :=
    (Valuation.integer.integers (w.valuation L)).mem_of_integral hx
  suffices h : ∃ φ : R →+* AlgebraicClosure (ZMod p),
      ∀ x y : R, (y : L) = σ (x : L) → φ y = φ x ^ p by
    obtain ⟨φ, hφ⟩ := h
    exact ⟨φ, hi, hφ⟩
  change ∃ φ : (w.valuation L).valuationSubring →+* AlgebraicClosure (ZMod p),
    ∀ x y : (w.valuation L).valuationSubring, (y : L) = σ (x : L) → φ y = φ x ^ p
  rw [← w.valuationSubringAtPrime_eq_valuationSubring (K := L)]
  let V := w.valuationSubringAtPrime L
  let k := 𝓞 L ⧸ w.asIdeal
  letI : Field k := Ideal.Quotient.field w.asIdeal
  let q : 𝓞 L →+* k := Ideal.Quotient.mk w.asIdeal
  have hpm : (p : 𝓞 L) ∈ w.asIdeal := by
    have h := (Ideal.mem_of_liesOver w.asIdeal (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_natCast] using h
  haveI : CharP k p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast q p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpm
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  let ι : k →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  let f : 𝓞 L →+* AlgebraicClosure (ZMod p) := ι.toRingHom.comp q
  have hd (d : w.asIdeal.primeCompl) : IsUnit (f d) := by
    apply isUnit_iff_ne_zero.mpr
    change ι (q d) ≠ 0
    intro h
    have hz : q d = 0 := ι.injective (h.trans (map_zero ι).symm)
    exact d.property (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hp : Nat.card (ℤ ⧸ w.asIdeal.under ℤ) = p := by
    rw [← Ideal.over_def w.asIdeal (Ideal.span {(p : ℤ)}),
      Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hf (a : 𝓞 L) : f (σ • a) = f a ^ p := by
    have hσ : IsArithFrobAt ℤ σ w.asIdeal :=
      IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) w.asIdeal
    have ht := hσ a
    rw [hp] at ht
    change σ • a - a ^ p ∈ w.asIdeal at ht
    have he : q (σ • a) = q (a ^ p) := Ideal.Quotient.eq.mpr ht
    change ι (q (σ • a)) = ι (q a) ^ p
    rw [he, map_pow, map_pow]
  let φ : V →+* AlgebraicClosure (ZMod p) := IsLocalization.lift hd
  let j := algebraMap (𝓞 L) V
  have hj (a : 𝓞 L) : φ (j a) = f a := IsLocalization.lift_eq (S := V) hd a
  refine ⟨φ, ?_⟩
  intro x y hxy
  obtain ⟨⟨a, d⟩, h⟩ := IsLocalization.surj w.asIdeal.primeCompl x
  change x * j d = j a at h
  have hy : y * j (σ • (d : 𝓞 L)) = j (σ • a) := by
    apply Subtype.ext
    have hL : (x : L) * ((d : 𝓞 L) : L) = (a : L) := congrArg (fun z : V => (z : L)) h
    change (y : L) * σ ((d : 𝓞 L) : L) = σ (a : L)
    rw [hxy, ← map_mul, hL]
  have e₁ := congrArg φ h
  have e₂ := congrArg φ hy
  rw [map_mul, hj, hj] at e₁
  rw [map_mul, hj, hj, hf, hf] at e₂
  apply mul_right_cancel₀ (pow_ne_zero p (hd d).ne_zero)
  rw [e₂, ← mul_pow, e₁]

end ValRes

/-!
# Reduction of integral subgroups on a smooth Weierstrass cubic

The abscissa of the sum gives a monic quadratic for the slope. Two
polynomial identities for this integral slope survive arbitrary reduction.
At coincident abscissae the first identity identifies the ordinates and
the second gives the tangent, since the reduced point is smooth.
-/

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · simpa only [map_mul, map_sub, map_add, map_pow] using! congrArg φ hr.2

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_some (hd : (W.map φ).Δ ≠ 0) (x y : R)
    (a : (W.map R.subtype).Nonsingular x y) :
    (W.map φ).Nonsingular (φ x) (φ y) := by
  have he : W.Equation x y := (W.map_equation R.subtype_injective x y).mp a.1
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (he.map φ)

private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  have eqK := Affine.nonsingular_add a c hv
  have eqL := Affine.nonsingular_add b d hv'
  have hx : (W.map R.subtype).addX x z m = R.subtype (W.addX x z r) :=
    Affine.map_addX (W' := W) R.subtype x z r
  have hy : (W.map R.subtype).addY x z y m = R.subtype (W.addY x z y r) :=
    Affine.map_addY (W' := W) R.subtype x y z r
  have eK : (W.map R.subtype).Nonsingular (R.subtype (W.addX x z r)) (R.subtype (W.addY x z y r)) :=
    by rw [← hx, ← hy]; exact eqK
  have eL : (W.map φ).Nonsingular (φ (W.addX x z r)) (φ (W.addY x z y r)) := by
    rw [← Affine.map_addX, ← Affine.map_addY, ← he]
    exact eqL
  refine Or.inr ⟨W.addX x z r,W.addY x z y r,eK,eL,?_,?_⟩
  · erw [Affine.Point.some.injEq]
    exact ⟨hx,hy⟩
  · rw [Affine.Point.some.injEq, he, Affine.map_addX, Affine.map_addY]
    exact ⟨rfl,rfl⟩

private theorem lift_points (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R) (hd : (W.map φ).Δ ≠ 0)
    (T : AddSubgroup (W.map R.subtype).Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      Affine.Point.some _ _ a ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ (W.map φ).Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        P.val = Affine.Point.some _ _ a →
          ∃ b : (W.map φ).Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ b := by
  have hred (P : T) : ∃ Q, Red W φ P.val Q := by
    cases he : P.val with
    | zero => exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
    | some x y a =>
      obtain ⟨hx,hy⟩ := hc x y a (he ▸ P.property)
      have b := red_some hd ⟨x,hx⟩ ⟨y,hy⟩ a
      exact ⟨Affine.Point.some _ _ b, Or.inr ⟨⟨x,hx⟩,⟨y,hy⟩,a,b,rfl,rfl⟩⟩
  choose f hf using hred
  let r : T →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨rfl,rfl⟩)
      map_add' := by
        intro P Q
        apply red_unique (hf (P + Q))
        apply red_add hi (hf P) (hf Q)
        intro x y a he
        exact (hc x y a (he ▸ T.add_mem P.property Q.property)).1 }
  refine ⟨r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro P e
    rcases hf P with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext h
    · change f P = 0 at e
      rw [h] at e
      cases e
  · intro P x y a he
    have b := red_some hd x y a
    exact ⟨b, red_unique (hf P) (Or.inr ⟨x,y,a,b,he,rfl⟩)⟩

end IntegralSubgroup

open WeierstrassCurve

open IsDedekindDomain NumberField

private lemma reduce (K L : Type) [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (R : Subring K) (φ : R →+* L) (hi : ∀ x : K, _root_.IsIntegral R x → x ∈ R)
    (W : WeierstrassCurve ℤ) (U : WeierstrassCurve K) (V : WeierstrassCurve L)
    (hu : U = W.baseChange K) (hv : V = W.baseChange L) (hd : V.Δ ≠ 0)
    (T : AddSubgroup U.toAffine.Point)
    (coords : ∀ x y : K, ∀ h : U.toAffine.Nonsingular x y,
      Affine.Point.some x y h ∈ T → x ∈ R ∧ y ∈ R) :
    ∃ r : T →+ V.toAffine.Point, Function.Injective r ∧
      ∀ (P : T) (x y : R) (h : U.toAffine.Nonsingular (x : K) (y : K)),
        P.val = Affine.Point.some _ _ h →
          ∃ h' : V.toAffine.Nonsingular (φ x) (φ y), r P = Affine.Point.some _ _ h' := by
  subst U V
  have hK : (W.baseChange R).map R.subtype = W.baseChange K := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
  have hL : (W.baseChange R).map φ = W.baseChange L := by
    unfold WeierstrassCurve.baseChange
    rw [map_map]
    congr 1
    exact Subsingleton.elim _ _
  revert hd T coords
  rw [← hK, ← hL]
  intro S hh hD
  exact IntegralSubgroup.lift_points (W.baseChange R).toAffine φ hi hD S hh

set_option maxHeartbeats 1200000 in
theorem prove : TorsionOrbit.H3 := by
  classical
  intro W hΔ E L _ _ _ _ T _
  obtain ⟨B,hB⟩ := Eventual.integral L (E.baseChange L) T
  refine ⟨max B W.Δ.natAbs, ?_⟩
  intro p hp hb Q hQ hqQ hfin σ V K F
  have hgood : ¬ (p : ℤ) ∣ W.Δ := by
    intro hd
    have hn : p ∣ W.Δ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ) hn).not_gt (by omega)
  have hne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ) ≠ 0)) Q
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q,hQ,hne⟩
  letI : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hqQ
  letI : Finite (𝓞 L ⧸ w.asIdeal) := hfin
  let R := (w.valuation L).valuationSubring.toSubring
  have hU : E.baseChange L = W.baseChange L := by
    unfold E WeierstrassCurve.baseChange
    rw [map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hV : V.baseChange K = W.baseChange K := by
    unfold V WeierstrassCurve.baseChange
    rw [map_map]
    congr 1 <;> exact Subsingleton.elim _ _
  have hv : V.Δ ≠ 0 := by
    unfold V
    rw [map_Δ]
    exact fun h => hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd W.Δ p).mp h)
  refine ⟨hv,point_count W hΔ p hp.out hgood,?_⟩
  have hd : (V.baseChange K).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) K).injective).mpr hv
  obtain ⟨φ,hi,hf⟩ := ValRes.specialise p L w
  have hc (x y : L) (h : (E.baseChange L).toAffine.Nonsingular x y)
      (hmem : Affine.Point.some _ _ h ∈ T) : x ∈ R ∧ y ∈ R :=
    hB p hp.out (by omega) w hqQ x y h hmem
  obtain ⟨r,hr,hr'⟩ := reduce L K R φ hi W (E.baseChange L) (V.baseChange K) hU hV hd T hc
  refine ⟨r, hr, ?_⟩
  intro P Y e
  cases eP : P.val with
  | zero =>
    have hP : P = 0 := Subtype.ext eP
    rw [hP] at e
    have hY : Y = 0 := Subtype.ext (e.symm.trans (map_zero _))
    rw [hP, hY, map_zero, map_zero]
  | some x y h =>
    obtain ⟨hx,hy⟩ := hc x y h (eP ▸ P.property)
    rw [eP, Affine.Point.map_some] at e
    have hxy := ((E.toAffine.baseChange_nonsingular σ.toAlgHom.injective ..).mpr h)
    obtain ⟨hx',hy'⟩ := hc (σ x) (σ y) hxy (e.symm ▸ Y.property)
    obtain ⟨a, ha⟩ := hr' P ⟨x,hx⟩ ⟨y,hy⟩ h eP
    obtain ⟨b, hb⟩ := hr' Y ⟨σ x,hx'⟩ ⟨σ y,hy'⟩ hxy e.symm
    unfold F
    erw [ha, hb, Affine.Point.map_some, Affine.Point.some.injEq]
    change (φ ⟨x,hx⟩) ^ Fintype.card (ZMod p) = _ ∧ (φ ⟨y,hy⟩) ^ Fintype.card (ZMod p) = _
    rw [ZMod.card]
    exact ⟨(hf _ _ rfl).symm, (hf _ _ rfl).symm⟩

end TorsionOrbit.Reduce57

namespace TorsionOrbit.Quadratic57

/-!
# Recovering the Frobenius equation from two fibres

If all points were in the negative fibre, translating by any one of them
would exceed the bound on points sent to their negatives. Thus the positive
fibre is a translate of the fixed subgroup. Applying the endomorphism twice
to the combined sum gives twice the desired equation. The factor two is
invertible on a subgroup killed by any integer coprime to four.
-/

namespace PrimeFrob

variable {G : Type*} [AddCommGroup G]

private lemma positive_fibre_card (F : G →+ G) (R : G) (p : ℕ) (A B : Finset G)
    (hA : ∀ Q, Q ∈ A ↔ F Q = Q + R)
    (hB : ∀ Q ∈ B, F Q = -(Q + R))
    (hcount : A.card + B.card = 2 * p + 2)
    (hbound : ∀ S : Finset G, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1) :
    A.card = Nat.card {Q : G // F Q = Q} := by
  have hne : A.Nonempty := by
    by_contra h
    have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz, Finset.card_empty, zero_add] at hcount
    obtain ⟨Z, hZ⟩ : B.Nonempty := Finset.card_pos.mp (by omega)
    have hle := hbound (B.map (Equiv.subRight Z).toEmbedding) (by
      intro T hT
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_map.mp hT
      change F (Q - Z) = -(Q - Z)
      rw [map_sub, hB Q hQ, hB Z hZ]
      abel)
    rw [Finset.card_map] at hle
    omega
  obtain ⟨Z, hZ⟩ := hne
  have hz := (hA Z).mp hZ
  let e : ↥A ≃ {Q : G // F Q = Q} :=
    { toFun := fun Q => ⟨Q.val - Z, by
        rw [map_sub, (hA Q.val).mp Q.property, hz]
        abel⟩
      invFun := fun Q => ⟨Q.val + Z, (hA _).mpr (by
        rw [map_add, Q.property, hz, add_assoc])⟩
      left_inv := fun Q => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun Q => Subtype.ext (add_sub_cancel_right _ _) }
  exact (Nat.card_eq_finsetCard A).symm.trans (Nat.card_congr e)

private lemma zero_of_double {l : ℕ} (hl : Nat.Coprime 4 l) {x : G}
    (hx : l • x = 0) (h2 : x + x = 0) : x = 0 := by
  have h4 : (4 : ℕ) • x = 0 := by
    calc
      (4 : ℕ) • x = (x + x) + (x + x) := by abel
      _ = 0 := by rw [h2, add_zero]
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)
  rw [hl.gcd_eq_one, Nat.dvd_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.mp hd

private lemma twice_iterate (F : G →+ G) (R x y : G) (p N M : ℕ)
    {l : ℕ} (hl : Nat.Coprime 4 l) (hR : l • R = 0)
    (hcount : N + M = 2 * p + 2)
    (hsum : x + y = -(R + R))
    (hx : F x = x + (N : ℤ) • R)
    (hy : F y = -(y + (M : ℤ) • R)) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  have hm : (M : ℤ) = 2 * (p : ℤ) + 2 - (N : ℤ) := by omega
  have h₂ := congrArg (fun z : G => F (F z)) hsum
  simp only [map_add, map_neg, map_zsmul, hx, hy, hm] at h₂
  let D := F (F R) + (p : ℤ) • R - ((p : ℤ) + 1 - (N : ℤ)) • F R
  have twice : D + D = 0 := by
    dsimp only [D]
    linear_combination (norm := module) h₂ - hsum
  have hFR : l • F R = 0 := by rw [← map_nsmul, hR, map_zero]
  have hFFR : l • F (F R) = 0 := by rw [← map_nsmul, hFR, map_zero]
  have hD : l • D = 0 := by
    dsimp only [D]
    rw [nsmul_sub, nsmul_add, hFFR, smul_comm l (p : ℤ) R, hR,
      smul_comm l ((p : ℤ) + 1 - (N : ℤ)) (F R), hFR]
    simp
  rw [← natCast_zsmul R p, ← sub_eq_zero]
  exact zero_of_double hl hD twice

private theorem equation_of_fibres (F : G →+ G) (R : G) (p N : ℕ) (A B : Finset G)
    {l : ℕ} (hl : Nat.Coprime 4 l) (hR : l • R = 0)
    (hA : ∀ Q, Q ∈ A ↔ F Q = Q + R)
    (hB : ∀ Q ∈ B, F Q = -(Q + R))
    (hcount : A.card + B.card = 2 * p + 2)
    (hsum : (∑ Q ∈ A, Q) + (∑ Q ∈ B, Q) = -(R + R))
    (hbound : ∀ S : Finset G, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1)
    (hfixed : Nat.card {Q : G // F Q = Q} = N) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  have hN := (positive_fibre_card F R p A B hA hB hcount hbound).trans hfixed
  rw [hN] at hcount
  refine twice_iterate F R _ _ p N B.card hl hR hcount hsum ?_ ?_
  · calc
      F (∑ Q ∈ A, Q) = ∑ Q ∈ A, (Q + R) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun Q hQ => (hA Q).mp hQ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, hN, natCast_zsmul]
  · calc
      F (∑ Q ∈ B, Q) = ∑ Q ∈ B, -(Q + R) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun Q hQ => hB Q hQ
      _ = _ := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, natCast_zsmul]

end PrimeFrob

/-!
Frobenius fixes a nonsingular affine point precisely when both coordinates
belong to the prime field. If it sends a point to its negative, only the
first coordinate needs to descend. Each such coordinate contributes at
most two points, and infinity contributes at most one.
-/

namespace PrimeFrob

open WeierstrassCurve
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (E : WeierstrassCurve (ZMod p))

private lemma fixed_coordinate {L : Type*} [Field L] [Algebra (ZMod p) L] {x : L}
    (hx : FiniteField.frobeniusAlgHom (ZMod p) L x = x) :
    ∃ a : ZMod p, algebraMap (ZMod p) L a = x := by
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  change x ^ Fintype.card (ZMod p) = x at hx
  rw [ZMod.card] at hx
  have h := (Subfield.mem_bot_iff_pow_eq_self L p).mpr hx
  rw [Subfield.bot_eq_of_zMod_algebra p] at h
  exact RingHom.mem_fieldRange.mp h

private theorem fixed_card :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    Nat.card {Q : (E.baseChange L).toAffine.Point // F Q = Q} = Nat.card E.toAffine.Point := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  let F := Affine.Point.map (W' := E.toAffine) φ
  let lift := Affine.Point.baseChange (W' := E.toAffine) (ZMod p) L
  let e : E.toAffine.Point → {Q : (E.baseChange L).toAffine.Point // F Q = Q} :=
    fun P => ⟨lift P, Affine.Point.map_baseChange (W' := E.toAffine) φ P⟩
  dsimp only
  symm
  refine Nat.card_eq_of_bijective e ⟨?_, ?_⟩
  · intro P Q h
    apply Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId (ZMod p) L)
    exact congrArg Subtype.val h
  · rintro ⟨Q, hQ⟩
    cases Q with
    | zero => exact ⟨0, Subtype.ext rfl⟩
    | some x y hxy =>
      change Affine.Point.map (W' := E.toAffine) φ (.some x y hxy) = .some x y hxy at hQ
      rw [Affine.Point.map_some, Affine.Point.some.injEq] at hQ
      obtain ⟨a, rfl⟩ := fixed_coordinate p hQ.1
      obtain ⟨b, rfl⟩ := fixed_coordinate p hQ.2
      have h : E.toAffine.Nonsingular a b :=
        (E.toAffine.map_nonsingular (algebraMap (ZMod p) L).injective a b).mp hxy
      exact ⟨.some a b h, Subtype.ext rfl⟩

private lemma x_fibre_le_two {L : Type*} [Field L] [DecidableEq L]
    {W : WeierstrassCurve.Affine L} (S : Finset W.Point) (v : Fin 2 → L) :
    (S.filter fun Q => Q.xRep = v).card ≤ 2 := by
  by_cases h : (S.filter fun Q => Q.xRep = v).Nonempty
  · obtain ⟨P, hP⟩ := h
    refine (Finset.card_le_card (t := {P, -P}) ?_).trans Finset.card_le_two
    intro Q hQ
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep
      ((Finset.mem_filter.mp hQ).2.trans (Finset.mem_filter.mp hP).2.symm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

private theorem negative_bound :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    ∀ S : Finset (E.baseChange L).toAffine.Point, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2 * p + 1 := by
  let L := AlgebraicClosure (ZMod p)
  let φ := FiniteField.frobeniusAlgHom (ZMod p) L
  change ∀ S : Finset (E.baseChange L).toAffine.Point,
    (∀ Q ∈ S, Affine.Point.map (W' := E.toAffine) φ Q = -Q) → S.card ≤ 2 * p + 1
  intro S hS
  let U : Finset (Fin 2 → L) :=
    Finset.univ.image (fun a : ZMod p => ![algebraMap (ZMod p) L a, 1])
  have hU : U.card ≤ p := by
    unfold U
    exact Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card])
  have hm : Set.MapsTo (fun Q : (E.baseChange L).toAffine.Point => Q.xRep) (S.erase 0) U := by
    intro Q hQ
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hQ
    have e := hS Q hmem
    cases Q with
    | zero => exact (hne rfl).elim
    | some x y hxy =>
      rw [Affine.Point.map_some, Affine.Point.neg_some, Affine.Point.some.injEq] at e
      obtain ⟨a, ha⟩ := fixed_coordinate p e.1
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      change ![algebraMap (ZMod p) L a, 1] = ![x, 1]
      rw [ha]
  have hs : (S.erase 0).card ≤ U.card * 2 := by
    calc
      _ = ∑ v ∈ U, ((S.erase 0).filter fun Q => Q.xRep = v).card :=
        Finset.card_eq_sum_card_fiberwise hm
      _ ≤ ∑ _v ∈ U, 2 := Finset.sum_le_sum fun v _ => x_fibre_le_two (S.erase 0) v
      _ = _ := by simp
  have he := Finset.pred_card_le_card_erase (s := S) (a := 0)
  omega

end PrimeFrob

/-!
# Sums of intersections with a polynomial graph

The product of the point ideals over any submultiset of the intersections
is generated by its polynomial in X and by Y - f. At a multiple intersection
the partial derivative with respect to Y is nonzero by nonsingularity.
This gives the same product formula there, without assuming distinct roots.
The full product is principal, so its class and the sum of the points vanish.
-/

namespace PrimeFrob

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
open Polynomial
open scoped nonZeroDivisors Polynomial.Bivariate

noncomputable section

private lemma pair_mul {A : Type*} [CommRing A] (x v d k : A)
    (hd : x * v ∣ d * (d + k)) (hc : IsCoprime x v ∨ IsCoprime x k) :
    (Ideal.span {x, d} : Ideal A) * Ideal.span {v, d} = Ideal.span {x * v, d} := by
  let I : Ideal A := Ideal.span {x, d} * Ideal.span {v, d}
  let J : Ideal A := Ideal.span {x * v, d}
  have hx : x ∈ (Ideal.span {x, d} : Ideal A) := Ideal.subset_span (by simp)
  have hv : v ∈ (Ideal.span {v, d} : Ideal A) := Ideal.subset_span (by simp)
  have hdx : d ∈ (Ideal.span {x, d} : Ideal A) := Ideal.subset_span (by simp)
  have hdv : d ∈ (Ideal.span {v, d} : Ideal A) := Ideal.subset_span (by simp)
  have hxv : x * v ∈ I := Ideal.mul_mem_mul hx hv
  have hxd : x * d ∈ I := Ideal.mul_mem_mul hx hdv
  have hvd : v * d ∈ I := by rw [mul_comm]; exact Ideal.mul_mem_mul hdx hv
  have hdd : d * d ∈ I := Ideal.mul_mem_mul hdx hdv
  have hkd : k * d ∈ I := by
    obtain ⟨t, ht⟩ := hd
    have hsub := I.sub_mem (I.mul_mem_right t hxv) hdd
    rwa [← ht, mul_add, add_sub_cancel_left, mul_comm d k] at hsub
  have hbez : ∀ a, IsCoprime x a → a * d ∈ I → d ∈ I := by
    rintro a ⟨b, c, hbc⟩ ha
    have h := I.add_mem (I.mul_mem_left b hxd) (I.mul_mem_left c ha)
    rwa [← mul_assoc, ← mul_assoc, ← add_mul, hbc, one_mul] at h
  have hdi : d ∈ I := hc.elim (fun h => hbez v h hvd) (fun h => hbez k h hkd)
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
    have h0 : x * v ∈ J := Ideal.subset_span (by simp)
    have h1 : d ∈ J := Ideal.subset_span (by simp)
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact h0
    · exact J.mul_mem_left x h1
    · exact J.mul_mem_right v h1
    · exact J.mul_mem_left d h1
  · rw [Ideal.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hxv
    · exact hdi

variable {K : Type*} [Field K]

private abbrev embedX (W : Affine K) : K[X] →+* W.CoordinateRing :=
  (CoordinateRing.mk W).comp Polynomial.C

private def graphY (W : Affine K) (f : K[X]) : K[X] :=
  2 * f + C W.a₁ * X + C W.a₃

private lemma graph_relation (W : Affine K) (f : K[X]) :
    embedX W (W.polynomial.eval f) = -(YClass W f * (YClass W f + embedX W (graphY W f))) := by
  change CoordinateRing.mk W (C (W.polynomial.eval f)) =
    -(CoordinateRing.mk W (Y - C f) *
      (CoordinateRing.mk W (Y - C f) + CoordinateRing.mk W (C (graphY W f))))
  rw [← _root_.map_add, ← _root_.map_mul, ← _root_.map_neg]
  apply AdjoinRoot.mk_eq_mk.mpr
  refine ⟨1, ?_⟩
  simp only [Affine.polynomial, graphY, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    C_pow, C_add, C_sub, C_mul, C_ofNat]
  ring

private lemma graph_ideal (W : Affine K) (f : K[X]) (x : K) :
    XYIdeal W x (C (f.eval x)) = XYIdeal W x f := by
  obtain ⟨q, hq⟩ : X - C x ∣ f - C (f.eval x) := X_sub_C_dvd_sub_C_eval
  have he : YClass W (C (f.eval x)) = YClass W f + XClass W x * embedX W q := by
    change CoordinateRing.mk W (Y - C (C (f.eval x))) = CoordinateRing.mk W (Y - C f) +
      CoordinateRing.mk W (C (X - C x)) * CoordinateRing.mk W (C q)
    rw [← _root_.map_mul (CoordinateRing.mk W), ← _root_.map_add (CoordinateRing.mk W)]
    apply congrArg (CoordinateRing.mk W)
    rw [← C_mul, ← hq, C_sub]
    ring
  unfold XYIdeal
  rw [he, Ideal.span_pair_add_left_mul]

private lemma graphY_ne_zero (W : Affine K) (f : K[X]) (x : K)
    (h : W.Nonsingular x (f.eval x)) (hd : (X - C x) ^ 2 ∣ W.polynomial.eval f) :
    (graphY W f).eval x ≠ 0 := by
  obtain ⟨q, hq⟩ := hd
  have hz : (derivative (W.polynomial.eval f)).eval x = 0 := by
    rw [hq, derivative_mul, derivative_sq]
    simp
  intro hk
  simp only [graphY, eval_add, eval_mul, eval_X, eval_C, eval_ofNat] at hk
  apply ((Affine.nonsingular_iff' ..).mp h).2.resolve_right (fun hne => hne hk)
  simp only [Affine.polynomial, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_mul,
    derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C, derivative_X,
    Nat.reduceSub, Nat.cast_ofNat, eval_ofNat, eval_zero, eval_one, pow_one, mul_one] at hz
  linear_combination hz - (derivative f).eval x * hk

private lemma graph_mul (W : Affine K) (f v : K[X]) (x : K)
    (h : W.Nonsingular x (f.eval x)) (hd : (X - C x) * v ∣ W.polynomial.eval f) :
    XYIdeal W x (C (f.eval x)) * Ideal.span {embedX W v, YClass W f} =
      Ideal.span {embedX W ((X - C x) * v), YClass W f} := by
  have hd' := _root_.map_dvd (embedX W) hd
  rw [_root_.map_mul, graph_relation, dvd_neg] at hd'
  rw [graph_ideal, _root_.map_mul (embedX W)]
  apply pair_mul (embedX W (X - C x)) (embedX W v) (YClass W f) (embedX W (graphY W f)) hd'
  have cop {z : K[X]} (hz : z.eval x ≠ 0) : IsCoprime (X - C x) z :=
    (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (fun hdiv => hz (dvd_iff_isRoot.mp hdiv))
  by_cases hv : v.eval x = 0
  · have hv' : X - C x ∣ v := dvd_iff_isRoot.mpr hv
    have hsq : (X - C x) ^ 2 ∣ W.polynomial.eval f := by
      rw [pow_two]
      exact (mul_dvd_mul_left (X - C x) hv').trans hd
    exact Or.inr ((cop (graphY_ne_zero W f x h hsq)).map (embedX W))
  · exact Or.inl ((cop hv).map (embedX W))

variable [DecidableEq K]

private lemma graph_divisor (W : Affine K) (f : K[X]) (Q : K → W.Point) (S : Multiset K)
    (hd : (S.map fun x => X - C x).prod ∣ W.polynomial.eval f)
    (hQ : ∀ x ∈ S, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    ∃ J : (FractionalIdeal W.CoordinateRing⁰ W.FunctionField)ˣ,
      (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField) =
        (Ideal.span {embedX W ((S.map fun x => X - C x).prod), YClass W f} :
          Ideal W.CoordinateRing) ∧
      Point.toClass (W := W) (S.map Q).sum = ClassGroup.mk W.FunctionField J := by
  induction S using Multiset.induction_on
  · refine ⟨1, ?_, ?_⟩
    · simp only [Multiset.map_zero, Multiset.prod_zero, _root_.map_one, Units.val_one]
      rw [show Ideal.span ({1, YClass W f} : Set W.CoordinateRing) = ⊤ from
        (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp)), FractionalIdeal.coeIdeal_top]
    · simp only [Multiset.map_zero, Multiset.sum_zero, _root_.map_zero, _root_.map_one] <;> rfl
  · rename_i x S ih
    rw [Multiset.map_cons, Multiset.prod_cons] at hd
    obtain ⟨h, hx⟩ := hQ x (Multiset.mem_cons_self ..)
    obtain ⟨J, hJ, hc⟩ := ih (dvd_of_mul_left_dvd hd)
      (fun y hy => hQ y (Multiset.mem_cons.mpr (Or.inr hy)))
    refine ⟨XYIdeal' (W := W) h * J, ?_, ?_⟩
    · rw [Units.val_mul, XYIdeal'_eq, hJ, ← FractionalIdeal.coeIdeal_mul]
      apply FractionalIdeal.coeIdeal_inj.mpr
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact graph_mul W f _ x h hd
    · rw [Multiset.map_cons, Multiset.sum_cons, _root_.map_add, hx, Point.toClass_some, hc]
      exact (_root_.map_mul (ClassGroup.mk W.FunctionField) (XYIdeal' (W := W) h) J).symm

/-- A factored graph polynomial gives a vanishing point sum, counting multiplicities. -/
private theorem graph_sum_zero (W : Affine K) (f : K[X]) (S : Multiset K) (Q : K → W.Point)
    (u : K) (hu : u ≠ 0)
    (hg : W.polynomial.eval f = C u * (S.map fun x => X - C x).prod)
    (hQ : ∀ x ∈ S, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    (S.map Q).sum = 0 := by
  let b := (S.map fun x => X - C x).prod
  have hd : b ∣ W.polynomial.eval f := ⟨C u, hg.trans (mul_comm _ _)⟩
  obtain ⟨J, hJ, hc⟩ := graph_divisor W f Q S hd hQ
  apply (Point.toClass_eq_zero (W := W) _).mp
  rw [hc]
  refine (ClassGroup.mk_eq_one_of_coe_ideal hJ).mpr
    ⟨YClass W f, YClass_ne_zero (W' := W) f, ?_⟩
  apply Ideal.span_pair_eq_span_right_iff_dvd.mpr
  have hb : b = C u⁻¹ * W.polynomial.eval f := by
    rw [hg, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hu, C_1, one_mul]
  change YClass W f ∣ embedX W b
  rw [hb, _root_.map_mul, graph_relation]
  exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_right _ _)) _

/-- Remove a prescribed double intersection from a graph over an algebraically closed field. -/
private theorem graph_sum_double [IsAlgClosed K] (W : Affine K) (f P : K[X]) (r : K) (Q : K → W.Point)
    (u : K) (hu : u ≠ 0) (hm : P.Monic)
    (hg : W.polynomial.eval f = C u * (X - C r) ^ 2 * P)
    (hr : ∃ h : W.Nonsingular r (f.eval r), Q r = Point.some r (f.eval r) h)
    (hQ : ∀ x ∈ P.roots, ∃ h : W.Nonsingular x (f.eval x), Q x = Point.some x (f.eval x) h) :
    (P.roots.map Q).sum = -(2 • Q r) := by
  have hs := graph_sum_zero W f (r ::ₘ r ::ₘ P.roots) Q u hu (by
    rw [hg, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    ring) (by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hr
    · exact hr
    · exact hQ x hx)
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    ← add_assoc, ← two_nsmul, add_comm] at hs
  exact eq_neg_of_add_eq_zero_left hs

end

end PrimeFrob

/-!
# Intersecting the two Frobenius graphs

Fix R=(r,s) with R ≠ −R. At Q=(x,y) the condition that Q+R have
abscissa x^p forces the slope m of RQ, including the tangent case.
Its denominator is the nonzero vertical derivative at R. A monic
polynomial of degree 2p+2 cuts out exactly the required abscissae.
The derivative on this locus is the product of vertical derivatives
at R and Q+R. In particular the roots are simple, even in characteristic
two or three.
-/

namespace PrimeFrob

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

variable {K : Type} [Field K]
variable (W : Affine K) (p : ℕ) (r s : K)

private def dy : K := s - W.negY r s
private def dx : K := 3*r^2 + 2*W.a₂*r + W.a₄ - W.a₁*s
private def ell : K[X] := (X^p - C r)*(X-C r) - C (dx W r s)
private def curveY : K[X] :=
  C s - (X-C r) * ell W p r s * C (dy W r s)⁻¹
private def incid : K[X] :=
  ell W p r s ^ 2 - C (W.a₁ * dy W r s) * ell W p r s -
    C (dy W r s ^ 2) * (X^p + C W.a₂ + X + C r)

private lemma correct_degree (hp : 0 < p) : (incid W p r s).IsMonicOfDegree (2*p+2) := by
  have hm : (ell W p r s).IsMonicOfDegree (p+1) := by
    apply (((isMonicOfDegree_X_pow K p).sub (q := C r) (by simpa using hp)).mul
      (isMonicOfDegree_X_sub_one r)).sub
    simp
  have h₁ : (C (W.a₁ * dy W r s) * ell W p r s).natDegree ≤ p+1 :=
    natDegree_mul_le.trans (by rw [natDegree_C, zero_add, hm.natDegree_eq])
  have h₂ : (C (dy W r s ^ 2) * (X^p + C W.a₂ + X + C r)).natDegree ≤ p := by
    apply natDegree_mul_le.trans
    rw [natDegree_C, zero_add]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_ <;> simp <;> omega
  unfold incid
  rw [show 2*p+2 = (p+1)*2 by omega]
  exact ((hm.pow 2).sub (by omega)).sub (by omega)

private def tangentSlope (x : K) : K :=
  (dx W r s + (r - x ^ p)*(x-r)) / dy W r s

private lemma curveY_value (x : K) :
    (curveY W p r s).eval x = s + (x-r) * tangentSlope W p r s x := by
  simp only [curveY, ell, tangentSlope, eval_C, eval_X, eval_sub, eval_mul, eval_pow, div_eq_mul_inv]
  ring

private lemma incid_value (hn : dy W r s ≠ 0) (x : K) :
    (incid W p r s).eval x =
      dy W r s ^ 2 * (W.addX r x (tangentSlope W p r s x) - x ^ p) := by
  simp only [incid, ell, tangentSlope, eval_C, eval_X, eval_sub, eval_mul, eval_add, eval_pow, addX]
  field_simp
  ring

private lemma moving_line (x m : K) (hR : W.Equation r s) :
    let y := s + (x-r)*m
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) =
      (x-r) * (dy W r s*m - dx W r s + (x-r)*(W.addX r x m - r)) := by
  intro y
  unfold y dy negY dx addX
  linear_combination (W.equation_iff' r s).mp hR

private lemma graph_factor [Infinite K] (hR : W.Equation r s) (hn : dy W r s ≠ 0) :
    W.polynomial.eval (curveY W p r s) = C ((dy W r s)⁻¹ ^ 2) * (X - C r) ^ 2 * incid W p r s := by
  apply Polynomial.funext
  intro x
  simp only [Affine.polynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    curveY_value, incid_value W p r s hn]
  rw [add_mul, ← add_assoc, moving_line W r s x _ hR]
  have he : dy W r s * tangentSlope W p r s x = dx W r s + (r-x^p)*(x-r) :=
    mul_div_cancel₀ _ hn
  rw [he]
  field_simp
  ring

private lemma on_graph [Infinite K] (hΔ : W.Δ ≠ 0) (hR : W.Equation r s)
    (hn : dy W r s ≠ 0) (x : K) (hx : x = r ∨ (incid W p r s).eval x = 0) :
    W.Nonsingular x ((curveY W p r s).eval x) := by
  rw [← W.equation_iff_nonsingular_of_Δ_ne_zero hΔ, W.equation_iff']
  have hg := congrArg (eval x) (graph_factor W p r s hR hn)
  simp only [Affine.polynomial, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hg
  rw [add_mul, ← add_assoc] at hg
  rw [hg]
  rcases hx with rfl | hx <;> simp_all only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]

private lemma point_ne_self_neg {x y : K} {h : W.Nonsingular x y}
    (hn : Point.some x y h ≠ -(Point.some x y h)) : y ≠ W.negY x y := by
  intro e
  apply hn
  rw [Point.neg_some]
  rw [Point.some.injEq]
  exact ⟨rfl,e⟩

private lemma negative_ne (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (R Q : W.Point) (hR : R ≠ -R) (h : F Q = R + Q ∨ F Q = -(R + Q)) :
    R + Q ≠ -(R + Q) := by
  intro ha
  have hQ : Q = -Q := by
    apply hf
    rw [map_neg]
    rcases h with h|h
    · rw [h]; exact ha
    · rw [h, neg_neg]; exact ha.symm
  rw [neg_add, ← hQ] at ha
  exact hR (add_right_cancel ha)

private lemma slope_at (hn : dy W r s ≠ 0) (x : K) :
    let y := (curveY W p r s).eval x
    ¬(r = x ∧ s = W.negY x y) ∧ W.slope r x s y = tangentSlope W p r s x := by
  intro y
  have e : y = s + (x-r)*tangentSlope W p r s x := curveY_value W p r s x
  by_cases he : r = x
  · subst x
    have ey : y = s := by simpa only [sub_self, zero_mul, add_zero] using e
    rw [ey]
    have h : s ≠ W.negY r s := sub_ne_zero.mp hn
    refine ⟨fun a => h a.2, ?_⟩
    rw [slope_of_Y_ne rfl h]
    simp only [tangentSlope, sub_self, mul_zero, add_zero, dx, dy]
  · refine ⟨fun a => he a.1, ?_⟩
    rw [slope_of_X_ne he, e, div_eq_iff (sub_ne_zero.mpr he)]
    ring

private lemma derivative_at [CharP K p] (hn : dy W r s ≠ 0) (x : K)
    (hx : W.addX r x (tangentSlope W p r s x) = x ^ p) :
    (derivative (incid W p r s)).eval x = dy W r s *
      dy W (x^p) (W.addY r x s (tangentSlope W p r s x)) := by
  have ex : derivative (X ^ p : K[X]) = 0 := by
    rw [derivative_X_pow, CharP.cast_eq_zero K p, C_0, zero_mul]
  have el : derivative (ell W p r s) = X ^ p - C r := by
    simp only [ell, derivative_sub, derivative_mul, derivative_C, ex, derivative_X,
      sub_zero, zero_mul, mul_one, zero_add]
  simp only [incid, pow_two, derivative_sub, derivative_add, derivative_mul, derivative_C,
    ex, el, derivative_X, zero_add, add_zero, mul_one, zero_mul, eval_add, eval_sub,
    eval_mul, eval_pow, eval_X, eval_C]
  rw [addY, negAddY, hx]
  have hl : eval x (ell W p r s) = -(dy W r s * tangentSlope W p r s x) := by
    rw [tangentSlope, mul_div_cancel₀ _ hn]
    simp only [ell, eval_C, eval_mul, eval_sub, eval_X, eval_pow]
    ring
  rw [hl]
  unfold dy negY
  ring

private lemma root_sign (F : W.Point →+ W.Point)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (hn : dy W r s ≠ 0)
    (x : K) (hx : (incid W p r s).eval x = 0)
    (hQ : W.Nonsingular x ((curveY W p r s).eval x)) :
    let Q := Point.some x _ hQ
    let R := Point.some r s hR
    F Q = R + Q ∨ F Q = -(R + Q) := by
  intro Q R
  rw [incid_value W p r s hn] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn))
  obtain ⟨hxy, hs⟩ := slope_at W p r s hn x
  apply Point.eq_or_eq_neg_of_xRep_eq_xRep
  unfold Q R
  rw [hF, Point.add_some hxy, Point.xRep_some, hs, he]

private lemma distinct [CharP K p] [Infinite K] (hΔ : W.Δ ≠ 0) (F : W.Point →+ W.Point)
    (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (h : Point.some r s hR ≠ -(Point.some r s hR))
    (x : K) (hx : (incid W p r s).eval x = 0) :
    (derivative (incid W p r s)).eval x ≠ 0 := by
  have hn : dy W r s ≠ 0 := sub_ne_zero.mpr (point_ne_self_neg W h)
  have hQ := on_graph W p r s hΔ hR.1 hn x (Or.inr hx)
  have hrs := root_sign W p r s F hF hR hn x hx hQ
  have hneg := negative_ne W F hf (Point.some _ _ hR) (Point.some _ _ hQ) h hrs
  obtain ⟨hxy, hs⟩ := slope_at W p r s hn x
  rw [Point.add_some hxy] at hneg
  have hv := point_ne_self_neg W hneg
  rw [incid_value W p r s hn] at hx
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero 2 hn))
  rw [derivative_at W p r s hn x he]
  rw [hs, he] at hv
  exact mul_ne_zero hn (sub_ne_zero.mpr hv)

private lemma converse_slope (hn : dy W r s ≠ 0) {x y : K}
    (hR : W.Equation r s) (hQ : W.Equation x y) (hxy : ¬(r=x ∧ s=W.negY x y))
    (h : W.addX r x (W.slope r x s y) = x ^ p) :
    y = (curveY W p r s).eval x ∧ (incid W p r s).eval x = 0 := by
  let m := W.slope r x s y
  have e : y = s + (x-r) * m := by
    by_cases hr : r = x
    · have hh := Y_eq_of_Y_ne hR hQ hr (fun h => hxy ⟨hr,h⟩)
      rw [← hr, sub_self, zero_mul, add_zero]; exact hh.symm
    · have hm : m * (r-x) = s-y := (eq_div_iff (sub_ne_zero.mpr hr)).mp
        (slope_of_X_ne hr)
      linear_combination hm
  have em : m = tangentSlope W p r s x := by
    by_cases hr : r = x
    · subst x
      rw [show m = _ from slope_of_Y_ne rfl (fun e => hxy ⟨rfl,e⟩)]
      simp only [tangentSlope, dx, dy, sub_self, mul_zero, add_zero]
    · have he := (W.equation_iff' x y).mp hQ
      rw [e, moving_line W r s x m hR] at he
      have hl := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (Ne.symm hr))
      change W.addX r x m = _ at h
      rw [h] at hl
      apply (eq_div_iff hn).mpr
      linear_combination hl
  rw [curveY_value, incid_value W p r s hn, ← em, ← e]
  exact ⟨rfl, by rw [show W.addX r x m = _ from h, sub_self, mul_zero]⟩

private lemma positive_graph (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hR : W.Nonsingular r s) (hn : dy W r s ≠ 0)
    (Q : W.Point) (he : F Q = Point.some _ _ hR + Q) :
    ∃ x : K, (incid W p r s).eval x = 0 ∧
      ∃ hQ : W.Nonsingular x ((curveY W p r s).eval x), Point.some _ _ hQ = Q := by
  cases Q with
  | zero => rw [← Point.zero_def, map_zero, add_zero] at he; exact absurd he (by simp)
  | some x y hQ =>
    have hxy : ¬ (r=x ∧ s=W.negY x y) := by
      rintro ⟨rfl, hy⟩
      rw [Point.add_of_Y_eq rfl hy, ← map_zero F] at he
      have := hf he
      contradiction
    have hX : W.addX r x (W.slope r x s y) = x ^ p := by
      have h₀ := hF x y hQ
      rw [he, Point.add_some hxy, Point.xRep_some] at h₀
      exact congrFun h₀ 0
    obtain ⟨ey, ex⟩ := converse_slope W p r s hn hR.1 hQ.1 hxy hX
    subst y
    exact ⟨x, ex, hQ, rfl⟩

end
end PrimeFrob

namespace PrimeFrob

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private theorem trace_equation {K : Type} [Field K] [IsAlgClosed K]
    (W : Affine K) (p N : ℕ) [CharP K p] (hp : 0 < p) (hΔ : W.Δ ≠ 0)
    (F : W.Point →+ W.Point) (hf : Function.Injective F)
    (hF : ∀ (x y : K) (h : W.Nonsingular x y), (F (Point.some x y h)).xRep = ![x^p,1])
    (hfixed : Nat.card {Q : W.Point // F Q = Q} = N)
    (hbound : ∀ S : Finset W.Point, (∀ Q ∈ S, F Q = -Q) → S.card ≤ 2*p+1)
    (R : W.Point) {l : ℕ} (hl : Nat.Coprime 4 l) (ht : l • R = 0) :
    F (F R) + p • R = ((p : ℤ) + 1 - (N : ℤ)) • F R := by
  cases R with
  | zero => simp [← Point.zero_def]
  | some r s hR =>
    let R := Point.some r s hR
    have hneg : R ≠ -R := by
      intro e
      have h2 : R + R = 0 := neg_eq_iff_add_eq_zero.mp e.symm
      exact Point.some_ne_zero hR (zero_of_double hl ht h2)
    have hn : dy W r s ≠ 0 := sub_ne_zero.mpr (point_ne_self_neg W hneg)
    let P := incid W p r s
    let f := curveY W p r s
    let Q : K → W.Point := fun x =>
      if h : W.Nonsingular x (f.eval x) then Point.some _ _ h else 0
    have hm := correct_degree W p r s hp
    have hmem (x : K) (hx : x ∈ P.roots) : P.eval x = 0 := (mem_roots hm.ne_zero).mp hx
    have qx (x : K) (h : W.Nonsingular x (f.eval x)) : Q x = Point.some _ _ h := dif_pos h
    have hx (x : K) (he : x ∈ P.roots) : W.Nonsingular x (f.eval x) :=
      on_graph W p r s hΔ hR.1 hn x (Or.inr (hmem x he))
    have hQr : Q r = R := by
      have h := on_graph W p r s hΔ hR.1 hn r (Or.inl rfl)
      rw [qx r h]
      rw [Point.some.injEq]
      exact ⟨rfl, by simp [f, curveY]⟩
    have hsep : P.Separable := by
      apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K P P.derivative).mpr
      intro x
      simp only [coe_aeval_eq_eval]
      by_cases hz : P.eval x = 0
      · exact Or.inr (distinct W p r s hΔ F hf hF hR hneg x hz)
      exact Or.inl hz
    have nd := nodup_roots hsep
    let U := P.roots.toFinset
    let S := U.image Q
    have inj : Set.InjOn Q U := by
      intro x ex y ey e
      rw [qx x (hx x (Multiset.mem_toFinset.mp ex)), qx y (hx y (Multiset.mem_toFinset.mp ey)),
        Point.some.injEq] at e
      exact e.1
    have card : S.card = 2*p+2 := by
      rw [Finset.card_image_of_injOn inj, Multiset.toFinset_card_of_nodup nd,
        IsAlgClosed.card_roots_eq_natDegree]
      exact hm.natDegree_eq
    have hsum : ∑ z ∈ S, z = -(R+R) := by
      have he := graph_sum_double W f P r Q ((dy W r s)⁻¹ ^ 2) (pow_ne_zero 2 (inv_ne_zero hn)) hm.monic (graph_factor W p r s hR.1 hn)
        (by
          have h := on_graph W p r s hΔ hR.1 hn r (Or.inl rfl)
          exact ⟨h, qx _ h⟩) (fun x e => ⟨hx x e, qx x (hx x e)⟩)
      rw [hQr, two_nsmul] at he
      rw [Finset.sum_image inj]
      change (U.val.map Q).sum = _
      rw [show U.val = P.roots from (Multiset.toFinset_val P.roots).trans
        (Multiset.dedup_eq_self.mpr nd)]
      exact he
    have hs (z : W.Point) (hz : z ∈ S) : F z = R+z ∨ F z = -(R+z) := by
      obtain ⟨x, ex, rfl⟩ := Finset.mem_image.mp hz
      have he := Multiset.mem_toFinset.mp ex
      rw [qx x (hx x he)]
      exact root_sign W p r s F hF hR hn x (hmem x he) (hx x he)
    let test : W.Point → Prop := fun z => F z = z + R
    refine equation_of_fibres F R p N (S.filter test) (S.filter fun z => ¬ test z) hl ht
      ?_ ?_ ?_ ?_ hbound hfixed
    · intro z
      rw [Finset.mem_filter]
      refine ⟨fun he => he.2, fun he => ⟨?_, he⟩⟩
      rw [add_comm] at he
      obtain ⟨x, ex, hx', hQ⟩ := positive_graph W p r s F hf hF hR hn z he
      exact Finset.mem_image.mpr ⟨x, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ex),
        (qx x hx').trans hQ⟩
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      change F z ≠ z + R at he
      rw [add_comm] at he ⊢
      exact (hs z hz).resolve_left he
    · rw [Finset.card_filter_add_card_filter_not]; exact card
    · rw [Finset.sum_filter_add_sum_filter_not]; exact hsum

end PrimeFrob

open WeierstrassCurve
open scoped Classical

namespace PrimeFrob

theorem quadratic (p : ℕ) [Fact p.Prime] (hp : 7 < p) (l : ℕ) (hl : l = 5 ∨ l = 7)
    (E : WeierstrassCurve (ZMod p)) (he : E.Δ ≠ 0) :
    let L := AlgebraicClosure (ZMod p)
    let F := Affine.Point.map (W' := E.toAffine) (FiniteField.frobeniusAlgHom (ZMod p) L)
    ∀ P : (E.baseChange L).toAffine.Point, l • P = 0 →
      F (F P) + p • P = ((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) • F P := by
  intro L F P hP
  haveI : CharP L p := charP_of_injective_algebraMap' (ZMod p) p
  have hd : (E.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) L).injective).mpr he
  have hc : Nat.Coprime 4 l := by rcases hl with rfl | rfl <;> decide
  refine trace_equation (E.baseChange L).toAffine p (Nat.card E.toAffine.Point)
    (by omega) hd F (Affine.Point.map_injective (W' := E.toAffine) _) ?_
    (fixed_card p E) (negative_bound p E) P hc hP
  intro x y h
  change ![x ^ Fintype.card (ZMod p), (1 : L)] = _
  rw [ZMod.card]

end PrimeFrob

theorem prove : TorsionOrbit.H4 := PrimeFrob.quadratic

end TorsionOrbit.Quadratic57

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 :=
  TorsionOrbit.combine
    TorsionOrbit.Finitepoint5or7.prove
    TorsionOrbit.Action57.prove
    TorsionOrbit.Reduce57.prove
    TorsionOrbit.Quadratic57.prove
