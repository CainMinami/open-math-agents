import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4
import Mathlib
/-!
# Loop obstructions for the surface-classification polygons

On an orientable handle, a real-valued boundary height increases along the
first edge and decreases along its paired edge. Its reduction modulo one
descends to the quotient. A simply connected quotient would lift the descended
map, forcing the original heights at identified vertices to agree. The same
argument uses two free boundary arcs in the genus-zero case.

For a crosscap the boundary lifts to a path from a quaternion to its negative.
The quotient by the sign subgroup identifies the two lifts, and the equatorial
loop fills through a third quaternion coordinate. This detects the projective
plane as well as higher nonorientable genera.

The positive-genus proofs and the disc extension lemmas are from @deepqntm's
merged PR #13893. In PR #14010 the same author reported checking this full
statement locally. This file supplies a public proof of the genus-zero case
with at least two boundary components. The polygon coordinates are from Lean Eval, via the
Apache-2.0 ClassificationOfSurfaces project at e3c7230fe78d7b056a415d9ecae6f77887046b32.
-/
/-
Copyright (c) 2026 ClassificationOfSurfaces contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ClassificationOfSurfaces contributors
-/

noncomputable section
open Topology Set
open scoped Quaternion

namespace OMA.SurfacePolygons

private abbrev D : Type := Metric.closedBall (0 : ℂ) 1

private abbrev z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩

/-- Uniqueness of lifts on the disc forces a lift to respect every edge pairing
if the polygon quotient is simply connected. -/
private theorem edges {E B : Type} [TopologicalSpace E] [TopologicalSpace B] {r : D → D → Prop}
    (_ : SimplyConnectedSpace (Quot r)) {p : E → B} (hp : IsCoveringMap p) (f : C(D, E))
    (compatible : ∀ x y, r x y → p (f x) = p (f y)) {x y : D} (hxy : r x y) : f x = f y := by
  have : ContractibleSpace D := Metric.contractibleSpace_closedBall zero_le_one
  have : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  obtain ⟨F, ⟨hbase, hcomp⟩, _⟩ := hp.existsUnique_continuousMap_lifts
    ⟨Quot.lift (p ∘ f) compatible, continuous_quot_lift _ (hp.continuous.comp f.continuous)⟩
    (Quot.mk r x) (f x) rfl
  have heq := hp.eq_of_comp_eq (F.continuous.comp continuous_quot_mk) f.continuous
    (funext fun a ↦ congrFun hcomp (Quot.mk r a)) x hbase
  rw [← congrFun heq x, ← congrFun heq y]
  exact congrArg F (Quot.sound hxy)

/-- Extend a boundary profile, given in arc lengths of the polygon, to the closed disc. -/
private theorem profile {T : Type} [TopologicalSpace T] [TietzeExtension.{0} T] {d : ℝ}
    (hd : 0 < d) (w : ℝ → T) (hw : Continuous w) (hend : w 0 = w d) :
    ∃ f : C(D, T), ∀ s, 0 ≤ s → s ≤ d → f (z (s / d)) = w s ∧ f (z (-s / d)) = w (d - s) := by
  have : Fact (0 < d) := ⟨hd⟩
  let e (a : AddCircle d) : D := ⟨a.toCircle, a.toCircle.2.le⟩
  have he : IsClosedEmbedding e := Continuous.isClosedEmbedding (by fun_prop) fun a b h ↦
    AddCircle.injective_toCircle hd.ne' (Subtype.ext (congrArg Subtype.val h :))
  obtain ⟨f, hf⟩ := ContinuousMap.exists_extension' he
    ⟨_, AddCircle.liftIco_zero_continuous hend hw.continuousOn⟩
  have hz (s : ℝ) : z (s / d) = e s := by
    ext1
    simp only [e, Real.fourierChar_apply', AddCircle.toCircle_apply_mk]
    ring_nf
  have val (s : ℝ) (h : 0 ≤ s) (h' : s ≤ d) : f (z (s / d)) = w s := by
    rw [hz]
    refine (congrFun hf _).trans ?_
    rcases h'.lt_or_eq with h' | rfl
    · exact AddCircle.liftIco_zero_coe_apply ⟨h, h'⟩
    · rw [AddCircle.coe_period]
      exact (AddCircle.liftIco_zero_coe_apply ⟨le_rfl, hd⟩).trans hend
  refine ⟨f, fun s h h' ↦ ⟨val s h h', ?_⟩⟩
  rw [hz, show ((-s : ℝ) : AddCircle d) = (d - s : ℝ) by simp [AddCircle.coe_period], ← hz]
  exact val _ (sub_nonneg.2 h') (sub_le_self _ h)

private def bump (a b s : ℝ) : ℝ := max 0 (min 1 (min (s - a) (b - s)))

private lemma bump0 {a b s : ℝ} (h : s ≤ a ∨ b ≤ s) : bump a b s = 0 :=
  max_eq_left (min_le_of_right_le (min_le_iff.2 (h.imp sub_nonpos.2 sub_nonpos.2)))

private lemma bump1 {a b s : ℝ} (h : a + 1 ≤ s) (h' : s + 1 ≤ b) : bump a b s = 1 := by
  rw [bump, min_eq_left (le_min (le_sub_iff_add_le'.2 h) (le_sub_iff_add_le'.2 h')),
    max_eq_right zero_le_one]

private def equator (t : ℝ) : ℝ × ℝ := (Real.cos (t * Real.pi), Real.sin (t * Real.pi))

private def quat (v : ℝ × ℝ) : ℍ := ⟨v.1, v.2, 1 - v.1 ^ 2 - v.2 ^ 2, 0⟩

private def fill : C(ℝ × ℝ, ℍˣ) :=
  have ne (v : ℝ × ℝ) : quat v ≠ 0 := fun h ↦ by
    have hx : v.1 = 0 := congrArg QuaternionAlgebra.re h
    have hy : v.2 = 0 := congrArg QuaternionAlgebra.imI h
    simpa [quat, hx, hy] using congrArg QuaternionAlgebra.imJ h
  have hc : Continuous quat :=
    Quaternion.linearIsometryEquivTuple.symm.continuous.comp <| (PiLp.continuous_toLp 2 _).comp
      (by fun_prop : Continuous fun v : ℝ × ℝ ↦ ![v.1, v.2, 1 - v.1 ^ 2 - v.2 ^ 2, 0])
  ⟨fun v ↦ Units.mk0 _ (ne v), Units.continuous_iff.mpr ⟨hc, hc.inv₀ ne⟩⟩

private lemma fill_step (t : ℝ) : fill (equator (1 + t)) = -fill (equator t) := by
  refine Units.ext (?_ : quat _ = -quat _)
  ext <;> simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    simp [quat, equator, add_mul, add_comm Real.pi, Real.sin_sq]

end OMA.SurfacePolygons

open OMA.SurfacePolygons

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4.H2 := by
  intro o p n h hsc
  have hn : (0 : ℝ) ≤ n := by positivity
  cases o with
  | false =>
    have hp : 1 ≤ p := by simpa using h
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    obtain ⟨f, hf⟩ := profile (d := 2 * p + 3 * n) (by linarith) (fun s ↦ equator (min s 2))
      (by unfold equator; fun_prop)
      (by rw [min_eq_left zero_le_two, min_eq_right (by linarith)]; simp [equator])
    let S := Subgroup.zpowers (-1 : ℍˣ)
    have hS : IsDiscrete (S : Set ℍˣ) :=
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩).finite_zpowers.isDiscrete
    have same (u : ℍˣ) : ((-u : ℍˣ) : ℍˣ ⧸ S) = u := QuotientGroup.eq.2 ⟨1, by simp⟩
    have key := edges hsc (S.isQuotientCoveringMap hS).isCoveringMap (fill.comp f) (by
      rintro u v (⟨i, x, rfl, rfl⟩ | ⟨i, x, rfl, rfl⟩) <;> rw [if_neg Bool.false_ne_true] <;>
        obtain ⟨hx, hx'⟩ := x.2 <;> have hi' : (0 : ℝ) ≤ i := by positivity
      · have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.2
        simp only [ContinuousMap.comp_apply]
        rw [(hf (2 * i + x) (by positivity) (by linarith)).1,
          (hf (2 * i + 1 + x) (by positivity) (by linarith)).1]
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · simp only [h0, Nat.cast_zero, mul_zero, zero_add, min_eq_left (by linarith : (x : ℝ) ≤ 2),
            min_eq_left (by linarith : 1 + (x : ℝ) ≤ 2), fill_step]
          exact (same _).symm
        · have : (1 : ℝ) ≤ i := by exact_mod_cast h0
          rw [min_eq_right, min_eq_right] <;> linarith
      · have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
        simp only [ContinuousMap.comp_apply]
        rw [(hf (3 * i + x) (by positivity) (by linarith)).2,
          (hf (3 * i + 3 - x) (by linarith) (by linarith)).2]
        rw [min_eq_right, min_eq_right] <;> linarith)
      (x := z (0 / (2 * p + 3 * n))) (y := z (1 / (2 * p + 3 * n)))
      (Or.inl ⟨⟨0, hp⟩, ⟨0, by norm_num⟩, And.intro (by simp [z]) (by simp [z])⟩)
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, (hf 0 le_rfl (by linarith)).1,
      (hf 1 zero_le_one (by linarith)).1] at key
    replace key : (equator (min 0 2)).1 = (equator (min 1 2)).1 :=
      congrArg (fun u : ℍˣ ↦ (u : ℍ).re) key
    norm_num [equator] at key
  | true =>
    by_cases hp : 1 ≤ p
    · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
      obtain ⟨f, hf⟩ := profile (d := 4 * p + 3 * n) (by linarith) (bump 0 3)
        (by unfold bump; fun_prop) (by rw [bump0 (Or.inl le_rfl), bump0 (Or.inr (by linarith))])
      have key := edges hsc (AddCircle.isCoveringMap_coe (1 : ℝ)) f (by
        rintro u v (⟨i, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, x, rfl, rfl⟩) <;> rw [if_pos rfl] <;>
          obtain ⟨hx, hx'⟩ := x.2 <;> have hi' : (0 : ℝ) ≤ i := by positivity
        · have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.2
          rw [(hf (4 * i + x) (by positivity) (by linarith)).1,
            (hf (4 * i + 3 - x) (by linarith) (by linarith)).1]
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · simp [h0, bump, min_comm]
          · have : (1 : ℝ) ≤ i := by exact_mod_cast h0
            rw [bump0 (Or.inr (by linarith)), bump0 (Or.inr (by linarith))]
        · have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.2
          rw [(hf (4 * i + 1 + x) (by positivity) (by linarith)).1,
            (hf (4 * i + 4 - x) (by linarith) (by linarith)).1]
          rcases Nat.eq_zero_or_pos i with h0 | h0
          · have : (i : ℝ) = 0 := by simp [h0]
            rw [bump1 (by linarith) (by linarith), bump0 (Or.inr (by linarith))]
            exact AddCircle.coe_period 1
          · have : (1 : ℝ) ≤ i := by exact_mod_cast h0
            rw [bump0 (Or.inr (by linarith)), bump0 (Or.inr (by linarith))]
        · have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
          rw [(hf (3 * i + x) (by positivity) (by linarith)).2,
            (hf (3 * i + 3 - x) (by linarith) (by linarith)).2,
            bump0 (Or.inr (by linarith)), bump0 (Or.inr (by linarith))])
        (x := z (1 / (4 * p + 3 * n))) (y := z (4 / (4 * p + 3 * n)))
        (Or.inl ⟨⟨0, hp⟩, ⟨0, by norm_num⟩, Or.inr ⟨by simp [z], by simp [z]⟩⟩)
      rw [(hf 1 zero_le_one (by linarith)).1, (hf 4 (by norm_num) (by linarith)).1,
        bump1 (by norm_num) (by norm_num), bump0 (Or.inr (by norm_num))] at key
      exact one_ne_zero key
    · have hp0 : (p : ℝ) = 0 := by exact_mod_cast (by omega : p = 0)
      obtain ⟨-, hn2⟩ := h.resolve_left hp
      have hn3 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      obtain ⟨f, hf⟩ := profile (d := 4 * p + 3 * n) (by linarith) (bump (3 * n - 5) (3 * n - 1))
        (by unfold bump; fun_prop)
        (by rw [bump0 (Or.inl (by linarith)), bump0 (Or.inr (by linarith))])
      have key := edges hsc (AddCircle.isCoveringMap_coe (1 : ℝ)) f (by
        rintro u v (⟨i, -⟩ | ⟨i, x, rfl, rfl⟩)
        · exact (hp i.pos).elim
        rw [if_pos rfl]
        obtain ⟨hx, hx'⟩ := x.2
        have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
        have hi' : (0 : ℝ) ≤ i := by positivity
        rw [(hf (3 * i + x) (by positivity) (by linarith)).2,
          (hf (3 * i + 3 - x) (by linarith) (by linarith)).2]
        obtain h0 | h0 | h0 : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ 2 ≤ (i : ℕ) := by omega
        · have : (i : ℝ) = 0 := by simp [h0]
          rw [bump0 (Or.inr (by linarith)), bump1 (by linarith) (by linarith)]
          exact (AddCircle.coe_period 1).symm
        · have : (i : ℝ) = 1 := by simp [h0]
          rw [bump1 (by linarith) (by linarith), bump0 (Or.inl (by linarith))]
          exact AddCircle.coe_period 1
        · have : (2 : ℝ) ≤ i := by exact_mod_cast h0
          rw [bump0 (Or.inl (by linarith)), bump0 (Or.inl (by linarith))])
        (x := z (-0 / (4 * p + 3 * n))) (y := z (-3 / (4 * p + 3 * n)))
        (Or.inr ⟨⟨0, by omega⟩, ⟨0, by norm_num⟩, by simp [z], by simp [z]⟩)
      rw [(hf 0 le_rfl (by linarith)).2, (hf 3 (by norm_num) (by linarith)).2,
        bump0 (Or.inr (by linarith)), bump1 (by linarith) (by linarith)] at key
      exact zero_ne_one key

end
