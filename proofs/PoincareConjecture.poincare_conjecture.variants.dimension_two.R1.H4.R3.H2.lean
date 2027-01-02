import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3
import Mathlib
/-!
# Loop obstructions for the surface-classification polygons

A height on the boundary of the disc changes by an integer on identified
points, and by one on a distinguished pair. Extend the corresponding point of
the unit circle over the disc and push it into the nonzero quaternions, using a
third coordinate. The quotient by the sign subgroup identifies all paired
points, and a simply connected polygon quotient would lift this map, which is
impossible at the distinguished pair. The same map handles handles and
crosscaps, including the projective plane.

Credit: @deepqntm. The polygon boundary coordinates follow Lean Eval, via the
Apache-2.0 ClassificationOfSurfaces project at e3c7230fe78d7b056a415d9ecae6f77887046b32.
-/

open Set Complex Quaternion AddCircle in
open scoped Real in
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3.H2 := by
  delta OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R3.H2
  intro D b r o p hp hsc
  let : ContractibleSpace D := Metric.contractibleSpace_closedBall (by norm_num)
  have := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have hp' : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp
  let d : ℝ := if o then 4 * p else 2 * p
  have : Fact (0 < d) := ⟨by cases o <;> simp [d, hp]⟩
  let h (s : ℝ) : ℝ := if o then max 0 (min 1 (min s (3 - s))) else min s 2
  let w (a : ℝ) : ℂ := exp (h a * (π * I))
  have h0 : w 0 = w d := by
    have : h 0 = 0 ∧ (h d = 0 ∨ h d = 2) := by cases o <;> simp [h, d] <;> grind
    obtain ⟨h1, h2 | h2⟩ := this <;> simp [w, h1, h2, ← mul_assoc]
  let e (x : AddCircle d) : D := ⟨x.toCircle, x.toCircle.2.le⟩
  obtain ⟨f, hf⟩ := (⟨_, liftIco_zero_continuous h0 (by cases o <;> simp [w, h] <;> fun_prop : Continuous w).continuousOn⟩ : C(AddCircle d, ℂ)).exists_extension'
    (show Topology.IsClosedEmbedding e from (continuous_toCircle.subtype_val.subtype_mk _).isClosedEmbedding fun _ _ H ↦
      injective_toCircle this.out.ne' (Circle.coe_injective (Subtype.mk.inj H)))
  have F (a : ℝ) (ha : a ∈ Icc 0 d) : f (b (a / d)) = w a := by
    rw [show b (a / d) = e a from Subtype.ext (by simp [b, e, Real.fourierChar_apply', toCircle_apply_mk]; ring_nf)]
    refine (congrFun hf a).trans ?_
    rcases ha.2.lt_or_eq with H | rfl
    · exact liftIco_zero_coe_apply (f := w) ⟨ha.1, H⟩
    · rw [coe_period]
      exact (liftIco_zero_coe_apply (f := w) (by simpa using this.out)).trans h0
  obtain ⟨j, hj⟩ : ∃ j : ℍ, j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 := ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl⟩
  let q (z : ℂ) : ℍ := ofComplex z + (1 - ‖z‖) • j
  have hq (z) : q z ≠ 0 := fun H => by
    have : z = 0 := Complex.ext (by simpa [q, hj] using congrArg (·.re) H) (by simpa [q, hj] using congrArg (·.imI) H)
    simpa [q, hj, this] using congrArg (·.imJ) H
  have hc : Continuous ofComplex := ofComplex.toLinearMap.continuous_of_finiteDimensional
  let g : C(D, ℍˣ) := ⟨fun z => Units.mk0 (q (f z)) (hq _), Units.isEmbedding_val₀.continuous_iff.2
    (show Continuous fun z => q (f z) by dsimp only [q]; fun_prop)⟩
  let S := Subgroup.zpowers (-1 : ℍˣ)
  have hS : IsCoveringMap (QuotientGroup.mk : ℍˣ → ℍˣ ⧸ S) :=
    (S.isQuotientCoveringMap (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩ :
      IsOfFinOrder (-1 : ℍˣ)).finite_zpowers.isDiscrete).isCoveringMap
  have key (a a' : ℝ) (n : ℕ) (H : a ∈ Icc 0 d ∧ a' ∈ Icc 0 d ∧ h a' = h a + n) :
      g (b (a' / d)) = g (b (a / d)) * (-1) ^ n := by
    ext1
    simp [g, q, F _ H.1, F _ H.2.1, w, H.2.2, add_mul, exp_add, exp_nat_mul, Complex.norm_exp, -coe_ofComplex]
  have compat (u v) (H : r o p u v) : (g u : ℍˣ ⧸ S) = g v := by
    obtain ⟨i, t, H⟩ := H
    obtain ⟨t0, t1⟩ := t.2
    have hi : (i : ℝ) + 1 ≤ p := by exact_mod_cast i.2
    have E (a a' : ℝ) (c : ℕ) (H : a ∈ Icc 0 d ∧ a' ∈ Icc 0 d ∧ h a' = h a + (c - i : ℕ)) :
        (g (b (a / d)) : ℍˣ ⧸ S) = g (b (a' / d)) := by
      rw [key a a' _ H, QuotientGroup.mk_mul_of_mem _ (pow_mem (Subgroup.mem_zpowers _) _)]
    cases o <;> [obtain ⟨rfl, rfl⟩ := H; obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := H] <;>
      [refine E _ _ 1 ?_; refine E _ _ 0 ?_; refine (E _ _ 1 ?_).symm] <;>
      clear * - t0 t1 hi hp' <;> rcases i with ⟨_ | k, hk⟩ <;> simp only [d, h] <;> grind [Nat.cast_nonneg]
  have lift (u v) (H : r o p u v) : g u = g v := by
    obtain ⟨G, ⟨h1, h2⟩, _⟩ := hS.existsUnique_continuousMap_lifts
      ⟨Quot.lift (fun x => (g x : ℍˣ ⧸ S)) compat, continuous_quot_lift _ (hS.continuous.comp g.continuous)⟩
      (Quot.mk _ u) (g u) rfl
    rw [← show G ∘ Quot.mk _ = g from hS.eq_of_comp_eq (G.continuous.comp continuous_quot_mk) g.continuous
      (funext fun x => congrFun h2 (Quot.mk _ x)) u h1]
    exact congrArg G (Quot.sound H)
  have no (x : ℍˣ) (H : x = x * (-1) ^ 1) : False :=
    absurd (congrArg (fun u : ℍˣ => (u : ℍ).re) (left_eq_mul.1 H)) (by norm_num)
  cases o
  · exact no _ ((lift (b (0 / d)) (b (1 / d)) ⟨⟨0, hp⟩, 0, by simp [d]⟩).trans
      (key 0 1 1 (by clear * - hp'; simp only [d, h]; grind)))
  · exact no _ ((lift (b (1 / d)) (b (4 / d)) ⟨⟨0, hp⟩, 0, .inr (by simp [d])⟩).symm.trans
      (key 4 1 1 (by clear * - hp'; simp only [d, h]; grind)))
