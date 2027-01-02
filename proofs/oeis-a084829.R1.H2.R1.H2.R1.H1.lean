import OMAReductions.R_oeis_a084829_R1_H2_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination

-- Step oeis-a084829.R1.H2.R1.H2.R1.H1, hypothesis H1 of reduction oeis-a084829.R1.H2.R1.H2.R1
-- Credit: @flash631
-- Source: https://oeis.org/A084829
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0a5184277e0fd4997cf4fc2e80b32dc06ad70751/reductions/oeis-a084829.R1.H2.R1.H2.R1.lean

/-!
# Oriented triangles for a spherical cover

Tilt a supporting plane about a pair of tight sites until a third
one becomes tight. A small perturbation of the support weights makes
the third site unique. The perturbed triangles still have supporting
planes through the three original unit vectors. Use the original
vectors for every length, angle and determinant.

At each vertex, cut the circle at a neighbouring ray. A supporting
triangle cannot straddle a different neighbouring ray. Its angle
therefore equals the change of phase, plus one full turn precisely
at the cut. The changes telescope under the permutation of corners.

Choose distinct heights using the same finite avoidance argument
as for the weights. Every vertex except the highest and lowest
has neighbours both above and below it. The two transitions across
its height yield two corners where it has middle height. Each
triangle has just one such corner among its three rotations.
-/

open Finset

namespace Sky

/-! ## Oriented volume and projections -/

section Frame

abbrev V := EuclideanSpace ℝ (Fin 3)

noncomputable def cp (a b : V) : V :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

noncomputable def det (a b c : V) : ℝ := inner ℝ (cp a b) c

noncomputable def gram (a b c : V) : ℝ :=
  inner ℝ b c - inner ℝ a b * inner ℝ a c

private lemma inner_coords (a b : V) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]

private lemma cp_zero (a b : V) : cp a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
private lemma cp_one (a b : V) : cp a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
private lemma cp_two (a b : V) : cp a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

private lemma det_coords (a b c : V) :
    det a b c = (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
      (a 0 * b 1 - a 1 * b 0) * c 2 := by
  simp only [det, inner_coords, cp_zero, cp_one, cp_two]

private lemma unit_inner (a : V) (ha : ‖a‖ = 1) : inner ℝ a a = 1 := by
  rw [real_inner_self_eq_norm_sq, ha, one_pow]

lemma cyc (a b c : V) : det a b c = det b c a := by
  simp only [det_coords]
  ring

lemma flip (a b c : V) : det a b c = -det a c b := by
  simp only [det_coords]
  ring

@[simp] lemma detAA (a b : V) : det a a b = 0 := by
  simp only [det_coords]
  ring

@[simp] lemma detAB (a b : V) : det a b a = 0 := by
  simp only [det_coords]
  ring

@[simp] lemma detBB (a b : V) : det a b b = 0 := by
  simp only [det_coords]
  ring

lemma cramer (a b c u Q : V) :
    det a b c * inner ℝ Q u = det u b c * inner ℝ Q a +
      det a u c * inner ℝ Q b + det a b u * inner ℝ Q c := by
  simp only [det_coords, inner_coords]
  ring

lemma cp_inner (a b c d : V) :
    inner ℝ (cp a b) (cp c d) = inner ℝ a c * inner ℝ b d - inner ℝ a d * inner ℝ b c := by
  simp only [inner_coords, cp_zero, cp_one, cp_two]
  ring

private lemma det_product (a u b c : V) :
    det a u b * det a u c =
      inner ℝ a a * (inner ℝ u u * inner ℝ b c - inner ℝ u b * inner ℝ u c) -
      inner ℝ a u * (inner ℝ a u * inner ℝ b c - inner ℝ a b * inner ℝ u c) +
      inner ℝ a c * (inner ℝ a u * inner ℝ u b - inner ℝ a b * inner ℝ u u) := by
  simp only [det_coords, inner_coords]
  ring

lemma gram_det (a b c : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    det a b c ^ 2 = 1 + 2 * inner ℝ a b * inner ℝ b c * inner ℝ a c -
      inner ℝ a b ^ 2 - inner ℝ b c ^ 2 - inner ℝ a c ^ 2 := by
  rw [pow_two, det_product, unit_inner a ha, unit_inner b hb, unit_inner c hc]
  ring

lemma cos_id (a u b c : V) (ha : ‖a‖ = 1) :
    gram a u b * gram a u c + det a u b * det a u c = gram a u u * gram a b c := by
  rw [det_product, unit_inner a ha]
  simp only [gram]
  ring

lemma sin_id (a u b c : V) (ha : ‖a‖ = 1) :
    gram a u b * det a u c - det a u b * gram a u c = gram a u u * det a b c := by
  have hu := cramer a u b c u
  have hₐ := cramer a u b c a
  rw [flip a c b, real_inner_comm a u] at hu
  rw [flip a c b, unit_inner a ha] at hₐ
  simp only [gram]
  linear_combination -hu + inner ℝ a u * hₐ

lemma norm_cross (a b c N : V) (ha : inner ℝ N a = 1)
    (hb : inner ℝ N b = 1) (hc : inner ℝ N c = 1) :
    det a b c • N = cp (b-a) (c-a) := by
  apply ext_inner_right ℝ
  intro u
  change inner ℝ (det a b c • N) u = det (b-a) (c-a) u
  have h := cramer a b c u N
  simp only [ha, hb, hc, mul_one] at h
  rw [real_inner_smul_left, h, cyc u b c, flip a u c]
  simp only [det_coords, PiLp.sub_apply]
  ring

end Frame

/-! ## Phases in the interval from −π to π -/

section Arc

lemma phase_exists (x y : ℝ) (h : x^2 + y^2 = 1) :
    ∃ p : ℝ, -Real.pi < p ∧ p ≤ Real.pi ∧ Real.cos p = x ∧ Real.sin p = y := by
  have hx₁ : -1 ≤ x := by nlinarith [sq_nonneg y, sq_nonneg (x + 1)]
  have hx₂ : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have hy_sq : 1 - x ^ 2 = y ^ 2 := by linarith
  have hcos := Real.cos_arccos hx₁ hx₂
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, ?_, Real.arccos_le_pi x, hcos, ?_⟩
    · linarith [Real.pi_pos, Real.arccos_nonneg x]
    · rw [Real.sin_arccos, hy_sq, Real.sqrt_sq hy]
  · have hy_neg : y < 0 := lt_of_not_ge hy
    have hx_strict : -1 < x := by
      nlinarith [mul_pos_of_neg_of_neg hy_neg hy_neg, sq_nonneg (x + 1)]
    have hp_lt := Real.arccos_lt_pi.mpr hx_strict
    refine ⟨-Real.arccos x, by linarith, ?_, ?_, ?_⟩
    · linarith [Real.arccos_nonneg x, Real.pi_pos]
    · rw [Real.cos_neg, hcos]
    · rw [Real.sin_neg, Real.sin_arccos, hy_sq, ← neg_sq y,
        Real.sqrt_sq (neg_nonneg.mpr hy_neg.le), neg_neg]

lemma phase_pi (p : ℝ) (hl : -Real.pi < p) (hr : p ≤ Real.pi)
    (hc : Real.cos p = -1) : p = Real.pi := by
  by_cases hp : 0 ≤ p
  · have ha := Real.arccos_cos hp hr
    rw [hc, Real.arccos_neg_one] at ha
    exact ha.symm
  · have ha : Real.arccos (Real.cos (-p)) = -p :=
      Real.arccos_cos (by linarith) (by linarith)
    rw [Real.cos_neg, hc, Real.arccos_neg_one] at ha
    linarith

lemma turn (p r c : ℝ) (pl : -Real.pi < p) (pu : p ≤ Real.pi)
    (rl : -Real.pi < r) (ru : r ≤ Real.pi)
    (hs : 0 < Real.sin (r - p)) (hc : Real.cos (r - p) = c) :
    (p < r ∧ Real.arccos c = r - p) ∨
    (0 ≤ Real.sin p ∧ Real.sin r < 0 ∧ Real.arccos c = r - p + 2 * Real.pi) := by
  by_cases hpos : 0 < r - p
  · have hu : r - p < Real.pi := by
      by_contra! hlarge
      have hshift := Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (x := r - p - 2 * Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at hshift
      exact (not_lt_of_ge hshift) hs
    refine Or.inl ⟨sub_pos.mp hpos, ?_⟩
    rw [← hc]
    exact Real.arccos_cos hpos.le hu.le
  · have hneg : r - p < -Real.pi := by
      by_contra! hlarge
      exact (not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (le_of_not_gt hpos) hlarge)) hs
    have hp : 0 < p := by linarith
    have hr : r < 0 := by linarith
    refine Or.inr ⟨Real.sin_nonneg_of_nonneg_of_le_pi hp.le pu,
      Real.sin_neg_of_neg_of_neg_pi_lt hr rl, ?_⟩
    rw [← hc, ← Real.cos_add_two_pi (r - p)]
    exact Real.arccos_cos (by linarith) (by linarith)

end Arc

/-! ## Counting middle heights -/

section Tally

private def middleHeight (a b c : ℝ) : Prop :=
  (a < b ∧ c < a) ∨ (b < a ∧ a < c)

private lemma middleHeight_next {a b c : ℝ} (ha : middleHeight a b c) :
    ¬ middleHeight b c a := by
  intro hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact lt_asymm (lt_trans ha.2 ha.1) hb.1
  · exact lt_asymm ha.1 hb.2
  · exact lt_asymm ha.1 hb.2
  · exact lt_asymm (lt_trans ha.1 ha.2) hb.1

private lemma middleHeight_exists {a b c : ℝ} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    middleHeight a b c ∨ middleHeight b c a ∨ middleHeight c a b := by
  rcases lt_or_gt_of_ne ab with hab | hba
  · rcases lt_or_gt_of_ne ca with hca | hac
    · exact Or.inl (Or.inl ⟨hab, hca⟩)
    · rcases lt_or_gt_of_ne bc with hbc | hcb
      · exact Or.inr (Or.inl (Or.inl ⟨hbc, hab⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hac, hcb⟩))
  · rcases lt_or_gt_of_ne bc with hbc | hcb
    · rcases lt_or_gt_of_ne ca with hca | hac
      · exact Or.inr (Or.inr (Or.inl ⟨hca, hbc⟩))
      · exact Or.inl (Or.inr ⟨hba, hac⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨hcb, hba⟩))

private lemma middleHeight_sum {a b c : ℝ} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    by
      classical
      exact (if middleHeight a b c then 1 else 0) +
        (if middleHeight b c a then 1 else 0) +
        (if middleHeight c a b then 1 else 0) = (1 : ℕ) := by
  classical
  rcases middleHeight_exists ab bc ca with ha | hb | hc
  · have hc : ¬ middleHeight c a b := fun hc => middleHeight_next hc ha
    simp [ha, middleHeight_next ha, hc]
  · have ha : ¬ middleHeight a b c := fun ha => middleHeight_next ha hb
    simp [hb, middleHeight_next hb, ha]
  · have hb : ¬ middleHeight b c a := fun hb => middleHeight_next hb hc
    simp [hc, middleHeight_next hc, hb]

lemma corner_count {I D : Type} [Fintype I] [Fintype D]
    (v : D → I) (r : Equiv.Perm D) (h : I → ℝ)
    (rot : ∀ d, r (r (r d)) = d)
    (diff : ∀ d, h (v d) ≠ h (v (r d)))
    (inj : Function.Injective h)
    (turns : ∀ i : I, (∃ j, h i < h j) → (∃ j, h j < h i) →
      (∃ d, v d = i ∧ h i < h (v (r d)) ∧ h (v (r (r d))) < h i) ∧
      (∃ d, v d = i ∧ h (v (r d)) < h i ∧ h i < h (v (r (r d))))) :
    6 * Fintype.card I ≤ Fintype.card D + 12 := by
  classical
  by_cases empty : IsEmpty I
  · simp
  · have allNonempty : (univ : Finset I).Nonempty :=
      univ_nonempty_iff.mpr (not_isEmpty_iff.mp empty)
    obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image univ h allNonempty
    obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image univ h allNonempty
    let f (d : D) : ℕ :=
      if middleHeight (h (v d)) (h (v (r d))) (h (v (r (r d)))) then 1 else 0
    have perRotation (d : D) : f d + f (r d) + f (r (r d)) ≤ 1 := by
      dsimp only [f]
      rw [rot d]
      have lastDiff : h (v (r (r d))) ≠ h (v d) := by
        simpa only [rot d] using diff (r (r d))
      exact (middleHeight_sum (diff d) (diff (r d)) lastDiff).le
    have reindex : (∑ d : D, f (r d)) = ∑ d : D, f d := Equiv.sum_comp r f
    have reindexTwice : (∑ d : D, f (r (r d))) = ∑ d : D, f d :=
      (Equiv.sum_comp r (fun d => f (r d))).trans reindex
    have upper : 3 * (∑ d : D, f d) ≤ Fintype.card D := by
      calc
        _ = ∑ d : D, (f d + f (r d) + f (r (r d))) := by
          simp only [Finset.sum_add_distrib, reindex, reindexTwice]
          omega
        _ ≤ ∑ _d : D, (1 : ℕ) := Finset.sum_le_sum (fun d _ => perRotation d)
        _ = _ := by simp
    let inner (i : I) := ∑ d ∈ (univ : Finset D).filter (fun d => v d = i), f d
    let interior : Finset I := ((univ : Finset I).erase lo).erase hi
    have innerLower (i : I) (mem : i ∈ interior) : 2 ≤ inner i := by
      have neHi : i ≠ hi := (mem_erase.mp mem).1
      have neLo : i ≠ lo := (mem_erase.mp (mem_erase.mp mem).2).1
      have ltHi : h i < h hi :=
        lt_of_le_of_ne (hhi i (mem_univ _)) (fun eq => neHi (inj eq))
      have ltLo : h lo < h i :=
        lt_of_le_of_ne (hlo i (mem_univ _)) (fun eq => neLo (inj eq).symm)
      obtain ⟨⟨d, hd, hdUpper, hdLower⟩, ⟨e, he, heLower, heUpper⟩⟩ :=
        turns i ⟨hi, ltHi⟩ ⟨lo, ltLo⟩
      have distinct : d ≠ e := by
        rintro rfl
        exact lt_asymm hdUpper heLower
      have fd : f d = 1 := by
        apply if_pos
        exact Or.inl ⟨hd ▸ hdUpper, hd ▸ hdLower⟩
      have fe : f e = 1 := by
        apply if_pos
        exact Or.inr ⟨he ▸ heLower, he ▸ heUpper⟩
      have selected : ({d, e} : Finset D) ⊆ univ.filter (fun x => v x = i) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [hd]
        · have eq := Finset.mem_singleton.mp hx
          simp [eq, he]
      calc
        2 = ∑ x ∈ ({d, e} : Finset D), f x := by simp [distinct, fd, fe]
        _ ≤ inner i := Finset.sum_le_sum_of_subset selected
    have lower : 2 * interior.card ≤ ∑ d : D, f d := by
      calc
        _ = ∑ _i ∈ interior, (2 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ interior, inner i := Finset.sum_le_sum innerLower
        _ ≤ ∑ i : I, inner i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = _ := Finset.sum_fiberwise univ v f
    have cardLo := Finset.pred_card_le_card_erase (s := (univ : Finset I)) (a := lo)
    have cardHi := Finset.pred_card_le_card_erase (s := (univ : Finset I).erase lo) (a := hi)
    change _ - 1 ≤ interior.card at cardHi
    rw [Finset.card_univ] at cardLo
    omega

end Tally

/-! ## Choosing support weights -/

section Avoid

open Filter
open scoped Topology

lemma avoid {E J : Type} [AddCommGroup E] [Module ℝ E] (P : E → Prop) (x₀ : E) (h₀ : P x₀)
    (near : ∀ x, P x → ∀ u, ∀ᶠ t : ℝ in 𝓝 0, P (x + t • u)) (f : J → E → ℝ)
    (lin : ∀ i x u (t : ℝ), f i (x + t • u) = f i x + t * f i u) (s : Finset J)
    (nz : ∀ i ∈ s, ∃ u, f i u ≠ 0) : ∃ x, P x ∧ ∀ i ∈ s, f i x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x₀, h₀, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x, hx, hold⟩ := ih (fun j hj => nz j (Finset.mem_insert_of_mem hj))
    by_cases hi : f i x = 0
    · obtain ⟨u, hu⟩ := nz i (Finset.mem_insert_self i s)
      have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ j ∈ s, f j (x + t • u) ≠ 0 := by
        apply (s.eventually_all).mpr
        intro j hj
        have hc : ContinuousAt (fun t : ℝ => f j x + t * f j u) 0 := by fun_prop
        have hz : f j x + (0 : ℝ) * f j u ≠ 0 := by simpa using hold j hj
        filter_upwards [hc.eventually_ne hz] with t ht
        simpa only [lin] using ht
      have ht_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hxt, ht_old⟩ :=
        (ht_pos.and (((near x hx u).and he).filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨x + t • u, hxt, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [lin, hi, zero_add]
        exact mul_ne_zero ht.ne' hu
      · exact ht_old j hj
    · refine ⟨x, hx, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · exact hold j hj

variable {I : Type}

noncomputable def gap (D : I → I → I → ℝ) (w : I → ℝ) (a b c u : I) :=
  D a b c * w u - (D u b c * w a + D a u c * w b + D a b u * w c)

structure Regular (D : I → I → I → ℝ) (p : I → I → ℝ) (w : I → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  sep : ∀ a b, a ≠ b → w a * p a b < w b
  keep : ∀ a b c u, 0 ≤ gap D w a b c u → 0 ≤ gap D (fun _ => 1) a b c u
  strict : ∀ a b c u, 0 < D a b c → u ≠ a → u ≠ b → u ≠ c → gap D w a b c u ≠ 0

private lemma small_step (A B : ℝ) (h : 0 < A) : ∀ᶠ t : ℝ in 𝓝 0, 0 < A + t * B := by
  have hc : ContinuousAt (fun t : ℝ => A + t * B) 0 := by fun_prop
  exact continuousAt_const.eventually_lt hc (by simpa using h)

private lemma gap_add_smul (D : I → I → I → ℝ) (w v : I → ℝ) (t : ℝ) (a b c u : I) :
    gap D (w + t • v) a b c u = gap D w a b c u + t * gap D v a b c u := by
  simp only [gap, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma regular_weights [Fintype I] (D : I → I → I → ℝ) (p : I → I → ℝ)
    (hp : ∀ a b, a ≠ b → p a b < 1) : ∃ w, Regular D p w := by
  classical
  let x₀ : I → ℝ := fun _ => 1
  let P (w : I → ℝ) : Prop :=
    (∀ i, 0 < w i) ∧ (∀ a b, a ≠ b → w a * p a b < w b) ∧
      (∀ a b c u, gap D x₀ a b c u < 0 → gap D w a b c u < 0)
  have h₀ : P x₀ := by
    refine ⟨fun _ => zero_lt_one, ?_, fun _ _ _ _ h => h⟩
    intro a b hab
    simpa [x₀] using hp a b hab
  have hnear : ∀ w, P w → ∀ v, ∀ᶠ t : ℝ in 𝓝 0, P (w + t • v) := by
    intro w hw v
    obtain ⟨hw_pos, hw_sep, hw_keep⟩ := hw
    have hpos : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (w + t • v) i := by
      apply Filter.eventually_all.mpr
      intro i
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        small_step (w i) (v i) (hw_pos i)
    have hsep : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b, a ≠ b →
        (w + t • v) a * p a b < (w + t • v) b := by
      refine Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun b => ?_))
      by_cases hab : a ≠ b
      · filter_upwards [small_step (w b - w a * p a b) (v b - v a * p a b)
          (sub_pos.mpr (hw_sep a b hab))] with t ht _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith only [ht]
      · exact Filter.Eventually.of_forall (fun _ h => (hab h).elim)
    have hkeep : ∀ᶠ t : ℝ in 𝓝 0, ∀ a b c u, gap D x₀ a b c u < 0 →
        gap D (w + t • v) a b c u < 0 := by
      refine Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun b =>
        Filter.eventually_all.mpr (fun c => Filter.eventually_all.mpr (fun u => ?_))))
      by_cases h : gap D x₀ a b c u < 0
      · filter_upwards [small_step (-gap D w a b c u) (-gap D v a b c u)
          (neg_pos.mpr (hw_keep a b c u h))] with t ht _
        rw [gap_add_smul]
        linarith only [ht]
      · exact Filter.Eventually.of_forall (fun _ hz => (h hz).elim)
    exact hpos.and (hsep.and hkeep)
  let f (q : I × I × I × I) (w : I → ℝ) : ℝ := gap D w q.1 q.2.1 q.2.2.1 q.2.2.2
  let s : Finset (I × I × I × I) := Finset.univ.filter fun q =>
    0 < D q.1 q.2.1 q.2.2.1 ∧ q.2.2.2 ≠ q.1 ∧ q.2.2.2 ≠ q.2.1 ∧ q.2.2.2 ≠ q.2.2.1
  have hlin : ∀ q w v (t : ℝ), f q (w + t • v) = f q w + t * f q v := by
    intro q w v t
    exact gap_add_smul D w v t q.1 q.2.1 q.2.2.1 q.2.2.2
  have hnz : ∀ q ∈ s, ∃ v, f q v ≠ 0 := by
    rintro ⟨a, b, c, u⟩ hq
    have h : 0 < D a b c ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c := by simpa [s] using hq
    obtain ⟨hD, ha, hb, hc⟩ := h
    refine ⟨fun i => if u = i then 1 else 0, ?_⟩
    change gap D (fun i => if u = i then 1 else 0) a b c u ≠ 0
    simpa only [gap, if_true, if_neg ha, if_neg hb, if_neg hc, mul_one, mul_zero,
      add_zero, sub_zero] using ne_of_gt hD
  obtain ⟨w, ⟨hw_pos, hw_sep, hw_keep⟩, hw⟩ := avoid P x₀ h₀ hnear f hlin s hnz
  refine ⟨w, ⟨hw_pos, hw_sep, ?_, ?_⟩⟩
  · intro a b c u hz
    exact le_of_not_gt (fun h => (not_lt_of_ge hz) (hw_keep a b c u h))
  · intro a b c u hD ha hb hc
    exact hw (a, b, c, u) (by simpa [s] using And.intro hD (And.intro ha (And.intro hb hc)))

end Avoid

/-! ## Supporting planes and the next site -/

section Sites

variable {I : Type}

noncomputable def q : ℝ := 1 - (137168/181416)^2/2

structure Cloud (x : I → V) : Prop where
  unit : ∀ i, ‖x i‖ = 1
  sep : ∀ a b, a ≠ b → inner ℝ (x a) (x b) < 1
  cov : ∀ N : V, N ≠ 0 → ∃ i, q * ‖N‖ < inner ℝ N (x i)

def Supports (x : I → V) (w : I → ℝ) (N : V) : Prop :=
  ∀ i, inner ℝ N (x i) ≤ w i

def Touch (x : I → V) (w : I → ℝ) (a b c : I) (N : V) : Prop :=
  Supports x w N ∧ inner ℝ N (x a) = w a ∧ inner ℝ N (x b) = w b ∧ inner ℝ N (x c) = w c

def Edge (x : I → V) (w : I → ℝ) (a b : I) : Prop :=
  a ≠ b ∧ ∃ N, Supports x w N ∧ inner ℝ N (x a) = w a ∧ inner ℝ N (x b) = w b

def Face (x : I → V) (w : I → ℝ) (a b c : I) : Prop :=
  0 < det (x a) (x b) (x c) ∧ ∃ N, Touch x w a b c N

structure Net (x : I → V) (w : I → ℝ) : Prop extends Cloud x where
  pos : ∀ i, 0 < w i
  gapPos : ∀ a b, a ≠ b → w a * inner ℝ (x a) (x b) < w b
  lift_one : ∀ {a b c}, Face x w a b c → ∃ N, Touch x (fun _ => 1) a b c N
  untie : ∀ {a b c u N}, 0 < det (x a) (x b) (x c) → Touch x w a b c N →
    inner ℝ N (x u) = w u → u ≠ a → u ≠ c → u = b

variable {x : I → V} {w : I → ℝ} {a b c : I}

lemma Edge.symm (h : Edge x w a b) : Edge x w b a := by
  obtain ⟨hab,N,hs,ha,hb⟩ := h
  exact ⟨hab.symm,N,hs,hb,ha⟩

lemma Face.rotate (h : Face x w a b c) : Face x w b c a := by
  obtain ⟨hd,N,hs,ha,hb,hc⟩ := h
  exact ⟨by rwa [cyc (x a)] at hd,N,hs,hb,hc,ha⟩

lemma Face.edge (h : Face x w a b c) : Edge x w a b := by
  obtain ⟨hd,N,hs,ha,hb,_⟩ := h
  exact ⟨fun e => by rw [e,detAA] at hd; exact lt_irrefl _ hd, N, hs, ha, hb⟩

lemma Face.last (h : Face x w a b c) : Edge x w a c := h.rotate.rotate.edge.symm

lemma unit_dot (U : Cloud x) (i : I) : inner ℝ (x i) (x i) = 1 := by
  rw [real_inner_self_eq_norm_sq, U.unit, one_pow]

lemma Cloud.positive (U : Cloud x) (N : V) (h : N ≠ 0) : ∃ i, 0 < inner ℝ N (x i) := by
  obtain ⟨i, hi⟩ := U.cov N h
  have hq : 0 < q := by norm_num [q]
  exact ⟨i,(mul_nonneg hq.le (norm_nonneg _)).trans_lt hi⟩

lemma edge_gram (U : Net x w) (h : Edge x w a b) : 0 < gram (x a) (x b) (x b) := by
  obtain ⟨hab,N,_,ha,hb⟩ := h
  have lo : -1 < inner ℝ (x a) (x b) := by
    have e : x a + x b ≠ 0 := by
      intro e
      have H := congrArg (fun z => inner ℝ N z) e
      simp only [inner_add_right, ha, hb, inner_zero_right] at H
      exact (add_pos (U.pos a) (U.pos b)).ne' H
    have sqn := sq_pos_of_pos (norm_pos_iff.mpr e)
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, unit_dot U.toCloud, unit_dot U.toCloud,
      real_inner_comm (x a) (x b)] at sqn
    linarith
  rw [gram, unit_dot U.toCloud]
  nlinarith only [mul_pos (sub_pos.mpr (U.sep a b hab)) (sub_pos.mpr lo)]

lemma edge_cross (U : Net x w) (h : Edge x w a b) : cp (x a) (x b) ≠ 0 := by
  have t : 0 < inner ℝ (cp (x a) (x b)) (cp (x a) (x b)) := by
    rw [cp_inner, unit_dot U.toCloud a, one_mul, real_inner_comm (x a) (x b)]
    exact edge_gram U h
  intro z
  rw [z, inner_zero_left] at t
  exact lt_irrefl _ t

/-- Tilt a supporting plane about a tight pair until a third constraint is tight. -/
lemma pivot [Fintype I] (U : Net x w) (e : Edge x w a b) : ∃ c, Face x w a b c := by
  classical
  obtain ⟨i, hi⟩ := U.toCloud.positive _ (edge_cross U e)
  obtain ⟨_,N,hs,ha,hb⟩ := e
  let D (z : I) := det (x a) (x b) (x z)
  let l (z : I) := (w z - inner ℝ N (x z)) / D z
  let S := univ.filter fun z => 0 < D z
  obtain ⟨c,hc,hmin⟩ := S.exists_min_image l ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hd : 0 < D c := (mem_filter.mp hc).2
  have ht : 0 ≤ l c := div_nonneg (sub_nonneg.mpr (hs c)) hd.le
  let M := N + l c • cp (x a) (x b)
  have val (z : I) : inner ℝ M (x z) = inner ℝ N (x z) + l c * D z := by
    rw [show M = N + l c • cp (x a) (x b) from rfl, inner_add_left, real_inner_smul_left]
    rfl
  refine ⟨c,hd,M,?_,?_,?_,?_⟩
  · intro z
    rw [val]
    by_cases h : 0 < D z
    · have hl := (le_div_iff₀ h).mp (hmin z (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith only [hl]
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h))).trans (hs z)
  · rw [val,ha,show D a = 0 from detAB _ _,mul_zero,add_zero]
  · rw [val,hb,show D b = 0 from detBB _ _,mul_zero,add_zero]
  · rw [val,show l c * D c = w c - inner ℝ N (x c) from div_mul_cancel₀ _ hd.ne']
    ring

lemma unique_third (U : Net x w) {u : I} (hc : Face x w a b c) (hu : Face x w a b u) :
    u = c := by
  have h1 := hu.last.1
  have h2 := hu.rotate.edge.1
  obtain ⟨D,N,ns,na,nb,nc⟩ := hc
  obtain ⟨E,P,ps,pa,pb,pu⟩ := hu
  have h := cramer (x a) (x b) (x c) (x u) (P-N)
  simp only [inner_sub_left, pa, na, pb, nb, pu, nc, sub_self, mul_zero, zero_add] at h
  have hle : w u - inner ℝ N (x u) ≤ 0 := by
    apply le_of_mul_le_mul_left _ D
    rw [mul_zero, h]
    exact mul_nonpos_of_nonneg_of_nonpos E.le (sub_nonpos.mpr (ps c))
  have hrot : 0 < det (x b) (x c) (x a) := by rwa [cyc (x a)] at D
  exact U.untie hrot ⟨ns,nb,nc,na⟩ (le_antisymm (ns u) (sub_nonpos.mp hle)) h2.symm h1.symm

end Sites

/-! ## Higher and lower neighbours -/

section Reach

variable {I : Type} [Fintype I] {x : I → V} {w : I → ℝ}

noncomputable def height (x : I → V) (w : I → ℝ) (F : V) (a : I) :=
  inner ℝ F (x a) / w a

private noncomputable def reachGap (x : I → V) (w : I → ℝ) (a b : I) : ℝ :=
  w b - w a * inner ℝ (x a) (x b)

private noncomputable def reachRatio (x : I → V) (w : I → ℝ) (a : I) (P : V) (b : I) : ℝ :=
  inner ℝ P (x b) / reachGap x w a b

private lemma max_ratio_edge (U : Net x w) (a : I) (P : V) (hn : P ≠ 0)
    (orth : inner ℝ P (x a) = 0) :
    ∃ b, Edge x w a b ∧ ∀ i, a ≠ i → reachRatio x w a P i ≤ reachRatio x w a P b := by
  classical
  obtain ⟨i, hi⟩ := U.toCloud.positive P hn
  have ai : a ≠ i := by
    rintro rfl
    rw [orth] at hi
    exact (lt_irrefl _) hi
  let s := (univ : Finset I).erase a
  have imem : i ∈ s := mem_erase.mpr ⟨ai.symm, mem_univ _⟩
  obtain ⟨b, bmem, hmax⟩ := s.exists_max_image (reachRatio x w a P) ⟨i, imem⟩
  have ab : a ≠ b := (mem_erase.mp bmem).1.symm
  have gapPos (j : I) (aj : a ≠ j) : 0 < reachGap x w a j :=
    sub_pos.mpr (U.gapPos a j aj)
  let M := reachRatio x w a P b
  have maxLe (j : I) (aj : a ≠ j) : reachRatio x w a P j ≤ M :=
    hmax j (mem_erase.mpr ⟨aj.symm, mem_univ _⟩)
  have Mpos : 0 < M :=
    (show 0 < reachRatio x w a P i from div_pos hi (gapPos i ai)).trans_le (maxLe i ai)
  let N : V := w a • x a + M⁻¹ • P
  have val (j : I) : inner ℝ N (x j) =
      w a * inner ℝ (x a) (x j) + M⁻¹ * inner ℝ P (x j) := by
    simp only [N, inner_add_left, real_inner_smul_left]
  have atA : inner ℝ N (x a) = w a := by
    rw [val, unit_dot U.toCloud, orth, mul_one, mul_zero, add_zero]
  have inverseMul : M⁻¹ * M = 1 := inv_mul_cancel₀ Mpos.ne'
  refine ⟨b, ⟨ab, N, ?_, atA, ?_⟩, maxLe⟩
  · intro j
    by_cases aj : a = j
    · subst j
      exact atA.le
    · have bound := (div_le_iff₀ (gapPos j aj)).mp (maxLe j aj)
      have scaled := mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr Mpos.le)
      rw [← mul_assoc, inverseMul, one_mul] at scaled
      rw [val]
      dsimp only [reachGap] at scaled
      linarith only [scaled]
  · have tight : M * reachGap x w a b = inner ℝ P (x b) :=
      div_mul_cancel₀ _ (gapPos b ab).ne'
    rw [val, ← tight, ← mul_assoc, inverseMul, one_mul, reachGap]
    ring

private lemma nonzero_perpendicular (z : V) : ∃ P : V, P ≠ 0 ∧ inner ℝ P z = 0 := by
  have coords (P : V) := inner_coords P z
  by_cases hz : z 0 = 0
  · let P : V := !₂[1, 0, 0]
    refine ⟨P, ?_, ?_⟩
    · intro eq
      have h : (1 : ℝ) = 0 := congrArg (fun t : V => t 0) eq
      exact one_ne_zero h
    · rw [coords]
      change (1 : ℝ) * z 0 + 0 * z 1 + 0 * z 2 = 0
      simp [hz]
  · let P : V := !₂[-z 1, z 0, 0]
    refine ⟨P, ?_, ?_⟩
    · intro eq
      exact hz (congrArg (fun t : V => t 1) eq)
    · rw [coords]
      change (-z 1) * z 0 + z 0 * z 1 + 0 * z 2 = 0
      ring

lemma some_edge (U : Net x w) (a : I) : ∃ b, Edge x w a b := by
  obtain ⟨P, hn, orth⟩ := nonzero_perpendicular (x a)
  obtain ⟨b, hb, _⟩ := max_ratio_edge U a P hn orth
  exact ⟨b, hb⟩

lemma uphill (U : Net x w) (F : V) (a : I)
    (h : ∃ i, height x w F a < height x w F i) :
    ∃ b, Edge x w a b ∧ height x w F a < height x w F b := by
  let P := F - inner ℝ F (x a) • x a
  have proj (j : I) : inner ℝ P (x j) =
      inner ℝ F (x j) - inner ℝ F (x a) * inner ℝ (x a) (x j) := by
    simp only [P, inner_sub_left, real_inner_smul_left]
  have orth : inner ℝ P (x a) = 0 := by
    rw [proj, unit_dot U.toCloud, mul_one, sub_self]
  have compare (j : I) (aj : a ≠ j) :
      height x w F a < height x w F j ↔ height x w F a < reachRatio x w a P j := by
    have gj : 0 < reachGap x w a j := sub_pos.mpr (U.gapPos a j aj)
    unfold height reachRatio
    rw [div_lt_div_iff₀ (U.pos a) (U.pos j), div_lt_div_iff₀ (U.pos a) gj,
      proj, reachGap, mul_sub, sub_mul]
    constructor <;> intro hlt <;> nlinarith only [hlt]
  obtain ⟨i, hi⟩ := h
  have ai : a ≠ i := by
    rintro rfl
    exact (lt_irrefl _) hi
  have improved := (compare i ai).mp hi
  by_cases zero : P = 0
  · have zeroRatio (j : I) : reachRatio x w a P j = 0 := by
      simp [reachRatio, zero]
    obtain ⟨b, hb⟩ := some_edge U a
    rw [zeroRatio i] at improved
    exact ⟨b, hb, (compare b hb.1).mpr (by simpa only [zeroRatio b] using improved)⟩
  · obtain ⟨b, hb, hmax⟩ := max_ratio_edge U a P zero orth
    exact ⟨b, hb, (compare b hb.1).mpr (improved.trans_le (hmax i ai))⟩

lemma downhill (U : Net x w) (F : V) (a : I)
    (h : ∃ i, height x w F i < height x w F a) :
    ∃ b, Edge x w a b ∧ height x w F b < height x w F a := by
  have negHeight (j : I) : height x w (-F) j = - height x w F j := by
    simp only [height, inner_neg_left, neg_div]
  obtain ⟨i, hi⟩ := h
  have hneg : ∃ j, height x w (-F) a < height x w (-F) j :=
    ⟨i, by simpa only [negHeight, neg_lt_neg_iff] using hi⟩
  obtain ⟨b, hb, hbHeight⟩ := uphill U (-F) a hneg
  exact ⟨b, hb, by simpa only [negHeight, neg_lt_neg_iff] using hbHeight⟩

end Reach

/-! ## Recovering the original support planes -/

section Lift

variable {I : Type} {x : I → V} {w : I → ℝ}

private lemma gap_eq_support {a b c u : I} {N : V}
    (ha : inner ℝ N (x a) = w a) (hb : inner ℝ N (x b) = w b)
    (hc : inner ℝ N (x c) = w c) :
    gap (fun i j k => det (x i) (x j) (x k)) w a b c u =
      det (x a) (x b) (x c) * (w u - inner ℝ N (x u)) := by
  have eq := cramer (x a) (x b) (x c) (x u) N
  rw [ha, hb, hc] at eq
  rw [gap, mul_sub, eq]

variable [Fintype I]

lemma build_net (U : Cloud x) : ∃ w, Net x w := by
  let D (a b c : I) := det (x a) (x b) (x c)
  let p (a b : I) := inner ℝ (x a) (x b)
  obtain ⟨v, hv⟩ := regular_weights D p U.sep
  refine ⟨v, { toCloud := U, pos := hv.pos, gapPos := hv.sep, lift_one := ?_, untie := ?_ }⟩
  · intro a b c hf
    obtain ⟨hD, N, hs, ha, hb, hc⟩ := hf
    let P : V := (D a b c)⁻¹ • (cp (x b) (x c) + cp (x c) (x a) + cp (x a) (x b))
    have val (i : I) : inner ℝ P (x i) =
        (D a b c)⁻¹ * (D i b c + D a i c + D a b i) := by
      simp only [P, real_inner_smul_left, inner_add_left]
      change (D a b c)⁻¹ * (det (x b) (x c) (x i) + det (x c) (x a) (x i) +
        det (x a) (x b) (x i)) = _
      rw [← cyc (x i) (x b) (x c), cyc (x c) (x a) (x i)]
    have invD : (D a b c)⁻¹ * D a b c = 1 := inv_mul_cancel₀ hD.ne'
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro i
      have weighted : 0 ≤ gap D v a b c i := by
        rw [gap_eq_support ha hb hc]
        exact mul_nonneg hD.le (sub_nonneg.mpr (hs i))
      have bound : D i b c + D a i c + D a b i ≤ D a b c := by
        simpa only [gap, mul_one, sub_nonneg] using hv.keep a b c i weighted
      change inner ℝ P (x i) ≤ 1
      rw [val]
      exact (mul_le_mul_of_nonneg_left bound (inv_nonneg.mpr hD.le)).trans_eq invD
    · change inner ℝ P (x a) = 1
      rw [val]
      simpa only [D, detAA, detAB, detBB, add_zero, zero_add] using invD
    · change inner ℝ P (x b) = 1
      rw [val]
      simpa only [D, detAA, detAB, detBB, add_zero, zero_add] using invD
    · change inner ℝ P (x c) = 1
      rw [val]
      simpa only [D, detAA, detAB, detBB, add_zero, zero_add] using invD
  · intro a b c u N hD ht hu hua huc
    obtain ⟨_, ha, hb, hc⟩ := ht
    by_contra hub
    apply hv.strict a b c u hD hua hub huc
    rw [gap_eq_support ha hb hc, hu, sub_self, mul_zero]

lemma generic_height (U : Net x w) : ∃ F : V, Function.Injective (height x w F) := by
  classical
  let s : Finset (I × I) := univ.filter (fun p => p.1 ≠ p.2)
  let f (p : I × I) (F : V) :=
    inner ℝ F (x p.1) * w p.2 - inner ℝ F (x p.2) * w p.1
  have lin (p : I × I) (F P : V) (t : ℝ) :
      f p (F + t • P) = f p F + t * f p P := by
    simp only [f, inner_add_left, real_inner_smul_left]
    ring
  have nz : ∀ p ∈ s, ∃ F, f p F ≠ 0 := by
    rintro ⟨a, b⟩ hmem
    have ab : a ≠ b := (mem_filter.mp hmem).2
    refine ⟨x a, ne_of_gt ?_⟩
    dsimp only [f]
    rw [unit_dot U.toCloud, one_mul, sub_pos, mul_comm]
    exact U.gapPos a b ab
  obtain ⟨F, _, hF⟩ := avoid (fun _ : V => True) 0 trivial
    (fun _ _ _ => Filter.Eventually.of_forall (fun _ => trivial)) f lin s nz
  refine ⟨F, ?_⟩
  intro a b eq
  by_contra ab
  have hmem : (a, b) ∈ s := mem_filter.mpr ⟨mem_univ _, ab⟩
  apply hF (a, b) hmem
  exact sub_eq_zero.mpr ((div_eq_div_iff (U.pos a).ne' (U.pos b).ne').mp eq)

end Lift

/-! ## Permutations of corners -/

section Darts

variable {I : Type}

abbrev Dart (x : I → V) (w : I → ℝ) :=
  {p : I × I × I // Face x w p.1 p.2.1 p.2.2}

variable {x : I → V} {w : I → ℝ}

def fstD (d : Dart x w) : I := d.val.1
def sndD (d : Dart x w) : I := d.val.2.1
def endD (d : Dart x w) : I := d.val.2.2

lemma corners (d : Dart x w) : Face x w (fstD d) (sndD d) (endD d) := d.property

def rot : Equiv.Perm (Dart x w) where
  toFun d := ⟨(sndD d, endD d, fstD d), (corners d).rotate⟩
  invFun d := ⟨(endD d, fstD d, sndD d), (corners d).rotate.rotate⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma dart_ext (U : Net x w) {d e : Dart x w}
    (h : fstD d = fstD e) (k : sndD d = sndD e) : d = e := by
  have g := corners e
  rw [← h, ← k] at g
  have l : endD d = endD e := unique_third U g (corners d)
  exact Subtype.ext (Prod.ext h (Prod.ext k l))

variable [Fintype I]

lemma make_dart (U : Net x w) {a b : I} (h : Edge x w a b) :
    ∃ d : Dart x w, fstD d = a ∧ sndD d = b := by
  obtain ⟨c,hc⟩ := pivot U h
  exact ⟨⟨(a,b,c),hc⟩,rfl,rfl⟩

/-- Switch to the other triangle on a given edge, reversing its orientation. -/
noncomputable def partner (U : Net x w) (d : Dart x w) : Dart x w :=
  let h := pivot U (corners d).rotate.edge.symm
  ⟨(Classical.choose h, endD d, sndD d), (Classical.choose_spec h).rotate.rotate⟩

lemma paired (U : Net x w) (d : Dart x w) : partner U (partner U d) = d := by
  apply rot.injective
  exact dart_ext U rfl rfl

noncomputable def swapD (U : Net x w) : Equiv.Perm (Dart x w) where
  toFun := partner U
  invFun := partner U
  left_inv := paired U
  right_inv := paired U

/-- Advance one position about the first vertex. -/
noncomputable def forward (U : Net x w) : Equiv.Perm (Dart x w) :=
  (rot.trans (swapD U)).trans rot

lemma forward_fst (U : Net x w) (d : Dart x w) : fstD (forward U d) = fstD d := rfl
lemma forward_snd (U : Net x w) (d : Dart x w) : sndD (forward U d) = endD d := rfl

open scoped Classical

/-- If an increment wraps once at the reference neighbour, all increments add to one turn. -/
lemma sum_steps (U : Net x w) {a u : I} (hu : Edge x w a u) (p : I → ℝ)
    (f : Dart x w → ℝ)
    (hf : ∀ d, fstD d = a → f d = p (endD d) - p (sndD d) +
      (if sndD d = u then 2 * Real.pi else 0)) :
    ∑ d ∈ univ.filter (fun d => fstD d = a), f d = 2 * Real.pi := by
  let S : Finset (Dart x w) := univ.filter (fun d => fstD d = a)
  have shift : ∑ d ∈ S, p (endD d) = ∑ d ∈ S, p (sndD d) := by
    refine sum_bij (fun d _ => forward U d) (fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h => (forward U).injective h) ?_ (fun _ _ => rfl)
    intro e he
    obtain ⟨d,rfl⟩ := (forward U).surjective e
    exact ⟨d,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩,rfl⟩
  obtain ⟨r,hr,hr'⟩ := make_dart U hu
  have hrS : r ∈ S := mem_filter.mpr ⟨mem_univ _,hr⟩
  have single : ∑ d ∈ S, (if sndD d = u then 2 * Real.pi else 0) = 2 * Real.pi := by
    rw [sum_eq_single_of_mem r hrS]
    · exact if_pos hr'
    intro d hd hn
    exact if_neg fun h => hn (dart_ext U (((mem_filter.mp hd).2).trans hr.symm) (h.trans hr'.symm))
  calc
    _ = ∑ d ∈ S, (p (endD d) - p (sndD d) + (if sndD d = u then 2 * Real.pi else 0)) :=
      sum_congr rfl fun d hd => hf d (mem_filter.mp hd).2
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, shift, sub_self, zero_add, single]

/-- A neighbour of least phase outside P must be preceded by a neighbour in P. -/
lemma transition (U : Net x w) {a u : I} (P : I → Prop)
    (hu : P u) (out : ∃ b, Edge x w a b ∧ ¬P b)
    (p : I → ℝ) (inc : ∀ b c, Face x w a b c → b ≠ u → p b < p c) :
    ∃ d : Dart x w, fstD d = a ∧ P (sndD d) ∧ ¬P (endD d) := by
  let S : Finset I := univ.filter fun b => Edge x w a b ∧ ¬P b
  obtain ⟨b,hb⟩ := out
  obtain ⟨c,hc,hm⟩ := S.exists_min_image p ⟨b, mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  obtain ⟨hac,nc⟩ := (mem_filter.mp hc).2
  obtain ⟨e,ha,he⟩ := make_dart U hac
  obtain ⟨d,rfl⟩ := (forward U).surjective e
  rw [forward_fst] at ha
  rw [forward_snd] at he
  refine ⟨d,ha,?_,he.symm ▸ nc⟩
  by_contra hn
  have face := corners d
  rw [ha] at face
  have hlt := inc _ _ face (fun eq => hn (eq.symm ▸ hu))
  rw [he] at hlt
  exact hlt.not_ge (hm (sndD d) (mem_filter.mpr ⟨mem_univ _,face.edge,hn⟩))

end Darts

/-! ## The cut at one neighbouring ray -/

section Phases

noncomputable def radius (a b : V) := Real.sqrt (gram a b b)
noncomputable def cosine (a b c : V) :=
  gram a b c / (radius a b * radius a c)

variable {I : Type} {x : I → V} {w : I → ℝ} {a b c u : I}

lemma rad_pos (U : Net x w) (h : Edge x w a b) : 0 < radius (x a) (x b) :=
  Real.sqrt_pos.mpr (edge_gram U h)

lemma rad_sq (U : Net x w) (h : Edge x w a b) :
    radius (x a) (x b) ^ 2 = gram (x a) (x b) (x b) :=
  Real.sq_sqrt (edge_gram U h).le

def Phase (x : I → V) (a u b : I) (t : ℝ) : Prop :=
  -Real.pi < t ∧ t ≤ Real.pi ∧
    Real.cos t = -gram (x a) (x u) (x b) / (radius (x a) (x u) * radius (x a) (x b)) ∧
    Real.sin t = -det (x a) (x u) (x b) / (radius (x a) (x u) * radius (x a) (x b))

lemma get_phase (U : Net x w) (hu : Edge x w a u) :
    ∃ p : I → ℝ, ∀ b, Edge x w a b → Phase x a u b (p b) := by
  classical
  have h : ∀ b, ∃ t, Edge x w a b → Phase x a u b t := by
    intro b
    by_cases hb : Edge x w a b
    · have he := cos_id (x a) (x u) (x b) (x b) (U.unit a)
      let L := radius (x a) (x u) * radius (x a) (x b)
      have hp : 0 < L := mul_pos (rad_pos U hu) (rad_pos U hb)
      have eq : (-gram (x a) (x u) (x b) / L)^2 + (-det (x a) (x u) (x b) / L)^2 = 1 := by
        rw [div_pow, div_pow, ← add_div, neg_sq, neg_sq, div_eq_iff (pow_ne_zero 2 hp.ne'), one_mul]
        unfold L
        rw [mul_pow, rad_sq U hu, rad_sq U hb]
        simpa only [pow_two] using he
      obtain ⟨p,hp'⟩ := phase_exists _ _ eq
      exact ⟨p,fun _ => hp'⟩
    · exact ⟨0, fun h' => (hb h').elim⟩
  exact Classical.axiomOfChoice h

lemma phase_full (U : Net x w) (hu : Edge x w a u) {t : ℝ} (h : Phase x a u u t) :
    t = Real.pi := by
  refine phase_pi t h.1 h.2.1 ?_
  rw [h.2.2.1, ← pow_two, rad_sq U hu, neg_div, div_self (edge_gram U hu).ne']

lemma phase_diff (U : Net x w) (hu : Edge x w a u) (f : Face x w a b c) {p r : ℝ}
    (hp : Phase x a u b p) (hr : Phase x a u c r) :
    0 < Real.sin (r - p) ∧ Real.cos (r - p) = cosine (x a) (x b) (x c) := by
  have lb := rad_pos U f.edge
  have lc := rad_pos U f.last
  have lu := rad_pos U hu
  have h1 := cos_id (x a) (x u) (x b) (x c) (U.unit a)
  have h2 := sin_id (x a) (x u) (x b) (x c) (U.unit a)
  rw [← rad_sq U hu] at h1 h2
  constructor
  · have h : Real.sin (r - p) =
        det (x a) (x b) (x c) / (radius (x a) (x b) * radius (x a) (x c)) := by
      rw [Real.sin_sub, hr.2.2.2, hp.2.2.1, hr.2.2.1, hp.2.2.2]
      field_simp
      linarith only [h2]
    rw [h]
    exact div_pos f.1 (mul_pos lb lc)
  · rw [cosine, Real.cos_sub, hr.2.2.1, hp.2.2.1, hr.2.2.2, hp.2.2.2]
    field_simp
    linarith only [h1]

/-- A supporting pair cannot lie strictly between the two rays of a supported triangle. -/
lemma cut_only (U : Net x w) (hu : Edge x w a u) (f : Face x w a b c)
    (h1 : 0 ≤ det (x a) (x b) (x u)) (h2 : 0 < det (x a) (x u) (x c)) : u = b := by
  obtain ⟨hau,P,sp,pa,pu⟩ := hu
  obtain ⟨hd,N,ht⟩ := f
  obtain ⟨sn,na,nb,nc⟩ := ht
  have eq := cramer (x a) (x b) (x c) (x u) (P-N)
  simp only [inner_sub_left, pu, pa, na, nb, nc, sub_self, mul_zero, zero_add] at eq
  have hn : w u - inner ℝ N (x u) ≤ 0 := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_zero,eq]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h2.le (sub_nonpos.mpr (sp b)))
      (mul_nonpos_of_nonneg_of_nonpos h1 (sub_nonpos.mpr (sp c)))
  have huc : u ≠ c := by
    intro e
    rw [e,detBB] at h2
    exact lt_irrefl _ h2
  exact U.untie hd ⟨sn,na,nb,nc⟩ (le_antisymm (sn u) (sub_nonpos.mp hn)) hau.symm huc

lemma phase_turn (U : Net x w) (hu : Edge x w a u) (p : I → ℝ)
    (hp : ∀ z, Edge x w a z → Phase x a u z (p z)) (f : Face x w a b c) :
    (b ≠ u ∧ p b < p c ∧ Real.arccos (cosine (x a) (x b) (x c)) = p c - p b) ∨
    (b = u ∧ Real.arccos (cosine (x a) (x b) (x c)) = p c - p b + 2 * Real.pi) := by
  have hb := hp b f.edge
  have hc := hp c f.last
  obtain ⟨hs,hd⟩ := phase_diff U hu f hb hc
  rcases turn _ _ _ hb.1 hb.2.1 hc.1 hc.2.1 hs hd with ⟨hlt,hg⟩ | ⟨h1,h2,hg⟩
  · refine Or.inl ⟨?_,hlt,hg⟩
    intro e
    rw [e, phase_full U hu (hp u hu)] at hlt
    exact hlt.not_ge hc.2.1
  · rw [hb.2.2.2] at h1
    rw [hc.2.2.2] at h2
    have hu' := rad_pos U hu
    have t1 := (le_div_iff₀ (mul_pos hu' (rad_pos U f.edge))).mp h1
    have t2 := (div_lt_iff₀ (mul_pos hu' (rad_pos U f.last))).mp h2
    rw [zero_mul] at t1 t2
    refine Or.inr ⟨(cut_only U hu f ?_ (neg_neg_iff_pos.mp t2)).symm,hg⟩
    rwa [Sky.flip (x a) (x b)]

end Phases

/-! ## Total angle and number of corners -/

section Stars

variable {I : Type} [Fintype I] {x : I → V} {w : I → ℝ}

open scoped Classical

/-- The ordinary angle of the two tangent rays at the first label. -/
noncomputable def alpha (x : I → V) (w : I → ℝ) (d : Dart x w) :=
  Real.arccos (cosine (x (fstD d)) (x (sndD d)) (x (endD d)))

lemma angle_sum (U : Net x w) (a : I) :
    ∑ d ∈ univ.filter (fun d => fstD d = a), alpha x w d = 2 * Real.pi := by
  obtain ⟨u,hu⟩ := some_edge U a
  obtain ⟨p,hp⟩ := get_phase U hu
  refine sum_steps U hu p (alpha x w) ?_
  intro d hd
  have f := corners d
  unfold alpha
  rw [hd] at f ⊢
  rcases phase_turn U hu p hp f with ⟨hne,_,ht⟩ | ⟨he,ht⟩
  · rw [if_neg hne, add_zero, ht]
  · rw [if_pos he, ht]

lemma side_change (U : Net x w) (a : I) (P : I → Prop)
    (yes : ∃ b, Edge x w a b ∧ P b) (no : ∃ b, Edge x w a b ∧ ¬P b) :
    ∃ d : Dart x w, fstD d = a ∧ P (sndD d) ∧ ¬P (endD d) := by
  obtain ⟨u,hu,pu⟩ := yes
  obtain ⟨p,hp⟩ := get_phase U hu
  apply transition U P pu no p
  intro b c f ne
  rcases phase_turn U hu p hp f with h | h
  · exact h.2.1
  · exact (ne h.1).elim

lemma many_darts (U : Net x w) (F : V) (inj : Function.Injective (height x w F)) :
    6 * Fintype.card I ≤ Fintype.card (Dart x w) + 12 := by
  let h := height x w F
  refine corner_count (fstD (x := x) (w := w)) rot h (fun _ => rfl) ?_ inj ?_
  · intro d eq
    exact (corners d).edge.1 (inj eq)
  intro a up down
  obtain ⟨b,hb,ab⟩ := uphill U F a up
  obtain ⟨c,hc,ca⟩ := downhill U F a down
  have ne : ∀ d : Dart x w, fstD d = a → h a ≠ h (endD d) := by
    intro d hd he
    exact (corners d).last.1 (hd.trans (inj he))
  constructor
  · obtain ⟨d,hd,h1,h2⟩ := side_change U a (fun z => h a < h z)
      ⟨b,hb,ab⟩ ⟨c,hc,ca.not_gt⟩
    exact ⟨d,hd,h1,lt_of_le_of_ne (le_of_not_gt h2) (ne d hd).symm⟩
  · obtain ⟨d,hd,h1,h2⟩ := side_change U a (fun z => h z < h a)
      ⟨c,hc,ca⟩ ⟨b,hb,ab.not_gt⟩
    exact ⟨d,hd,h1,lt_of_le_of_ne (le_of_not_gt h2) (ne d hd)⟩

end Stars

/-! ## Lengths and the paired-edge inequality -/

section Measure

noncomputable def root (x y z : ℝ) :=
  Real.sqrt (4*y^2*z^2 - (y^2 + z^2 - x^2)^2 - x^2*y^2*z^2)

noncomputable def gval (a b c : V) :=
  (dist b c ^ 2 - dist c a ^ 2 - dist a b ^ 2) /
    root (dist b c) (dist c a) (dist a b)

lemma chord_sq (a b : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    dist a b ^ 2 = 2 - 2 * inner ℝ a b := by
  rw [dist_eq_norm, norm_sub_sq_real, ha, hb]
  ring

private lemma measure_det_chord (a b c : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) :
    (2 * det a b c) ^ 2 = 4 * dist c a ^ 2 * dist a b ^ 2 -
      (dist c a ^ 2 + dist a b ^ 2 - dist b c ^ 2) ^ 2 -
      dist b c ^ 2 * dist c a ^ 2 * dist a b ^ 2 := by
  rw [mul_pow, gram_det a b c ha hb hc, chord_sq c a hc ha, chord_sq a b ha hb,
    chord_sq b c hb hc, real_inner_comm a c]
  ring

lemma root_eq (a b c : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : 0 < det a b c) :
    root (dist b c) (dist c a) (dist a b) = 2 * det a b c := by
  rw [root, ← measure_det_chord a b c ha hb hc, Real.sqrt_sq (by positivity)]

private lemma measure_cs_chord (b c N : V) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hB : inner ℝ N b = 1) (hC : inner ℝ N c = 1) :
    4 ≤ ‖N‖ ^ 2 * (4 - dist b c ^ 2) := by
  have hcs := real_inner_le_norm N (b + c)
  rw [inner_add_right, hB, hC] at hcs
  have hsq := (sq_le_sq₀ (by norm_num : 0 ≤ (1 + 1 : ℝ))
    (mul_nonneg (norm_nonneg N) (norm_nonneg (b + c)))).2 hcs
  have hsum : ‖b + c‖ ^ 2 = 4 - dist b c ^ 2 := by
    rw [norm_add_sq_real, hb, hc, chord_sq b c hb hc]
    ring
  rw [mul_pow, hsum] at hsq
  norm_num at hsq
  exact hsq

private lemma measure_support_chord (a b c N : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hA : inner ℝ N a = 1) (hB : inner ℝ N b = 1)
    (hC : inner ℝ N c = 1) :
    (2 * det a b c) ^ 2 * ‖N‖ ^ 2 = 4 * dist c a ^ 2 * dist a b ^ 2 -
      (dist c a ^ 2 + dist a b ^ 2 - dist b c ^ 2) ^ 2 := by
  have hinner := congrArg (fun v : V => inner ℝ v v) (norm_cross a b c N hA hB hC)
  change inner ℝ (det a b c • N) (det a b c • N) =
    inner ℝ (cp (b-a) (c-a)) (cp (b-a) (c-a)) at hinner
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, cp_inner] at hinner
  have hz : inner ℝ (b-a) (b-a) = dist a b ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_comm a b, dist_eq_norm]
  have hy : inner ℝ (c-a) (c-a) = dist c a ^ 2 := by
    rw [real_inner_self_eq_norm_sq, dist_eq_norm]
  have hbc : inner ℝ (b-a) (c-a) =
      (dist c a ^ 2 + dist a b ^ 2 - dist b c ^ 2) / 2 := by
    rw [chord_sq c a hc ha, chord_sq a b ha hb, chord_sq b c hb hc]
    simp only [inner_sub_left, inner_sub_right]
    rw [unit_inner a ha, real_inner_comm a b, real_inner_comm a c]
    ring
  rw [hz, hy, real_inner_comm (b-a) (c-a), hbc] at hinner
  linear_combination 4 * hinner

private lemma measure_sizes_scalar (x y z d n : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hd : 0 < d) (hn : 0 ≤ n) (hcs : 4 ≤ n * (4 - x ^ 2))
    (hprod : x ^ 2 * y ^ 2 * z ^ 2 = (2 * d) ^ 2 * (n - 1))
    (hq : (1 - (137168/181416)^2/2)^2 * n < 1) :
    x ≤ 14/10 ∧ 10202/10000 * x * y * z ≤ 2 * d := by
  have hnpos : 0 < n := by
    by_contra! h
    have hnzero := le_antisymm h hn
    norm_num [hnzero] at hcs
  constructor
  · have hnside : n < 100/51 := by nlinarith only [hq]
    by_contra! h
    have hxs := (sq_lt_sq₀ (by norm_num : 0 ≤ (14/10 : ℝ)) hx).2 h
    have hsub : 4 - x ^ 2 < (51/25 : ℝ) := by linarith only [hxs]
    have hm := mul_lt_mul_of_pos_left hsub hnpos
    linarith only [hm, hcs, hnside]
  · have hk : (10202/10000 : ℝ)^2 * (n - 1) ≤ 1 := by nlinarith only [hq]
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    calc
      (10202/10000 * x * y * z) ^ 2 = (10202/10000 : ℝ)^2 * (x^2 * y^2 * z^2) := by ring
      _ = (2 * d) ^ 2 * ((10202/10000 : ℝ)^2 * (n - 1)) := by rw [hprod]; ring
      _ ≤ (2 * d) ^ 2 := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (sq_nonneg (2*d))

lemma sizes (a b c N : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : 0 < det a b c) (hA : inner ℝ N a = 1) (hB : inner ℝ N b = 1)
    (hC : inner ℝ N c = 1)
    (hq : (1 - (137168/181416)^2/2)^2 * ‖N‖^2 < 1) :
    (0 < dist b c ∧ dist b c ≤ 14/10) ∧
    10202/10000 * dist b c * dist c a * dist a b ≤ root (dist b c) (dist c a) (dist a b) := by
  have hpos : 0 < dist b c := by
    apply dist_pos.mpr
    intro h
    rw [h, detBB] at hd
    exact (lt_irrefl 0) hd
  have hprod : dist b c ^ 2 * dist c a ^ 2 * dist a b ^ 2 =
      (2 * det a b c) ^ 2 * (‖N‖ ^ 2 - 1) := by
    linear_combination measure_det_chord a b c ha hb hc -
      measure_support_chord a b c N ha hb hc hA hB hC
  have hs := measure_sizes_scalar (dist b c) (dist c a) (dist a b) (det a b c) (‖N‖ ^ 2)
    dist_nonneg dist_nonneg dist_nonneg hd (sq_nonneg ‖N‖)
    (measure_cs_chord b c N hb hc hB hC) hprod hq
  rw [root_eq a b c ha hb hc hd]
  exact ⟨⟨hpos, hs.1⟩, hs.2⟩

lemma edge_bound (a b c u N : V)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hu : ‖u‖ = 1)
    (hd : 0 < det a b c) (hd' : 0 < det u c b)
    (hA : inner ℝ N a = 1) (hB : inner ℝ N b = 1) (hC : inner ℝ N c = 1)
    (hU : inner ℝ N u ≤ 1) (hside : dist b c ≤ 14/10) :
    gval u c b ≤ -gval a b c := by
  let Q : V := (1 + inner ℝ b c) • N - b - c
  have hbc : 0 ≤ 1 + inner ℝ b c := by
    have hs := (sq_le_sq₀ dist_nonneg (by norm_num : 0 ≤ (14/10 : ℝ))).2 hside
    linarith only [hs, chord_sq b c hb hc]
  have hQb : inner ℝ Q b = 0 := by
    dsimp only [Q]
    simp only [inner_sub_left, real_inner_smul_left, hB, unit_inner b hb, real_inner_comm b c]
    ring
  have hQc : inner ℝ Q c = 0 := by
    dsimp only [Q]
    simp only [inner_sub_left, real_inner_smul_left, hC, unit_inner c hc]
    ring
  have hQa : inner ℝ Q a = -(dist b c ^ 2 - dist c a ^ 2 - dist a b ^ 2) / 2 := by
    dsimp only [Q]
    simp only [inner_sub_left, real_inner_smul_left, hA, chord_sq b c hb hc,
      chord_sq c a hc ha, chord_sq a b ha hb, real_inner_comm a b]
    ring
  have hQu : inner ℝ Q u ≤ -(dist c b ^ 2 - dist b u ^ 2 - dist u c ^ 2) / 2 := by
    dsimp only [Q]
    simp only [inner_sub_left, real_inner_smul_left]
    have hm := mul_le_mul_of_nonneg_left hU hbc
    rw [chord_sq c b hc hb, chord_sq b u hb hu, chord_sq u c hu hc, real_inner_comm b c,
      real_inner_comm c u]
    linarith only [hm]
  have hcr := cramer a b c u Q
  rw [hQb, hQc, flip u b c, hQa] at hcr
  simp only [mul_zero, add_zero] at hcr
  have hscaled := mul_le_mul_of_nonneg_left hQu hd.le
  unfold gval
  rw [root_eq u c b hu hc hb hd', root_eq a b c ha hb hc hd]
  rw [← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linear_combination 4 * hscaled - 4 * hcr

end Measure

/-! ## Conversion from a cover by chord balls -/

section World

lemma unit_cover (T : Finset V)
    (hu : ∀ z ∈ T, ‖z‖ = 1)
    (hc : ∀ v : V, ‖v‖ = 1 → ∃ y ∈ T, dist v y < 137168/181416) :
    Cloud (fun i : T => (i : V)) := by
  refine ⟨fun i => hu i i.property, ?_, ?_⟩
  · intro a b hab
    have hd : 0 < dist (a : V) (b : V) :=
      dist_pos.mpr (fun he => hab (Subtype.ext he))
    have hd_sq := sq_pos_of_pos hd
    rw [chord_sq _ _ (hu a a.property) (hu b b.property)] at hd_sq
    linarith
  · intro N hN
    have hnorm : 0 < ‖N‖ := norm_pos_iff.mpr hN
    let v : V := ‖N‖⁻¹ • N
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
        inv_mul_cancel₀ hnorm.ne']
    obtain ⟨y, hy, hd⟩ := hc v hv
    have hd_sq : dist v y ^ 2 < (137168 / 181416 : ℝ) ^ 2 :=
      (sq_lt_sq₀ dist_nonneg (by norm_num)).mpr hd
    have hdot : q < inner ℝ v y := by
      rw [chord_sq v y hv (hu y hy)] at hd_sq
      unfold q
      linarith
    change q < inner ℝ (‖N‖⁻¹ • N) y at hdot
    rw [real_inner_smul_left, ← div_eq_inv_mul] at hdot
    exact ⟨⟨y, hy⟩, (lt_div_iff₀ hnorm).mp hdot⟩

lemma support_bound {I : Type} {x : I → V} (U : Cloud x) {N : V}
    (hs : Supports x (fun _ => 1) N) :
    (1 - (137168/181416)^2/2)^2 * ‖N‖ ^ 2 < 1 := by
  change q ^ 2 * ‖N‖ ^ 2 < 1
  by_cases hN : N = 0
  · simp [hN]
  · obtain ⟨i, hi⟩ := U.cov N hN
    have hbound : q * ‖N‖ < 1 := hi.trans_le (hs i)
    have hq : 0 ≤ q := by norm_num [q]
    rw [← mul_pow]
    simpa only [one_pow] using
      (sq_lt_sq₀ (mul_nonneg hq (norm_nonneg N)) zero_le_one).mpr hbound

noncomputable def ang (a b c : ℝ) :=
  Real.arccos ((b^2+c^2-a^2-b^2*c^2/2) /
    (2 * Real.sqrt (b^2 * (1-b^2/4)) * Real.sqrt (c^2 * (1-c^2/4))))

lemma arc_formula (a b c : V) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    Real.arccos (gram a b c / (Real.sqrt (gram a b b) * Real.sqrt (gram a c c))) =
    ang (dist b c) (dist c a) (dist a b) := by
  have hca : dist c a ^ 2 * (1 - dist c a ^ 2 / 4) = gram a c c := by
    rw [chord_sq c a hc ha, real_inner_comm a c, gram, real_inner_self_eq_norm_sq, hc]
    ring
  have hab : dist a b ^ 2 * (1 - dist a b ^ 2 / 4) = gram a b b := by
    rw [chord_sq a b ha hb, gram, real_inner_self_eq_norm_sq, hb]
    ring
  have hnum : dist c a ^ 2 + dist a b ^ 2 - dist b c ^ 2 -
      dist c a ^ 2 * dist a b ^ 2 / 2 = 2 * gram a b c := by
    rw [chord_sq c a hc ha, chord_sq a b ha hb, chord_sq b c hb hc,
      real_inner_comm a c, gram]
    ring
  unfold ang
  rw [hca, hab, hnum, mul_assoc (2 : ℝ),
    mul_comm (Real.sqrt (gram a c c)) (Real.sqrt (gram a b b)),
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end World

/-! ## Indexing by initial segments of the natural numbers -/

open scoped Classical

variable {I : Type} {x : I → V} {w : I → ℝ}

noncomputable def side (d : Dart x w) := dist (x (sndD d)) (x (endD d))
noncomputable def score (d : Dart x w) := gval (x (fstD d)) (x (sndD d)) (x (endD d))

lemma bounds (U : Net x w) (d : Dart x w) :
    (0 < side d ∧ side d ≤ 14/10) ∧
    10202/10000 * side d * side (rot d) * side (rot (rot d)) ≤
      root (side d) (side (rot d)) (side (rot (rot d))) := by
  obtain ⟨N,hs,ha,hb,hc⟩ := U.lift_one (corners d)
  exact sizes _ _ _ N (U.unit _) (U.unit _) (U.unit _) (corners d).1 ha hb hc
    (support_bound U.toCloud hs)

lemma opposite [Fintype I] (U : Net x w) (d : Dart x w) :
    side (swapD U d) = side d ∧ score (swapD U d) ≤ -score d := by
  obtain ⟨N,hs,ha,hb,hc⟩ := U.lift_one (corners d)
  refine ⟨dist_comm (x (endD d)) (x (sndD d)), ?_⟩
  exact edge_bound (x (fstD d)) (x (sndD d)) (x (endD d)) (x (fstD (swapD U d))) N
    (U.unit _) (U.unit _) (U.unit _) (U.unit _) (corners d).1 (corners (swapD U d)).1
    ha hb hc (hs _) (bounds U d).1.2

lemma reindex [Fintype I] (U : Net x w) (inj : Function.Injective x)
    {k : ℕ} (e : Fin k ≃ Dart x w) (a : I) :
    ∑ i ∈ univ.filter (fun i => x (fstD (e i)) = x a), alpha x w (e i) =
      2 * Real.pi := by
  refine Eq.trans ?_ (angle_sum U a)
  refine sum_bij (fun i _ => e i) ?_ (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, inj (mem_filter.mp hi).2⟩
  · intro d hd
    obtain ⟨i,rfl⟩ := e.surjective d
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,congrArg x (mem_filter.mp hd).2⟩,rfl⟩

end Sky
open Sky

theorem OMA.solution : OMA.R_oeis_a084829_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_oeis_a084829_R1_H2_R1_H2_R1.H1
  dsimp only
  intro T hu hc
  let x : T → V := fun i => i.val
  obtain ⟨w,U⟩ := build_net (x := x) (unit_cover T hu hc)
  obtain ⟨F, hF⟩ := generic_height U
  let k := Fintype.card (Dart x w)
  let e : Fin k ≃ Dart x w := (Fintype.equivFin _).symm
  let r := (e.trans rot).trans e.symm
  let s := (e.trans (swapD U)).trans e.symm
  have er (i : Fin k) : e (r i) = rot (e i) := e.apply_symm_apply _
  have es (i : Fin k) : e (s i) = swapD U (e i) := e.apply_symm_apply _
  refine ⟨k, fun i => x (fstD (e i)), r, s, fun i => side (e i), fun i => score (e i),
    fun i => alpha x w (e i), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using many_darts U F hF
  · exact fun i => (fstD (e i)).property
  · intro i
    apply e.injective
    rw [er,er,er]
    rfl
  · intro i
    dsimp only
    rw [er (r i), er i]
    rfl
  · exact fun i => (bounds U (e i)).1
  · intro i
    dsimp only
    rw [er (r i), er i]
    exact (bounds U (e i)).2
  · intro i
    dsimp only
    rw [er (r i), er i]
    rfl
  · intro i
    dsimp only
    rw [er (r i), er i]
    exact arc_formula (x (fstD (e i))) (x (sndD (e i))) (x (endD (e i)))
      (U.unit _) (U.unit _) (U.unit _)
  · intro i
    dsimp only
    rw [es]
    exact opposite U (e i)
  · intro z hz
    exact reindex U Subtype.val_injective e ⟨z,hz⟩
