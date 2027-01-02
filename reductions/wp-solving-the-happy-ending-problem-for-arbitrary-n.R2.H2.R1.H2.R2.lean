import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1

-- Reduction wp-solving-the-happy-ending-problem-for-arbitrary-n.R2.H2.R1.H2.R2
-- Credit: @kumagi

namespace OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1_H2_R2

open OMA.S_wp_solving_the_happy_ending_problem_for_arbitrary_n Filter Topology Finset
open scoped Classical

/-- The classical lower-bound construction of Erdős and Szekeres. -/
def H1 : Prop :=
  ∀ N : ℕ, 305 < N → ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = 2^(N-2) ∧ GeneralPosition S ∧
    ∀ T ⊆ S, T.card = N → ¬ ConvexPosition T

/-- Integer tests on lifts of one modular parabola per size. Each selected
index must attain the maximum of a nonzero integer score, ties allowed. -/
def H2 : Prop :=
  ∀ N : ℕ, 305 < N →
    let m := 1 + 2^(N-2)
    ∃ q : ℕ, q.Prime ∧ m ≤ q ∧
      ∀ U V : Fin m → ℤ,
        let X := fun i : Fin m => (i.val : ℤ) + q * U i
        let Y := fun i : Fin m => (i.val : ℤ)^2 + q * V i
        ∃ I : Finset (Fin m), I.card = N ∧
          ∀ i ∈ I, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
            ∀ j ∈ I, a * X j + b * Y j ≤ a * X i + b * Y i

/-- The arithmetic test already enforces nondegeneracy. Its oriented areas
reduce to Vandermonde products for every choice of the integer lifts. -/
theorem lifts_det {m q : ℕ} (hq : q.Prime) (hm : m ≤ q)
    (U V : Fin m → ℤ) (i j k : Fin m) (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j) :
    let X := fun l : Fin m => (l.val : ℤ) + q * U l
    let Y := fun l : Fin m => (l.val : ℤ)^2 + q * V l
    (X j - X i) * (Y k - Y i) - (X k - X i) * (Y j - Y i) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have sep : ∀ a b : Fin m, a ≠ b → (a.val : ZMod q) - b.val ≠ 0 := by
    intro a b hab
    apply sub_ne_zero.mpr
    intro he
    exact hab (Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      (a.isLt.trans_le hm) (b.isLt.trans_le hm)))
  intro X Y he
  have hz := congrArg (fun t : ℤ => (t : ZMod q)) he
  simp only [X,Y, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero, Int.cast_zero] at hz
  apply (mul_ne_zero (mul_ne_zero (sep j i hji) (sep k i hki)) (sep k j hkj))
  linear_combination hz

/-- Nonzero scores can tie at most twice in general position. -/
lemma no_three {S : Finset (EuclideanSpace ℝ (Fin 2))} (hg : GeneralPosition S)
    {x y z : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hyx : y ≠ x) (hzx : z ≠ x) (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hf : f ≠ 0) (hy' : f y = f x) (hz' : f z = f x) : y = z := by
  by_contra hne
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := {x,y,z}
  have hT : ∀ w ∈ T, f w = f x := by
    simp [T, hy', hz']
  apply hg T (by intro w hw; simp [T] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
    (by simp [T, hyx.symm, hzx.symm, hne])
  apply collinear_iff_finrank_le_one.mpr
  have hle : vectorSpan ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ≤ f.toLinearMap.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change f (a - b) = 0
    rw [map_sub, hT a ha, hT b hb, sub_self]
  have hk : f.toLinearMap.ker < ⊤ := lt_top_iff_ne_top.mpr (fun h =>
    hf (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp h)))
  have ht := (Submodule.finrank_mono hle).trans_lt (Submodule.finrank_lt_finrank_of_lt hk)
  rw [finrank_top, finrank_euclideanSpace_fin] at ht
  exact Nat.le_of_lt_succ ht

/-- A unique possible tie lets us remove the maximizer from its
closed supporting half-plane while keeping a convex set containing the rest. -/
lemma extreme {S T : Finset (EuclideanSpace ℝ (Fin 2))} (hg : GeneralPosition S) (ht : T ⊆ S)
    (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ T) (f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
    (hf : f ≠ 0) (hm : ∀ y ∈ T, f y ≤ f x) :
    x ∉ convexHull ℝ (↑(T.erase x) : Set (EuclideanSpace ℝ (Fin 2))) := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {y | f y < f x ∨ (y ∈ T ∧ y ≠ x ∧ f y = f x)}
  have hc : Convex ℝ C := by
    apply convex_iff_forall_pos.mpr
    intro y hy z hz a b ha hb hab
    have hh : a * f x + b * f x = f x := by rw [← add_mul, hab, one_mul]
    change _ ∨ _
    rcases hy with hy | ⟨hy,hyx,hy'⟩ <;> rcases hz with hz | ⟨hz,hzx,hz'⟩
    · left
      simp only [map_add, map_smul, smul_eq_mul]
      exact (add_lt_add (mul_lt_mul_of_pos_left hy ha) (mul_lt_mul_of_pos_left hz hb)).trans_eq hh
    · left
      simp only [map_add, map_smul, smul_eq_mul, hz']
      linarith [mul_lt_mul_of_pos_left hy ha]
    · left
      simp only [map_add, map_smul, smul_eq_mul, hy']
      linarith [mul_lt_mul_of_pos_left hz hb]
    · have he := no_three hg (ht hx) (ht hy) (ht hz) hyx hzx f hf hy' hz'
      rw [← he, ← add_smul, hab, one_smul]
      exact Or.inr ⟨hy,hyx,hy'⟩
  have hsub : (↑(T.erase x) : Set (EuclideanSpace ℝ (Fin 2))) ⊆ C := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    exact (hm y hy).lt_or_eq.imp_right (fun h => ⟨hy,hne,h⟩)
  intro he
  have bad : x ∈ C := convexHull_min hsub hc he
  simp [C] at bad

/-- Even when ties develop, normalized supporting scores cannot disappear. -/
lemma closed_max {m : ℕ} (I : Finset (Fin m)) (i : Fin m) :
    IsClosed {F : Fin m → EuclideanSpace ℝ (Fin 2) |
      ∃ f : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 1), ∀ j ∈ I, f.val (F j) ≤ f.val (F i)} := by
  let A := {z : (Fin m → EuclideanSpace ℝ (Fin 2)) × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 1) | ∀ j ∈ I, z.2.val (z.1 j) ≤ z.2.val (z.1 i)}
  have ha : IsClosed A := by
    unfold A
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  have h := isClosedMap_fst_of_compactSpace A ha
  convert h using 1
  ext F
  exact ⟨fun ⟨f,hf⟩ => ⟨(F,f),hf,rfl⟩, fun ⟨⟨_,f⟩,hf,rfl⟩ => ⟨f,hf⟩⟩

lemma closed_choice (m N : ℕ) :
    IsClosed {F : Fin m → EuclideanSpace ℝ (Fin 2) |
      ∃ I : Finset (Fin m), I.card = N ∧
        ∀ i ∈ I, ∃ f : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 1), ∀ j ∈ I, f.val (F j) ≤ f.val (F i)} := by
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro I
  rw [Set.ofPred_and]
  refine IsClosed.inter (isClosed_const) ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => closed_max I i

/-- Rounding in a fixed residue class, divided by a growing common scale. -/
lemma grid_limit (x : ℝ) (b : ℤ) (q : ℕ) (hq : 0 < q) :
    Tendsto (fun n : ℕ => ((b : ℝ) + q * (⌊x * n / q⌋ : ℝ)) / n) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := (b : ℝ) - q)).div_atTop h
  have hu := (tendsto_const_nhds (x := (b : ℝ))).div_atTop h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => x + ((b:ℝ)-q) / n) atTop (𝓝 x) by simpa using hl.const_add x)
    (show Tendsto (fun n : ℕ => x + (b:ℝ) / n) atTop (𝓝 x) by simpa using hu.const_add x) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < q)).mp (Int.lt_floor_add_one (x * n / q))
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ht := (le_div_iff₀ (by positivity : (0:ℝ) < q)).mp (Int.floor_le (x * n / q))
    field_simp
    linarith

lemma score {m : ℕ} {F : Fin m → EuclideanSpace ℝ (Fin 2)} (I : Finset (Fin m)) (i : Fin m)
    (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ j ∈ I, (a:ℝ) * F j 0 + b * F j 1 ≤ (a:ℝ) * F i 0 + b * F i 1) :
    ∃ f : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 1), ∀ j ∈ I, f.val (F j) ≤ f.val (F i) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (a:ℝ) • EuclideanSpace.proj 0 + (b:ℝ) • EuclideanSpace.proj 1
  have hL : L ≠ 0 := by
    intro he
    have hx := DFunLike.congr_fun he (EuclideanSpace.single 0 1)
    have hy := DFunLike.congr_fun he (EuclideanSpace.single 1 1)
    norm_num [L, EuclideanSpace.proj, EuclideanSpace.single, PiLp.single_apply] at hx hy
    exact hn.elim (fun h => h hx) (fun h => h hy)
  refine ⟨⟨‖L‖⁻¹ • L, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hL)]
  · intro j hj
    exact mul_le_mul_of_nonneg_left (h j hj) (inv_nonneg.mpr (norm_nonneg L))

/-- Interpolate any labelled real configuration by scaled lifts of the
prescribed parabola. No general position is needed in this compactness step. -/
theorem lift_scores (H : H2) (N : ℕ) (hN : 305 < N)
    (F : Fin (1 + 2^(N-2)) → EuclideanSpace ℝ (Fin 2)) :
    ∃ I : Finset (Fin (1 + 2^(N-2))), I.card = N ∧
      ∀ i ∈ I, ∃ f : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 1), ∀ j ∈ I, f.val (F j) ≤ f.val (F i) := by
  obtain ⟨q, hq, _, htest⟩ := H N hN
  let m := 1 + 2^(N-2)
  let U := fun (n : ℕ) (i : Fin m) => ⌊F i 0 * n / q⌋
  let V := fun (n : ℕ) (i : Fin m) => ⌊F i 1 * n / q⌋
  let X := fun (n : ℕ) (i : Fin m) => (i.val : ℤ) + q * U n i
  let Y := fun (n : ℕ) (i : Fin m) => (i.val : ℤ)^2 + q * V n i
  let G := fun (n : ℕ) (i : Fin m) =>
    (WithLp.toLp 2 ![(X n i : ℝ) / n, (Y n i : ℝ) / n] : EuclideanSpace ℝ (Fin 2))
  have ht : Tendsto G atTop (𝓝 F) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h : Tendsto (fun n : ℕ => ![(X n i : ℝ) / n, (Y n i : ℝ) / n])
        atTop (𝓝 (F i).ofLp) := by
      apply tendsto_pi_nhds.mpr
      intro j
      fin_cases j
      · simpa [X, U] using grid_limit (F i 0) (i.val : ℤ) q hq.pos
      · have hh := grid_limit (F i 1) ((i.val : ℤ)^2) q hq.pos
        push_cast at hh
        simpa [Y, V] using hh
    exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).tendsto _).comp h
  apply (closed_choice m N).mem_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨I,hI,hw⟩ := htest (U n) (V n)
  refine ⟨I,hI,fun i hi => ?_⟩
  obtain ⟨a,b,hab,hh⟩ := hw i hi
  apply score I i a b hab
  intro j hj
  have hg : a * X n j + b * Y n j ≤ a * X n i + b * Y n i := hh j hj
  change (a:ℝ) * ((X n j : ℝ) / n) + b * ((Y n j : ℝ) / n) ≤
    (a:ℝ) * ((X n i : ℝ) / n) + b * ((Y n i : ℝ) / n)
  simp only [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hg) (by positivity)

theorem upper (H : H2) (N : ℕ) (hN : 305 < N)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hs : S.card = 1 + 2^(N-2))
    (hg : GeneralPosition S) : ∃ T ⊆ S, T.card = N ∧ ConvexPosition T := by
  let e := (S.equivFinOfCardEq hs).symm
  let F := fun i => (e i).val
  have hin : Function.Injective F := Subtype.val_injective.comp e.injective
  obtain ⟨I,hI,hf⟩ := lift_scores H N hN F
  have hsub : I.image F ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  refine ⟨I.image F, hsub, (card_image_of_injective I hin).trans hI, ?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨f,hmax⟩ := hf i hi
  have hn : f.val ≠ 0 := by
    have h := Metric.mem_sphere.mp f.property
    intro hz
    simp [hz] at h
  apply extreme hg hsub (F i) (mem_image_of_mem F hi) f.val hn
  intro y hy
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact hmax j hj

theorem main : H1 → H2 → OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1.H2 := by
  intro h1 h2 N hN
  let A := {m : ℕ | ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = m → GeneralPosition S →
    ∃ T ⊆ S, T.card = N ∧ ConvexPosition T}
  have h : 1 + 2^(N-2) ∈ A := upper h2 N hN
  change sInf A = 1 + 2^(N-2)
  apply le_antisymm (Nat.sInf_le h)
  by_contra! hlt
  obtain ⟨S,hS,hg,hn⟩ := h1 N hN
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq (show sInf A ≤ S.card by omega)
  have hgp : GeneralPosition U := fun T ht => hg T (ht.trans hu)
  have hmin : sInf A ∈ A := Nat.sInf_mem ⟨_,h⟩
  obtain ⟨T,ht,htn,hc⟩ := hmin U he hgp
  exact hn T (ht.trans hu) htn hc

end OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R2_H2_R1_H2_R2
