import OMAReductions.R_g_dmn_metric_regularity_R1_H2_R1_H2_R2
import Mathlib
-- Credit: @SultanovIlnur
-- Generic finiteness for an arbitrary bounded chart with nonexpanding projection.
-- No measurability, closedness or definability of the relation is needed.
namespace BoundedChart
open MeasureTheory Metric Set
noncomputable section
variable {n : ℕ}

lemma separate {m : ℕ} (F : Fin m → (EuclideanSpace ℝ (Fin n))) (hinj : Function.Injective F) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i j, i ≠ j → s + s ≤ dist (F i) (F j) := by
  classical
  let S := insert (1 : ℝ) (Finset.univ.image (fun ij : Fin m × Fin m =>
      if ij.1 = ij.2 then (1 : ℝ) else dist (F ij.1) (F ij.2) / 2))
  have h : (1:ℝ) ∈ S := Finset.mem_insert_self _ _
  have hp : ∀ s ∈ S, 0 < s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · norm_num
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hs
    dsimp
    split
    · norm_num
    · exact half_pos (dist_pos.mpr (hinj.ne ‹i ≠ j›))
  have hS : S.Nonempty := ⟨1,h⟩
  refine ⟨S.min' hS,hp _ (Finset.min'_mem _ _),Finset.min'_le _ _ h,?_⟩
  intro i j ne
  have he : dist (F i) (F j) / 2 ∈ S := by
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by simp [ne]⟩
  linarith only [Finset.min'_le _ _ he]

lemma ball_scale (x : (EuclideanSpace ℝ (Fin n))) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x (4*r)) = (4:ℝ)^n * volume.real (ball (0:(EuclideanSpace ℝ (Fin n))) r) := by
  rw [measureReal_def,measureReal_def,Measure.addHaar_ball_of_pos _ _ (by positivity),
    Measure.addHaar_ball_of_pos volume (0:(EuclideanSpace ℝ (Fin n))) hr,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),
    finrank_euclideanSpace, Fintype.card_fin, mul_pow,mul_assoc]

lemma pack {ι : Type} [Fintype ι] (c : ι → (EuclideanSpace ℝ (Fin n))) (r : ι → ℝ) {m : ℕ}
    (F : ι → Fin m → (EuclideanSpace ℝ (Fin n))) (x z : (EuclideanSpace ℝ (Fin n))) (R δ : ℝ)
    (hr : ∀ i, 0 < r i)
    (hc : ball z δ ⊆ ⋃ i, ball (c i) (4*r i))
    (hd : ∀ i j, i ≠ j → r i + r j ≤ dist (c i) (c j))
    (hf : ∀ i a b, a ≠ b → r i + r i ≤ dist (F i a) (F i b))
    (hl : ∀ i j a b, dist (c i) (c j) ≤ dist (F i a) (F j b))
    (hb : ∀ i a, dist (F i a) x + r i ≤ R) :
    (m:ℝ) * volume.real (ball z δ) ≤ (4:ℝ)^n * volume.real (ball x R) := by
  classical
  let A : ι × Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun ia => ball (F ia.1 ia.2) (r ia.1)
  have dis : Pairwise (Function.onFun Disjoint A) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne
    apply ball_disjoint_ball
    by_cases hij : i = j
    · subst j
      exact hf i a b (fun e => ne (by rw [e]))
    · exact (hd i j hij).trans (hl i j a b)
  have sub : (⋃ ia, A ia) ⊆ ball x R := by
    intro y hy
    obtain ⟨⟨i,a⟩,hi⟩ := mem_iUnion.mp hy
    change dist y (F i a) < r i at hi
    exact mem_ball.mpr (by linarith only [hi,dist_triangle y (F i a) x,hb i a])
  have q := measureReal_mono (μ := volume) sub
  rw [measureReal_iUnion_fintype dis (fun _ => measurableSet_ball)
    (fun _ => measure_ball_lt_top.ne),Fintype.sum_prod_type] at q
  have bnd : (m : ℝ) * (∑ i, volume.real (ball (0:(EuclideanSpace ℝ (Fin n))) (r i))) ≤ volume.real (ball x R) := by
    rw [Finset.mul_sum]
    convert q using 1
    apply Finset.sum_congr rfl
    intro i _
    simp [A, Measure.addHaar_real_ball_center volume (F i _)]
  have fin : volume (⋃ i, ball (c i) (4*r i)) < ⊤ := by
    simpa using (measure_biUnion_lt_top (μ := volume)
      (f := fun i => ball (c i) (4*r i)) (Set.finite_univ : (Set.univ : Set ι).Finite)
      (fun _ _ => measure_ball_lt_top))
  have p := (measureReal_mono (μ := volume) hc fin.ne).trans
    (measureReal_iUnion_fintype_le (μ := volume) _)
  have p' : volume.real (ball z δ) ≤ (4:ℝ)^n * ∑ i, volume.real (ball (0:(EuclideanSpace ℝ (Fin n))) (r i)) := by
    rw [Finset.mul_sum]
    exact p.trans_eq (Finset.sum_congr rfl (fun i _ => ball_scale (c i) (hr i)))
  calc
    _ ≤ (m:ℝ) * ((4:ℝ)^n * ∑ i, volume.real (ball (0:(EuclideanSpace ℝ (Fin n))) (r i))) := by gcongr
    _ = (4:ℝ)^n * ((m:ℝ) * ∑ i, volume.real (ball (0:(EuclideanSpace ℝ (Fin n))) (r i))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bnd (by positivity)

/-- No ball can have infinite multiplicity everywhere for the projection
of a bounded set of chart points by a nonexpanding map. -/
lemma projection (B : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n)) → Prop) (x : (EuclideanSpace ℝ (Fin n))) (L : ℝ)
    (bound : ∀ p w, B p w → dist p x ≤ L)
    (lip : ∀ p q v w, B p v → B q w → dist v w ≤ dist p q)
    (z : (EuclideanSpace ℝ (Fin n))) (ε : ℝ) (he : 0 < ε) :
    ∃ w, dist w z < ε ∧ {p | B p w}.Finite := by
  classical
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  have hv : 0 < volume.real (ball z δ) :=
    ENNReal.toReal_pos (measure_ball_pos volume z hd).ne' measure_ball_lt_top.ne
  obtain ⟨m,hm⟩ := exists_nat_gt ((4:ℝ)^n * volume.real (ball x (L+1)) / volume.real (ball z δ))
  rw [div_lt_iff₀ hv] at hm
  by_contra! h
  let W := ↥(closedBall z δ)
  have inf : ∀ w : W, {p | B p w}.Infinite := by
    intro w
    exact h w ((mem_closedBall.mp w.2).trans_lt (half_lt_self he))
  let emb (w : W) := Set.Infinite.natEmbedding _ (inf w)
  let F (w : W) (i : Fin m) : (EuclideanSpace ℝ (Fin n)) := (emb w i).val
  have FB (w : W) (i : Fin m) : B (F w i) w := (emb w i).property
  have inj (w : W) : Function.Injective (F w) := by
    intro i j eq
    exact Fin.ext ((emb w).injective (Subtype.ext eq))
  choose r hr hs sep using fun w : W => separate (F w) (inj w)
  obtain ⟨U,_,du,cu⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    Set.univ (fun w : W => (w:(EuclideanSpace ℝ (Fin n)))) r 1 (fun w _ => hs w) 4 (by norm_num)
  let D (i : U) := ball (i.val.val : (EuclideanSpace ℝ (Fin n))) (4*r i.val)
  have cover : closedBall z δ ⊆ ⋃ i, D i := by
    intro w hw
    let a : W := ⟨w,hw⟩
    obtain ⟨b,hb,hsub⟩ := cu a (mem_univ _)
    exact mem_iUnion.mpr ⟨⟨b,hb⟩,hsub (mem_ball_self (hr a))⟩
  obtain ⟨T,hT⟩ := (isCompact_closedBall z δ).elim_finite_subcover D
    (fun _ => isOpen_ball) cover
  let j (i : ↥T) : W := i.val.val
  have cov : ball z δ ⊆ ⋃ i : ↥T, ball (j i).val (4 * r (j i)) := by
    intro w hw
    obtain ⟨a,ha,hwa⟩ := mem_iUnion₂.mp (hT (ball_subset_closedBall hw))
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hwa⟩
  refine hm.not_ge (pack (fun i : ↥T => (j i).val) (fun i => r (j i))
    (fun i => F (j i)) x z (L+1) δ (fun i => hr (j i)) cov ?_
    (fun i => sep (j i)) ?_ ?_)
  · intro a b ne
    apply (disjoint_ball_ball_iff (hr (j a)) (hr (j b))).mp
    exact du a.val.property b.val.property (fun e => ne (Subtype.ext (Subtype.ext e)))
  · exact fun a b i k => lip _ _ _ _ (FB (j a) i) (FB (j b) k)
  · exact fun a i => add_le_add (bound _ _ (FB (j a) i)) (hs (j a))

end
end BoundedChart
open OMA.S_g_dmn_metric_regularity

theorem OMA.solution : OMA.R_g_dmn_metric_regularity_R1_H2_R1_H2_R2.H1 := by
  intro n A x d r hd hr hb hypo z ε he
  let g (p v : Space n) := v + (2*r) • (p - x)
  let B (y w : Space n) := ∃ p, A p w ∧ y = g p w
  have bound : ∀ y w, B y w → dist y 0 ≤ d + 2*r*d := by
    rintro _ w ⟨p,hp,rfl⟩
    obtain ⟨hpd,hw⟩ := hb p w hp
    rw [dist_eq_norm] at hpd
    rw [dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*r)]
    exact add_le_add hw.le (mul_le_mul_of_nonneg_left hpd.le (by positivity))
  have lip : ∀ y Y v w, B y v → B Y w → dist v w ≤ dist y Y := by
    rintro _ _ v w ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    rw [dist_eq_norm, dist_eq_norm]
    have heq : g p v - g q w = (v-w) + (2*r) • (p-q) := by
      unfold g
      simp only [smul_sub]
      abel
    rw [heq]
    have h := hypo q p w v hq hp
    rw [dist_eq_norm] at h
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*r)]
    linarith only [mul_le_mul_of_nonneg_left h hr.le]
  obtain ⟨w,hw,fin⟩ := BoundedChart.projection B 0 _ bound lip z ε he
  refine ⟨w,hw,?_⟩
  have inj : Function.Injective (fun p => g p w) := by
    intro p q eq
    have sm : (2*r) • (p-x) = (2*r) • (q-x) := add_left_cancel eq
    have h : p - x = q - x := smul_right_injective (Space n) (by positivity : 2*r ≠ 0) sm
    exact sub_left_inj.mp h
  exact (fin.preimage inj.injOn).subset (fun p hp => ⟨p,hp,rfl⟩)
