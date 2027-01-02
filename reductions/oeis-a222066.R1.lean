import OMAStatements.S_oeis_a222066

-- Reduction oeis-a222066.R1 of A222066, the centre density of unit balls in dimension five.
-- Credit: @flash631
-- Source: https://oeis.org/A222066
-- The finite truncation and averaging arguments adapt work by @nixhound.
-- Credit: @nixhound
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3395bceb362acf735609aefd13fd4ceb57b806d/reductions/oeis-a222069.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3395bceb362acf735609aefd13fd4ceb57b806d/proofs/oeis-a222069.R1.H2.lean (via LTS Wiki)
-- See also the integer grid formulation of the general packing problem.
-- Credit: @MatthewTomas
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3395bceb362acf735609aefd13fd4ceb57b806d/reductions/wp-sphere-packing.R1.H2.R1.lean (via LTS Wiki)

-- For a largest admissible set of M grid points and q at least 4,
-- gridUpper gives a bound of M / (2√2(q-3))^5 for all packings.
-- Using H1, gridLower gives a packing of density M / (2√2 q)^5.
-- The ratio tends to one. The even-sum set has exactly 16 q^5 points.
-- The converse and detect lemmas show why a single bad grid suffices
-- to refute the bound and why an improvement forces all fine grids to fail.

namespace OMA.R_oeis_a222066_R1

open Finset OMA.S_oeis_a222066 MeasureTheory Filter
open scoped ENNReal Topology

/-- The centre density of a repeating pattern of separated balls.
The nonzero translates of a point are tested as well. -/
def H1 : Prop :=
  ∀ (a : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 5))), 0 < a →
    (∀ x ∈ S, ∀ y ∈ S, ∀ k : Fin 5 → ℤ, x ≠ y ∨ k ≠ 0 →
      4 ≤ ∑ i, (x i - y i + a * (k i : ℝ))^2) →
    let C : Set (EuclideanSpace ℝ (Fin 5)) :=
      {z | ∃ x ∈ S, ∃ k : Fin 5 → ℤ, ∀ i, z i = x i + a * (k i : ℝ)}
    centerDensity C = (S.card : ℝ) / a^5

/-- A finite test at each dyadic scale. Use squared distances on the
periodic grid. Keep only patterns where removing at most two points
cannot gain one point or lower the second moment at equal size. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
  let q : ℕ := 2^n
  let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
  let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
  let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
  let cost (x : Fin 5 → ℤ) := ∑ i, (x i)^2
  ∀ S ∈ B.powerset, P S →
    (∀ D ∈ S.powerset, D.card ≤ 2 → ∀ T ∈ B.powerset, T.card ≤ D.card + 1 →
      Disjoint (S \ D) T → P ((S \ D) ∪ T) →
      T.card < D.card ∨ (T.card = D.card ∧ ∑ x ∈ D, cost x ≤ ∑ x ∈ T, cost x)) →
    S.card ≤ 16*q^5

/-- Among the largest patterns, pick one with minimum total cost.
It admits no improving exchange, even without a bound on the exchange size. -/
lemma exchanges {α : Type} [DecidableEq α] (B F : Finset α) (cost : α → ℤ)
    (P : Finset α → Prop) (sub : F ⊆ B) (h : P F) :
    ∃ S ∈ B.powerset, P S ∧ F.card ≤ S.card ∧
    ∀ D ∈ S.powerset, ∀ T ∈ B.powerset, Disjoint (S \ D) T → P ((S \ D) ∪ T) →
      T.card < D.card ∨ (T.card = D.card ∧ ∑ x ∈ D, cost x ≤ ∑ x ∈ T, cost x) := by
  classical
  let A := B.powerset.filter P
  have hf : F ∈ A := mem_filter.mpr ⟨mem_powerset.mpr sub,h⟩
  obtain ⟨M,hm,top⟩ := A.exists_max_image card ⟨F,hf⟩
  let L := A.filter fun x => x.card = M.card
  obtain ⟨S,hs,low⟩ := L.exists_min_image (fun x => ∑ i ∈ x, cost i)
    ⟨M,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hsA,eq⟩ := mem_filter.mp hs
  obtain ⟨hsB,hps⟩ := mem_filter.mp hsA
  refine ⟨S,hsB,hps,(top F hf).trans_eq eq.symm,?_⟩
  intro D hd T ht hdj valid
  have hD := mem_powerset.mp hd
  have hu : (S \ D) ∪ T ∈ A := mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (sdiff_subset.trans (mem_powerset.mp hsB)) (mem_powerset.mp ht)),valid⟩
  have full := top _ hu
  have ck := card_union_of_disjoint hdj
  have cm := card_sdiff_add_card_eq_card hD
  by_cases heq : T.card < D.card
  · exact Or.inl heq
  refine Or.inr ⟨by omega,?_⟩
  have best := low _ (mem_filter.mpr ⟨hu,by omega⟩)
  rw [sum_union hdj] at best
  linarith only [best,sum_sdiff hD (f := cost)]

/-- Squared separation survives rounding at scale (q+2)/√2.
Bound the loss one coordinate at a time by completing a square. -/
lemma round (q : ℕ) (hq : 0 < q)
    (x y a : EuclideanSpace ℝ (Fin 5)) (hd : 2 ≤ dist x y) :
    let r := ((q:ℝ)+2)*Real.sqrt 2/2
    2*(q:ℤ)^2 ≤ ∑ i, (⌊r*(x i-a i)⌋ - ⌊r*(y i-a i)⌋)^2 := by
  intro r
  let v (i : Fin 5) : ℝ := (⌊r*(x i-a i)⌋ : ℝ) - (⌊r*(y i-a i)⌋ : ℝ)
  have h : 0 < (q:ℝ) := by exact_mod_cast hq
  have step (i : Fin 5) :
      2*(q:ℝ)*(r*(x i-y i))^2 ≤ ((q:ℝ)+2)*(2*(v i)^2+q) := by
    let e := r*(x i-y i)-v i
    have small : e^2 ≤ 1 := by
      have b : |e| ≤ 1 := by
        dsimp [e,v]
        apply abs_le.mpr
        constructor <;> linarith only [Int.floor_le (r*(x i-a i)), Int.floor_le (r*(y i-a i)),
          Int.lt_floor_add_one (r*(x i-a i)), Int.lt_floor_add_one (r*(y i-a i))]
      simpa using pow_le_pow_left₀ (abs_nonneg e) b 2
    have w := mul_le_mul_of_nonneg_left small (show (0:ℝ) ≤ q*((q:ℝ)+2) by positivity)
    have eq : r*(x i-y i) = v i + e := by dsimp [e]; ring
    rw [eq]
    linarith only [w,sq_nonneg (2*v i-(q:ℝ)*e)]
  have all := sum_le_sum (s := univ) (fun i _ => step i)
  have dd : ∑ i, (x i - y i)^2 = dist x y ^2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, sq_abs]
  simp only [mul_pow, ← mul_sum, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, dd] at all
  have rr : r^2 = ((q:ℝ)+2)^2/2 := by
    dsimp [r]
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
    ring
  rw [rr] at all
  have ds : (4:ℝ) ≤ dist x y ^2 := by nlinarith
  have g := mul_le_mul_of_nonneg_left ds (show (0:ℝ) ≤ 2*q*(((q:ℝ)+2)^2/2) by positivity)
  have res : 2*(q:ℝ)^2 ≤ ∑ i, (v i)^2 := by
    apply le_of_mul_le_mul_left (a := (q:ℝ)+2) _ (by positivity)
    linarith only [all,g,h,sq_nonneg (q:ℝ)]
  dsimp [v] at res
  exact_mod_cast res

/-- A single coordinate certifies separation across a padded box. -/
lemma far {x y k : Fin 5 → ℤ} {q : ℕ} (j : Fin 5)
    (hj : 2*(q:ℤ) ≤ |x j-y j+2*(q:ℤ)^2*k j|) :
    2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2 := by
  have b := pow_le_pow_left₀ (by positivity) hj 2
  rw [sq_abs] at b
  have c : 2*(q:ℤ)^2 ≤ (x j-y j+2*(q:ℤ)^2*k j)^2 := by nlinarith
  exact c.trans (single_le_sum (f := fun i => (x i-y i+2*(q:ℤ)^2*k i)^2)
    (fun i _ => sq_nonneg _) (mem_univ j))

lemma padded {x y k : Fin 5 → ℤ} {q : ℕ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 2*(q:ℤ)^2-2*q)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 2*(q:ℤ)^2-2*q)
    (hk : k ≠ 0) : 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  apply far j
  rcases le_or_gt (k j) 0 with neg | pos
  · apply le_trans _ (neg_le_abs _)
    linarith only [(hx j).2,(hy j).1,mul_le_mul_of_nonneg_left
      (show k j ≤ -1 by omega) (sq_nonneg (q:ℤ))]
  · apply le_trans _ (le_abs_self _)
    linarith only [(hx j).1,(hy j).2,mul_le_mul_of_nonneg_left
      (show 1 ≤ k j by omega) (sq_nonneg (q:ℤ))]

lemma finite_truncation (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking C) (r : ℝ) :
    (C ∩ Metric.closedBall 0 r).Finite := by
  have ht : TotallyBounded (C ∩ Metric.closedBall 0 r) :=
    (isCompact_closedBall (0 : (EuclideanSpace ℝ (Fin 5))) r).totallyBounded.subset Set.inter_subset_right
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded ht 1 one_pos
  apply htf.subset
  intro x hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, dist x y < 1 := by simpa using hcov hx
  by_contra h
  have hne : x ≠ y := fun e => h (e ▸ hy)
  linarith [hC x hx.1 y (hts hy).1 hne]

lemma finite_window (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking C) (r : ℝ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 5)), (↑F : Set _) ⊆ C ∧ (↑F : Set _) ⊆ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 5))) (r+1) ∧
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 r)).toReal ≤
        (F.card : ℝ) * (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 5))) 1)).toReal := by
  classical
  let h := finite_truncation C hC (r+1)
  let F := h.toFinset
  have hF : (F : Set _) = C ∩ Metric.closedBall 0 (r+1) := h.coe_toFinset
  refine ⟨F, hF ▸ Set.inter_subset_left, hF ▸ Set.inter_subset_right, ?_⟩
  have hs : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball 0 r) ⊆ ⋃ x ∈ F, Metric.ball x 1 := by
    rintro y ⟨hy, hyr⟩
    simp only [Set.mem_iUnion, exists_prop] at hy ⊢
    obtain ⟨x,hx,hyx⟩ := hy
    refine ⟨x, ?_, hyx⟩
    change x ∈ (F : Set _)
    rw [hF]
    refine ⟨hx, ?_⟩
    have := dist_triangle_left x 0 y
    rw [Metric.mem_ball] at hyr hyx
    rw [Metric.mem_closedBall]
    linarith
  have hdis : (F : Set (EuclideanSpace ℝ (Fin 5))).PairwiseDisjoint (fun x : (EuclideanSpace ℝ (Fin 5)) => Metric.ball x (1:ℝ)) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    simpa only [one_add_one_eq_two] using hC x (hF ▸ hx).1 y (hF ▸ hy).1 hxy
  have hm := measure_mono (μ := volume) hs
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_ball)] at hm
  simp only [Measure.addHaar_ball_center volume, Finset.sum_const, nsmul_eq_mul] at hm
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top
    (by simp) measure_ball_lt_top.ne) hm

open Set in
/-- Integrate the cube count over translations and bound it by its maximum on an enlarged ball. -/
lemma window (L r : ℝ) (hL : 0 < L)
    (F : Finset (EuclideanSpace ℝ (Fin 5)))
    (hF : (F : Set _) ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) (r+1)) :
    ∃ G ⊆ F, ∃ a : EuclideanSpace ℝ (Fin 5),
      (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i+L)) ∧
        (F.card : ℝ) * L^5 ≤
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) (r+2+5*L))).toReal * G.card := by
  classical
  let E := EuclideanSpace ℝ (Fin 5)
  let Q (x : E) : Set E := WithLp.ofLp ⁻¹' Set.Icc (fun i => x i-L) (fun i => x i)
  have qm (x : E) : MeasurableSet (Q x) :=
    (PiLp.volume_preserving_ofLp (Fin 5)).measurable measurableSet_Icc
  have qvol (x : E) : volume (Q x) = (ENNReal.ofReal L)^5 := by
    dsimp only [Q]
    rw [(PiLp.volume_preserving_ofLp (Fin 5)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi]
    simp
  have memQ (x a : E) : a ∈ Q x ↔ ∀ i, x i ∈ Icc (a i) (a i + L) := by
    change ((∀ i, x i-L ≤ a i) ∧ (∀ i, a i ≤ x i)) ↔ _
    constructor
    · rintro ⟨hl,hu⟩ i
      exact ⟨hu i, by linarith [hl i]⟩
    · intro h
      exact ⟨fun i => by linarith [(h i).2], fun i => (h i).1⟩
  let choices := F.powerset.filter (fun G => ∃ a : E, ∀ x ∈ G, a ∈ Q x)
  have ne : choices.Nonempty := ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
    0, by simp⟩⟩
  obtain ⟨G,hG,hmax⟩ := choices.exists_max_image Finset.card ne
  obtain ⟨hGF,a,ha⟩ := Finset.mem_filter.mp hG
  refine ⟨G,Finset.mem_powerset.mp hGF,a,fun x hx => (memQ x a).mp (ha x hx),?_⟩
  let W := Metric.ball (0 : E) (r+2+5*L)
  have sub (x : E) (hx : x ∈ F) : Q x ⊆ W := by
    intro t ht
    have hc := (memQ x t).mp ht
    have distle : ‖t-x‖ ≤ 5*L := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc (∑ i, ‖(t-x).ofLp i‖ ^ 2) ≤ ∑ _i : Fin 5, L^2 := by
             apply Finset.sum_le_sum
             intro i _
             change |t i-x i|^2 ≤ L^2
             exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
               ⟨by linarith [(hc i).2], by linarith [(hc i).1]⟩) 2
           _ ≤ _ := by simp; nlinarith [sq_nonneg L]
    have hn := Metric.mem_closedBall.mp (hF hx)
    rw [dist_zero_right] at hn
    change dist t 0 < _
    rw [dist_zero_right]
    have htriangle : ‖t‖ ≤ ‖t-x‖+‖x‖ := by simpa using norm_add_le (t-x) x
    linarith
  let f (x : E) := (Q x).indicator (fun _ => (1 : ENNReal))
  have point (t : E) :
      ∑ x ∈ F, f x t ≤ W.indicator (fun _ => (G.card : ENNReal)) t := by
    by_cases ht : t ∈ W
    · rw [indicator_of_mem ht]
      let T := F.filter (fun x => t ∈ Q x)
      have hT : T ∈ choices := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        t,fun x hx => (Finset.mem_filter.mp hx).2⟩
      have count : (T.card : ENNReal) = ∑ x ∈ F, f x t := by
        simp only [T, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          f, indicator_apply]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : t ∈ Q x <;> simp [hx]
      rw [← count]
      exact_mod_cast hmax T hT
    · rw [indicator_of_notMem ht]
      exact le_of_eq (Finset.sum_eq_zero (fun x hx => indicator_of_notMem (fun h => ht (sub x hx h)) _))
  have iq (x : E) : ∫⁻ t, f x t = (ENNReal.ofReal L)^5 := by
    simp [f,lintegral_indicator (qm x),qvol]
  have hi := lintegral_mono (μ := (volume : Measure E)) point
  rw [lintegral_finsetSum F (fun x _ => measurable_const.indicator (qm x)),
    lintegral_indicator measurableSet_ball] at hi
  change (∑ x ∈ F, ∫⁻ t, f x t) ≤ _ at hi
  simp only [iq,Finset.sum_const, nsmul_eq_mul,lintegral_const, Measure.restrict_apply_univ] at hi
  have bound := ENNReal.toReal_mono (by finiteness : (G.card : ENNReal)*volume W ≠ ⊤) hi
  simpa [ENNReal.toReal_ofReal hL.le, mul_comm, W] using bound

/-- A bound on one fixed cube, with its volume in the denominator,
already controls the upper density defined using balls. -/
lemma cubeBound (L D : ℝ) (hL : 0 < L)
    (count : ∀ G : Finset (EuclideanSpace ℝ (Fin 5)), IsSpherePacking (G : Set _) →
      ∀ a : EuclideanSpace ℝ (Fin 5), (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i+L)) →
      (G.card : ℝ) ≤ D * L^5)
    (C : Set (EuclideanSpace ℝ (Fin 5))) (hC : IsSpherePacking C) :
    centerDensity C ≤ D := by
  let V := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 5)) 1)).toReal
  have vp : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  unfold centerDensity
  apply (div_le_iff₀ vp).2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ht : Tendsto (fun r : ℝ => 1+(2+5*L)/r) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have limit : Tendsto (fun r : ℝ => (1+(2+5*L)/r)^5*(D*V)) atTop (𝓝 (D*V)) := by
    simpa using (ht.pow 5).mul_const (D*V)
  unfold upperDensity
  apply Filter.limsup_le_of_le
  · exact Filter.isCoboundedUnder_le_of_le _ (x := 0)
      (fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  filter_upwards [limit.eventually_lt_const (show D*V < D*V+ε by linarith),
    eventually_gt_atTop (0:ℝ)] with r lim hr
  obtain ⟨F,sub,hf,vol⟩ := finite_window C hC r
  obtain ⟨G,hg,a,box,hav⟩ := window L r hL F hf
  have sep : IsSpherePacking (G : Set _) := fun x hx y hy h =>
    hC x (sub (hg hx)) y (sub (hg hy)) h
  have card := count G sep a box
  rw [Measure.addHaar_ball_of_pos volume 0 (by positivity), finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hav
  have size : (F.card : ℝ) ≤ (r+2+5*L)^5 * V * D := by
    apply le_of_mul_le_mul_right (a := L^5) _ (by positivity)
    exact hav.trans ((mul_le_mul_of_nonneg_left card (by positivity)).trans_eq (by dsimp [V]; ring))
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  apply le_trans _ lim.le
  apply (div_le_iff₀ (mul_pos (pow_pos hr 5) vp)).2
  refine vol.trans ((mul_le_mul_of_nonneg_right size vp.le).trans_eq ?_)
  field_simp
  ring

/-- Encode a cube of side 2√2(q-3) without losing points. The gap
at the seam is at least 2q grid units in the crossing coordinate. -/
lemma discretize (q : ℕ) (hq : 4 ≤ q) :
  let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
  let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
  let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
  let L := 2*Real.sqrt 2*((q:ℝ)-3)
  ∀ G : Finset (EuclideanSpace ℝ (Fin 5)), IsSpherePacking (G : Set _) →
    ∀ a : EuclideanSpace ℝ (Fin 5), (∀ x ∈ G, ∀ i, x i ∈ Set.Icc (a i) (a i+L)) →
    ∃ F : Finset (Fin 5 → ℤ), F ⊆ B ∧ P F ∧ F.card = G.card := by
  intro B K P L G pack a box
  classical
  let r := ((q:ℝ)+2)*Real.sqrt 2/2
  let f (x : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) := ⌊r*(x i-a i)⌋
  have pq : 0 < q := by omega
  have pr : 0 < r := by dsimp [r]; positivity
  have bounds (x) (hx : x ∈ G) (i) : 0 ≤ f x i ∧ f x i ≤ 2*(q:ℤ)^2 - 2*q := by
    obtain ⟨low,hi⟩ := box x hx i
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg pr.le (sub_nonneg.mpr low))
    · unfold f
      rw [Int.floor_le_iff]
      push_cast
      have rb : r*L = 2*((q:ℝ)+2)*((q:ℝ)-3) := by
        dsimp [r,L]
        linear_combination (((q:ℝ)+2)*((q:ℝ)-3)) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      linarith only [rb,mul_le_mul_of_nonneg_left (show x i-a i ≤ L by linarith only [hi]) pr.le]
  have sep (x) (hx : x ∈ G) (y) (hy : y ∈ G) (ne : x ≠ y) :
      2*(q:ℤ)^2 ≤ ∑ i, (f x i-f y i)^2 := round q pq x y a (pack x hx y hy ne)
  refine ⟨G.image f,?_,?_,card_image_iff.mpr ?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    apply Fintype.mem_piFinset.mpr
    intro i
    rw [mem_Icc]
    obtain ⟨lo,hi⟩ := bounds x hx i
    exact ⟨lo,by omega⟩
  · intro u hu v hv ne k _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    by_cases ek : k = 0
    · subst k
      simpa using sep x hx y hy (fun e => ne (congrArg f e))
    · exact padded (bounds x hx) (bounds y hy) ek
  · intro x hx y hy eq
    by_contra ne
    have t := sep x hx y hy ne
    rw [eq] at t
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero] at t
    exact (show (0:ℤ) < 2*(q:ℤ)^2 by positivity).not_ge t

/-- At a fixed resolution, an upper bound of M grid points gives
an explicit upper bound on the centre density of every packing. -/
lemma gridUpper (q M : ℕ) (hq : 4 ≤ q) :
  let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
  let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
  let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
  (∀ F : Finset (Fin 5 → ℤ), F ⊆ B → P F → F.card ≤ M) →
  ∀ C, IsSpherePacking C →
    centerDensity C ≤ M/(2*Real.sqrt 2*((q:ℝ)-3))^5 := by
  intro B K P count C hc
  let L := 2*Real.sqrt 2*((q:ℝ)-3)
  have b : 3 < (q:ℝ) := by exact_mod_cast (show 3 < q by omega)
  have p : 0 < L := mul_pos (by positivity) (sub_pos.mpr b)
  apply cubeBound L _ p _ C hc
  intro G hG a box
  obtain ⟨F,sub,ok,size⟩ := discretize q hq G hG a box
  rw [div_mul_cancel₀ _ (pow_pos p 5).ne']
  exact_mod_cast (show G.card ≤ M from size ▸ count F sub ok)

lemma coeff : (2*Real.sqrt 2)^5 = 16*Real.sqrt 128 := by
  rw [show (128:ℝ) = 64*2 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 64)]
  rw [show (64:ℝ) = 8^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 8)]
  linear_combination 32 * Real.sqrt 2 * (Real.sqrt 2 ^ 2 + 2) *
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- The 3^5 nearest translates suffice, including at the seam. -/
lemma allShifts (q : ℕ) (hq : 0 < q) :
  let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
  let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
  let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
  ∀ F : Finset (Fin 5 → ℤ), F ⊆ B → P F →
  ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 5 → ℤ, x ≠ y ∨ k ≠ 0 →
    2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2 := by
  intro B K P F sub hp x hx y hy k ne
  have hq' : 2*(q:ℤ) ≤ 2*(q:ℤ)^2 := by
    have t : 1 ≤ (q:ℤ) := by omega
    nlinarith
  by_cases eq : x = y
  · subst y
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (ne.resolve_left (not_not.mpr rfl))
    change k j ≠ 0 at hj
    apply far j
    rw [sub_self,zero_add,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*(q:ℤ)^2)]
    have pos : 0 < |k j| := abs_pos.mpr hj
    exact hq'.trans (le_mul_of_one_le_right (by positivity) (by omega))
  by_cases h : k ∈ K
  · exact hp x hx y hy eq k h
  dsimp [K] at h
  simp only [Fintype.mem_piFinset,mem_Icc] at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  have xj := mem_Icc.mp (Fintype.mem_piFinset.mp (sub hx) j)
  have yj := mem_Icc.mp (Fintype.mem_piFinset.mp (sub hy) j)
  apply far j
  by_cases hj' : k j < -1
  · apply le_trans _ (neg_le_abs _)
    linarith only [hq',xj.2,yj.1,mul_le_mul_of_nonneg_left
      (show k j ≤ -2 by omega) (sq_nonneg (q:ℤ))]
  · apply le_trans _ (le_abs_self _)
    linarith only [hq',xj.1,yj.2,mul_le_mul_of_nonneg_left
      (show 2 ≤ k j by omega) (sq_nonneg (q:ℤ))]

/-- Physical separation follows from the inequalities on all translates. -/
lemma realize (formula : H1) (a : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 5)))
    (ha : 0 < a)
    (sep : ∀ x ∈ S, ∀ y ∈ S, ∀ k : Fin 5 → ℤ, x ≠ y ∨ k ≠ 0 →
      4 ≤ ∑ i, (x i - y i + a*(k i:ℝ))^2) :
    ∃ C, IsSpherePacking C ∧ centerDensity C = (S.card:ℝ)/a^5 := by
  refine ⟨_,?_,formula a S ha sep⟩
  intro p pp r rr ne
  obtain ⟨x,hx,k,pk⟩ := pp
  obtain ⟨y,hy,l,rl⟩ := rr
  have diff : x ≠ y ∨ k-l ≠ 0 := by
    by_contra! he
    have eq := sub_eq_zero.mp he.2
    apply ne
    ext i
    rw [pk,rl,he.1,eq]
  have gap := sep x hx y hy (k-l) diff
  have ds : (4:ℝ) ≤ dist p r ^2 := by
    rw [EuclideanSpace.dist_eq,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    apply gap.trans_eq
    refine sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, sq_abs,pk,rl,Pi.sub_apply,Int.cast_sub]
    ring
  nlinarith only [ds,dist_nonneg (x := p) (y := r)]

/-- Each finite pattern realizes its exact density, with period
2√2 q in each of the five coordinates. -/
lemma gridLower (formula : H1) (q : ℕ) (hq : 0 < q) :
  let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
  let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
  let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
  ∀ F : Finset (Fin 5 → ℤ), F ⊆ B → P F →
    ∃ C, IsSpherePacking C ∧ centerDensity C = (F.card:ℝ)/(2*Real.sqrt 2*q)^5 := by
  intro B K P F sub hp
  classical
  let r := Real.sqrt 2/(q:ℝ)
  let f (x : Fin 5 → ℤ) : EuclideanSpace ℝ (Fin 5) :=
    WithLp.toLp 2 fun i => r*(x i:ℝ)
  let a := 2*Real.sqrt 2*q
  have h0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have pr : 0 < r := by dsimp [r]; positivity
  have pa : 0 < a := by dsimp [a]; positivity
  have eq : (F.image f).card = F.card := by
    apply card_image_iff.mpr
    intro x _ y _ e
    funext i
    have g : r*(x i:ℝ) = r*(y i:ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 5) => z i) e
    exact_mod_cast mul_left_cancel₀ pr.ne' g
  rw [← eq]
  apply realize formula a _ pa
  intro u hu v hv k ne
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have g := allShifts q hq F sub hp x hx y hy k
    (ne.imp_left fun h e => h (congrArg f e))
  have ht : 2*(q:ℝ)^2 ≤ ∑ i, ((x i:ℝ)-y i+2*(q:ℝ)^2*k i)^2 := by exact_mod_cast g
  have scale : a = r*(2*(q:ℝ)^2) := by
    dsimp [a,r]
    field_simp
  calc
    (4:ℝ) = r^2*(2*(q:ℝ)^2) := by
      dsimp [r]
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      change _ = (r*(x i:ℝ)-r*(y i:ℝ)+a*(k i:ℝ))^2
      rw [scale]
      ring

/-- Reflection in all five coordinates interchanges the two parities. -/
lemma evenCount (q : ℕ) :
    let T := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)-1))
    (T.filter (fun x => (2:ℤ) ∣ ∑ i, x i)).card = 16*q^5 := by
  intro T
  let f (x : Fin 5 → ℤ) (i) := 2*(q:ℤ)-1-x i
  have twice (x) : f (f x) = x := by funext i; dsimp [f]; ring
  have inside (x) (hx : x ∈ T) : f x ∈ T := by
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have t := mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    dsimp [f]
    omega
  have flip (x) : (2:ℤ) ∣ ∑ i, f x i ↔ ¬(2:ℤ) ∣ ∑ i, x i := by
    dsimp [f]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    omega
  let P (x : Fin 5 → ℤ) := (2:ℤ) ∣ ∑ i, x i
  have same : (T.filter P).card = (T.filter (fun x => ¬P x)).card := by
    refine card_bij' (fun x _ => f x) (fun x _ => f x) ?_ ?_ (fun x _ => twice x)
      (fun x _ => twice x)
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inside _ m,fun t => (flip x).mp t e⟩
    · intro x hx
      obtain ⟨m,e⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inside _ m,(flip x).mpr e⟩
  have total : T.card = (2*q)^5 := by
    dsimp [T]
    rw [Fintype.card_piFinset]
    simp [Int.card_Icc]
    omega
  have comb : (T.filter P).card + (T.filter (fun x => ¬ P x)).card = T.card :=
    card_filter_add_card_filter_not P
  rw [← same,total] at comb
  change (T.filter P).card = _
  rw [mul_pow] at comb
  norm_num at comb
  omega

-- uses note #999668
/-- A nonzero even-sum vector has positive even squared length. -/
lemma evenMin (x : Fin 5 → ℤ) (hx : (2:ℤ) ∣ ∑ i, x i) (hne : x ≠ 0) :
    2 ≤ ∑ i, (x i)^2 := by
  have hdiff : (2 : ℤ) ∣ ∑ i, (x i ^ 2 - x i) := by
    apply Finset.dvd_sum
    intro i _
    simpa [mul_sub, sq] using (x i).even_mul_pred_self.two_dvd
  rw [sum_sub_distrib] at hdiff
  have heven : (2:ℤ) ∣ ∑ i, (x i)^2 := by simpa using dvd_add hdiff hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ i, (x i)^2 := Finset.sum_pos' (fun k _ => sq_nonneg (x k))
    ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
  omega

/-- The upper target at every resolution is attained by the even-sum pattern. -/
lemma reference (q : ℕ) (hq : 0 < q) :
  let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
  let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
  let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
  ∃ F : Finset (Fin 5 → ℤ), F ⊆ B ∧ P F ∧ F.card = 16*q^5 := by
  intro B K P
  let T := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)-1))
  let A := T.filter (fun x => (2:ℤ) ∣ ∑ i, x i)
  let f (x : Fin 5 → ℤ) (i) := (q:ℤ)*x i
  have qp : 0 < (q:ℤ) := by omega
  have bounds (x) (hx : x ∈ A) (i) : 0 ≤ x i ∧ x i ≤ 2*(q:ℤ)-1 :=
    mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  refine ⟨A.image f,?_,?_,?_⟩
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_
    have a := bounds x hx i
    unfold f
    exact ⟨mul_nonneg qp.le a.1,by nlinarith only [qp,mul_le_mul_of_nonneg_left a.2 qp.le]⟩
  · intro u hu v hv ne k _
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    let d (i) := x i-y i+2*(q:ℤ)*k i
    have even : (2:ℤ) ∣ ∑ i, d i := by
      dsimp [d]
      rw [sum_add_distrib,sum_sub_distrib]
      exact dvd_add (dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2)
        (dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    have nz : d ≠ 0 := by
      intro h
      apply ne
      apply congrArg f
      funext i
      have g : x i-y i+2*(q:ℤ)*k i = 0 := congrFun h i
      have a := bounds x hx i
      have b := bounds y hy i
      rcases lt_trichotomy (k i) 0 with l|z|r
      · linarith only [g,a.2,b.1,mul_le_mul_of_nonneg_left
          (show k i ≤ -1 by omega) qp.le]
      · rw [z,mul_zero,add_zero] at g
        exact sub_eq_zero.mp g
      · linarith only [g,a.1,b.2,mul_le_mul_of_nonneg_left
          (show 1 ≤ k i by omega) qp.le]
    refine (mul_le_mul_of_nonneg_right (evenMin d even nz) (sq_nonneg (q:ℤ))).trans_eq ?_
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    dsimp [f,d]
    ring
  · have inj : Function.Injective f := by
      intro x y eq
      funext i
      exact mul_left_cancel₀ qp.ne' (show (q:ℤ)*x i = q*y i from congrFun eq i)
    rw [card_image_of_injective _ inj]
    exact evenCount q

/-- Strict improvement by any packing, including an aperiodic one, forces
the finite test to fail at every sufficiently large dyadic scale. -/
lemma detect (C : Set (EuclideanSpace ℝ (Fin 5))) (hc : IsSpherePacking C)
    (gt : 1/Real.sqrt 128 < centerDensity C) :
    ∀ᶠ n : ℕ in atTop, ¬ (
      let q : ℕ := 2^n
      let B := Fintype.piFinset (fun _ : Fin 5 => Icc (0:ℤ) (2*(q:ℤ)^2 - 1))
      let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
      let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∀ k ∈ K, 2*(q:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q:ℤ)^2*k i)^2
      let cost (x : Fin 5 → ℤ) := ∑ i, (x i)^2
      ∀ S ∈ B.powerset, P S →
        (∀ D ∈ S.powerset, D.card ≤ 2 → ∀ T ∈ B.powerset, T.card ≤ D.card + 1 →
          Disjoint (S \ D) T → P ((S \ D) ∪ T) →
          T.card < D.card ∨ (T.card = D.card ∧ ∑ x ∈ D, cost x ≤ ∑ x ∈ T, cost x)) →
        S.card ≤ 16*q^5) := by
  let q (n : ℕ) := 2^n
  have qt : Tendsto (fun n => (q n:ℝ)) atTop atTop := by
    simpa [q] using (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have p : Tendsto (fun n => 1-3/(q n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := (3:ℝ))).div_atTop qt)
  have lim : Tendsto (fun n => (1/Real.sqrt 128)/(1-3/(q n:ℝ))^5)
      atTop (𝓝 (1/Real.sqrt 128)) := by
    have g := (tendsto_const_nhds (x := 1/Real.sqrt 128)).div (p.pow 5) (by norm_num)
    rw [one_pow,div_one] at g
    exact g
  filter_upwards [eventually_ge_atTop (2:ℕ),lim.eventually (gt_mem_nhds gt)] with n hn small
  intro test
  have hq : 4 ≤ q n := by
    change (2:ℕ)^2 ≤ 2^n
    exact Nat.pow_le_pow_right (by decide) hn
  apply (not_le.mpr (show (1/Real.sqrt 128)/(1-3/(q n:ℝ))^5 < centerDensity C from small))
  refine (gridUpper (q n) (16*q n^5) hq ?_ C hc).trans_eq ?_
  · intro F sub hf
    let K := Fintype.piFinset (fun _ : Fin 5 => Icc (-1:ℤ) 1)
    let P (S : Finset (Fin 5 → ℤ)) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∀ k ∈ K, 2*(q n:ℤ)^2 ≤ ∑ i, (x i-y i+2*(q n:ℤ)^2*k i)^2
    obtain ⟨S,hs,hp,hcard,hx⟩ := exchanges _ F (fun x => ∑ i, (x i)^2) P sub hf
    apply hcard.trans
    apply test S hs hp
    exact fun D hd _ T ht _ => hx D hd T ht
  · have h0 : (0:ℝ) < q n := by exact_mod_cast (show 0 < q n by omega)
    push_cast
    rw [mul_pow,coeff,show 1-3/(q n:ℝ) = ((q n:ℝ)-3)/q n by field_simp]
    rw [div_pow]
    field_simp

/-- Each test is necessary. The periodic realisation of an oversized code
would itself refute the upper bound. -/
lemma converse (formula : H1)
    (hub : ∀ C, IsSpherePacking C → centerDensity C ≤ 1/Real.sqrt 128) : H2 := by
  intro n _ q B K P cost S sub h _
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨C,hc,eq⟩ := gridLower formula q hq S (mem_powerset.mp sub) h
  have g := hub C hc
  rw [eq,mul_pow (2*Real.sqrt 2) _,coeff] at g
  have z := (div_le_iff₀ (by positivity)).mp g
  have zz : (S.card:ℝ) ≤ 16*(q:ℝ)^5 := z.trans_eq (by field_simp)
  exact_mod_cast zz

lemma attain (formula : H1) :
    ∃ C, IsSpherePacking C ∧ centerDensity C = 1/Real.sqrt 128 := by
  obtain ⟨F,b,p,c⟩ := reference 1 (by decide)
  obtain ⟨C,u,h⟩ := gridLower formula 1 (by decide) F b p
  refine ⟨C,u,?_⟩
  rw [h,c]
  push_cast
  rw [mul_one,coeff]
  field_simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a222066.main := by
  intro f h
  constructor
  · obtain ⟨C,c,t⟩ := attain f
    exact ⟨C,c,t.symm⟩
  · rintro _ ⟨C,hc,rfl⟩
    by_contra! gt
    obtain ⟨n,bad,hn⟩ := ((detect C hc gt).and (eventually_ge_atTop (2:ℕ))).exists
    exact bad (h n hn)

end OMA.R_oeis_a222066_R1
