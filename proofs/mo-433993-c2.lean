import OMAStatements.S_mo_433993_c2

open OMA.S_mo_433993_c2 Finset
open scoped RealInnerProductSpace

namespace Displacement
noncomputable section
variable {d k n : ℕ} {S : Family d} {c : V d}

lemma point_inner (s t : Vertex d) :
    ⟪point s, point t⟫ = ((s ∩ t).card : ℝ) := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ i : Fin d, if i ∈ s ∩ t then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
        simp [point, hs, ht]
    _ = _ := by rw [sum_ite_mem]; simp

lemma point_norm (s : Vertex d) : ‖point s‖ ^ 2 = (s.card : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, point_inner, inter_self]

lemma point_inj : Function.Injective (@point d) := by
  intro s t h
  ext i
  have e := congrArg (fun x : V d => x i) h
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [point, hs, ht] at e ⊢

/-- 用凸组合与支撑超平面刻画凸包中离原点最近的点。 -/
structure Cert (S : Family d) (c : V d) : Prop where
  plane : ∀ s ∈ S, ⟪c,c⟫ ≤ ⟪c,point s⟫
  weights : ∃ w : Vertex d → ℝ, (∀ s ∈ S, 0 ≤ w s) ∧
    ∑ s ∈ S, w s = 1 ∧ ∑ s ∈ S, w s • point s = c

lemma exists_cert (h : S.Nonempty) : ∃ c, Cert S c := by
  classical
  let F := S.image point
  have hne : (convexHull ℝ (F : Set (V d))).Nonempty := by
    obtain ⟨s, hs⟩ := h
    exact ⟨point s, subset_convexHull ℝ _ (mem_image_of_mem point hs : point s ∈ F)⟩
  have hcv := convex_convexHull ℝ (F : Set (V d))
  obtain ⟨p, hp, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (F.finite_toSet.isCompact_convexHull ℝ).isClosed.isComplete hcv 0
  refine ⟨p, ?_, ?_⟩
  · intro s hs
    have hi := (norm_eq_iInf_iff_real_inner_le_zero hcv hp).mp hmin (point s)
      (subset_convexHull ℝ _ (mem_image_of_mem point hs : point s ∈ F))
    simpa [inner_sub_right] using hi
  · obtain ⟨w, hw, hw1, hwp⟩ := Finset.mem_convexHull.mp hp
    rw [Finset.centerMass, hw1, inv_one, one_smul] at hwp
    unfold F at hw1 hwp
    rw [sum_image point_inj.injOn] at hw1 hwp
    exact ⟨fun s => w (point s), fun s hs => hw _ (mem_image_of_mem point hs), hw1, hwp⟩

lemma Cert.average (hc : Cert S c) (x : V d) (b : ℝ)
    (h : ∀ s ∈ S, b ≤ ⟪x,point s⟫) : b ≤ ⟪x,c⟫ := by
  obtain ⟨w, hw, hsum, hrep⟩ := hc.weights
  calc
    b = (∑ s ∈ S, w s) * b := by rw [hsum, one_mul]
    _ ≤ ⟪x,c⟫ := by
      rw [← hrep, inner_sum, sum_mul]
      apply sum_le_sum
      intro s hs
      rw [real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (h s hs) (hw s hs)

/-- 正权重的点都在支撑超平面上，其仿射包包含 c，且方向空间与 c 正交。 -/
lemma Cert.mem (hc : Cert S c) : c ∈ candidates S := by
  classical
  obtain ⟨w, hw, hsum, hrep⟩ := hc.weights
  have ht : ∀ s ∈ S, w s ≠ 0 → ⟪c,point s⟫ = ⟪c,c⟫ := by
    have hz : ∑ s ∈ S, w s * (⟪c,point s⟫ - ⟪c,c⟫) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, hsum, one_mul]
      have e := congrArg (fun x => ⟪c,x⟫) hrep
      simp only [inner_sum, real_inner_smul_right] at e
      exact sub_eq_zero.mpr e
    have hall := (sum_eq_zero_iff_of_nonneg (fun s hs =>
      mul_nonneg (hw s hs) (sub_nonneg.mpr (hc.plane s hs)))).mp hz
    exact fun s hs hn => sub_eq_zero.mp ((mul_eq_zero.mp (hall s hs)).resolve_left hn)
  obtain ⟨a, ha, haw⟩ : ∃ a ∈ S, w a ≠ 0 := by
    by_contra! hzero
    have : (1 : ℝ) = 0 := hsum.symm.trans (sum_eq_zero hzero)
    exact one_ne_zero this
  let T := S.filter fun s => w s ≠ 0
  let L := Submodule.span ℝ ((fun s => point s - point a) '' (T : Set (Vertex d)))
  have hmem : point a - c ∈ L := by
    have he : ∑ s ∈ S, w s • (point s - point a) = c - point a := by
      simp_rw [smul_sub]
      rw [sum_sub_distrib, hrep, ← sum_smul, hsum, one_smul]
    rw [← neg_sub, ← he]
    apply L.neg_mem
    apply L.sum_mem
    intro s hs
    by_cases hws : w s = 0
    · simp [hws]
    exact L.smul_mem _ (Submodule.subset_span ⟨s, mem_filter.mpr ⟨hs,hws⟩, rfl⟩)
  have heq : point a - c = L.starProjection (point a) := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem
    intro y hy
    rw [sub_sub_cancel]
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨hs, hw'⟩ := mem_filter.mp (show s ∈ T from hs)
      rw [inner_sub_right, ht s hs hw', ht a ha haw, sub_self]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul r x _ hx => rw [real_inner_smul_right, hx, mul_zero]
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(a,T), mem_product.mpr
    ⟨ha, mem_powerset.mpr (filter_subset _ _)⟩, ?_⟩, hc.plane⟩
  change point a - L.starProjection (point a) = c
  rw [← heq, sub_sub_cancel]

lemma Cert.comparison (hc : Cert S c) {p : V d} (hp : p ∈ candidates S) :
    ‖p - c‖ ^ 2 + ⟪p,p⟫ ≤ ⟪c,c⟫ := by
  have h := hc.average p _ (mem_filter.mp hp).2
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  linarith

lemma Cert.scores_eq (hc : Cert S c) : scores S = {‖mean S - c‖ ^ 2} := by
  classical
  ext r
  rw [mem_singleton]
  constructor
  · intro hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have he : ‖p - c‖ ^ 2 = 0 := by
      linarith [hc.comparison h1, h2 c hc.mem, sq_nonneg ‖p - c‖]
    have ep : p = c := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
    rw [ep]
  · rintro rfl
    refine mem_image.mpr ⟨c, mem_filter.mpr ⟨hc.mem, ?_⟩, rfl⟩
    intro p hp
    linarith [hc.comparison hp, sq_nonneg ‖p - c‖]

lemma Cert.encloses (hc : Cert S c) (hk : ∀ s ∈ S, s.card = k) :
    ∀ s ∈ S, ‖point s - c‖ ^ 2 ≤ (k : ℝ) - ‖c‖ ^ 2 := by
  intro s hs
  have h := hc.plane s hs
  rw [real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, point_norm, hk s hs, real_inner_comm]
  linarith

/-- 若把球心从 c 移到 x，所需半径的平方至少增加 ‖x - c‖²。 -/
lemma Cert.lower (hc : Cert S c) (hk : ∀ s ∈ S, s.card = k)
    (x : V d) (r : ℝ) (hr : ∀ s ∈ S, ‖point s - x‖ ^ 2 ≤ r) :
    (k : ℝ) - ‖c‖ ^ 2 + ‖x - c‖ ^ 2 ≤ r := by
  have h : ((k : ℝ) + ‖x‖ ^ 2 - r) / 2 ≤ ⟪x,c⟫ := by
    apply hc.average
    intro s hs
    have h := hr s hs
    rw [norm_sub_sq_real, point_norm, hk s hs, real_inner_comm] at h
    linarith
  rw [norm_sub_sq_real]
  linarith

lemma Cert.center (hc : Cert S c) (hk : ∀ s ∈ S, s.card = k) : Center S c := by
  refine ⟨_, hc.encloses hk, ?_⟩
  intro x t h
  linarith [hc.lower hk x t h, sq_nonneg ‖x - c‖]

lemma Cert.unique (hc : Cert S c) (hk : ∀ s ∈ S, s.card = k)
    {x : V d} (hx : Center S x) : x = c := by
  obtain ⟨r, hr, hm⟩ := hx
  have h : ‖x - c‖ ^ 2 = 0 := by
    linarith [hc.lower hk x r hr, hm c _ (hc.encloses hk), sq_nonneg ‖x - c‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

lemma Cert.norm_lower (hc : Cert S c) (hk : ∀ s ∈ S, s.card = k) (hd : 0 < d) :
    (k : ℝ) ^ 2 / d ≤ ‖c‖ ^ 2 := by
  let u := point (univ : Vertex d)
  have hu : ‖u‖ ^ 2 = (d : ℝ) := by simp [u, point_norm]
  have hi : (k : ℝ) ≤ ⟪u,c⟫ := by
    apply hc.average
    intro s hs
    simp [u, point_inner, hk s hs]
  have h := real_inner_le_norm u c
  apply (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  rw [← hu, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hi.trans h) 2

lemma Cert.mean_inner (hc : Cert S c) (h : S.Nonempty) : ‖c‖ ^ 2 ≤ ⟪mean S,c⟫ := by
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr h
  rw [mean, real_inner_comm, real_inner_smul_right, inner_sum, ← real_inner_self_eq_norm_sq]
  calc
    _ = (S.card : ℝ)⁻¹ * (∑ _s ∈ S, ⟪c,c⟫) := by
      rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hc.plane) (by positivity)

lemma mean_norm_le (h : S.Nonempty) (b : ℝ)
    (hb : ∀ s ∈ S, ∑ t ∈ S, ((s ∩ t).card : ℝ) ≤ b) :
    ‖mean S‖ ^ 2 ≤ b / S.card := by
  have hpos : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr h
  rw [← real_inner_self_eq_norm_sq, mean, real_inner_smul_left, real_inner_smul_right,
    sum_inner]
  simp_rw [inner_sum, point_inner]
  calc
    _ ≤ (S.card : ℝ)⁻¹ * ((S.card : ℝ)⁻¹ * (∑ _s ∈ S, b)) := by
      gcongr
      exact hb _ ‹_›
    _ = b / S.card := by
      rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne', div_eq_inv_mul]

lemma row_le (hk : ∀ s ∈ S, s.card = k) (s : Vertex d) (hs : s ∈ S) :
    ∑ t ∈ S, ((s ∩ t).card : ℝ) ≤ (S.card : ℝ) * (k - 1 : ℝ) + 1 := by
  calc
    _ ≤ ∑ t ∈ S, ((k - 1 : ℝ) + if s = t then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro t ht
      by_cases he : s = t
      · subst t
        simp [hk s hs]
      rw [if_neg he, add_zero, le_sub_iff_add_le]
      have hlt : (s ∩ t).card < k := by
        rw [← hk s hs]
        apply card_lt_card
        refine ⟨inter_subset_left, fun hst => he ?_⟩
        exact eq_of_subset_of_card_le (fun i hi => (mem_inter.mp (hst hi)).2)
          (by rw [hk s hs, hk t ht])
      exact_mod_cast hlt
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, if_pos hs]

lemma Cert.estimate (hc : Cert S c) (h : S.Nonempty) (hk : ∀ s ∈ S, s.card = k)
    (hd : 0 < d) :
    ‖mean S - c‖ ^ 2 ≤ (k : ℝ) * (d - (k : ℝ)) / d - ((S.card : ℝ) - 1) / S.card := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  rw [norm_sub_sq_real]
  calc
    _ ≤ ((S.card : ℝ) * (k - 1 : ℝ) + 1) / S.card - (k : ℝ) ^ 2 / d := by
      linarith [hc.mean_inner h, hc.norm_lower hk hd, mean_norm_le h _ (row_le hk)]
    _ = _ := by field_simp; ring

/-- 按固定支集的内外两部分拆分顶点。 -/
lemma overlap_card (s : Vertex d) (hs : s.card = k) (i : ℕ) (hi : i ≤ k) :
    ((layer d k).filter fun t => (s ∩ t).card = i).card =
      k.choose i * (d-k).choose (k-i) := by
  let P := powersetCard i s ×ˢ powersetCard (k-i) (univ \ s)
  have hP : P.card = k.choose i * (d-k).choose (k-i) := by
    simp [P, card_powersetCard, card_sdiff_of_subset (subset_univ s), hs]
  have decomp : ∀ p ∈ P, s ∩ (p.1 ∪ p.2) = p.1 ∧ (p.1 ∪ p.2) \ s = p.2 := by
    rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have h1 := (mem_powersetCard.mp ha).1
    have h2 := (mem_powersetCard.mp hb).1
    constructor <;> ext j <;> simp only [mem_inter, mem_union, mem_sdiff] <;> grind
  rw [← hP]
  refine card_bij' (fun t _ => (s ∩ t, t \ s)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hm,he⟩ := mem_filter.mp ht
    have ht' := (mem_powersetCard.mp hm).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, he⟩,
      mem_powersetCard.mpr ⟨fun j hj => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hj).2⟩,
        by rw [card_sdiff, ht', he]⟩⟩
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ha1,ha2⟩ := mem_powersetCard.mp ha
    obtain ⟨hb1,hb2⟩ := mem_powersetCard.mp hb
    have hd : Disjoint p.1 p.2 := disjoint_left.mpr fun j hj hj' =>
      (mem_sdiff.mp (hb1 hj')).2 (ha1 hj)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_union_of_disjoint hd, ha2, hb2, Nat.add_sub_of_le hi]⟩,
      by rw [(decomp p hp).1,ha2]⟩
  · intro t _
    change (s ∩ t) ∪ t \ s = t
    rw [inter_comm, union_comm, sdiff_union_inter]
  · intro p hp
    exact Prod.ext (decomp p hp).1 (decomp p hp).2

lemma overlap_sum (s : Vertex d) (hs : s.card = k) (f : ℕ → ℝ) :
    ∑ t ∈ layer d k, f (s ∩ t).card =
      ∑ i ∈ range (k+1), ((k.choose i * (d-k).choose (k-i) : ℕ) : ℝ) * f i := by
  have hm : ∀ t ∈ layer d k, (s ∩ t).card ∈ range (k+1) := by
    intro t _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hs.le))
  rw [← sum_fiberwise_of_maps_to' (g := fun t => (s ∩ t).card) hm f]
  apply sum_congr rfl
  intro i hi
  rw [sum_const, nsmul_eq_mul, overlap_card s hs i (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma Cert.overlap_estimate (hc : Cert S c) (h : S.Nonempty) (hk : ∀ s ∈ S, s.card = k)
    (hd : 0 < d) (r : ℕ) :
    ‖mean S - c‖ ^ 2 ≤ (r : ℝ) + excess d k r / S.card - (k : ℝ)^2 / d := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  have hsub : S ⊆ layer d k := fun t ht => mem_powersetCard.mpr ⟨subset_univ _, hk t ht⟩
  have hb : ∀ s ∈ S, ∑ t ∈ S, ((s ∩ t).card : ℝ) ≤
      (S.card : ℝ) * r + excess d k r := by
    intro s hs
    let f := fun i : ℕ => max ((i : ℝ) - r) 0
    calc
      _ ≤ ∑ t ∈ S, ((r : ℝ) + f (s ∩ t).card) := by
        apply sum_le_sum
        intro t _
        dsimp [f]
        linarith [le_max_left (((s ∩ t).card : ℝ) - r) 0]
      _ = (S.card : ℝ) * r + ∑ t ∈ S, f (s ∩ t).card := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * r + ∑ t ∈ layer d k, f (s ∩ t).card := by
        exact add_le_add_right (sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => le_max_right _ _)) _
      _ = _ := by rw [overlap_sum s (hk s hs) f]; rfl
  have hnorm := mean_norm_le h _ hb
  rw [add_div, mul_div_cancel_left₀ _ hn.ne'] at hnorm
  rw [norm_sub_sq_real]
  linarith [hc.mean_inner h, hc.norm_lower hk hd]

lemma full_center (h : S.Nonempty) (hk : ∀ s ∈ S, s.card = k)
    (he : S.card = d.choose k) : Center S (mean S) := by
  have hfull : S = layer d k := by
    apply eq_of_subset_of_card_le (fun t ht => mem_powersetCard.mpr ⟨subset_univ _, hk t ht⟩)
    simp [he]
  have hn : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr h
  let b := (S.card : ℝ)⁻¹ *
    ∑ i ∈ range (k+1), ((k.choose i * (d-k).choose (k-i) : ℕ) : ℝ) * (i : ℝ)
  have hi : ∀ s ∈ S, ⟪mean S,point s⟫ = b := by
    intro s hs
    rw [real_inner_comm, mean, real_inner_smul_right, inner_sum]
    simp_rw [point_inner]
    unfold b
    congr 1
    rw [hfull]
    exact overlap_sum s (hk s hs) fun i => (i : ℝ)
  have hc : Cert S (mean S) := by
    constructor
    · intro s hs
      rw [hi s hs]
      have hh : ⟪mean S, ∑ t ∈ S, point t⟫ = ∑ _t ∈ S, b := by
        rw [inner_sum]
        exact sum_congr rfl hi
      conv_lhs => rhs; unfold mean
      rw [real_inner_smul_right, hh, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn.ne']
    · refine ⟨fun _ => (S.card : ℝ)⁻¹, fun _ _ => by positivity, ?_, ?_⟩
      · rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
      · rw [← Finset.smul_sum]; rfl
  exact hc.center hk

lemma families_iff : S ∈ powersetCard n (layer d k) ↔
    S.card = n ∧ ∀ s ∈ S, s.card = k := by
  rw [mem_powersetCard, and_comm]
  simp [layer, Finset.subset_iff]

lemma scores_iff (h : S.Nonempty) (hk : ∀ s ∈ S, s.card = k) (v : ℝ) :
    v ∈ scores S ↔ ∃ c, Center S c ∧ ‖mean S - c‖ ^ 2 = v := by
  obtain ⟨p,hp⟩ := exists_cert h
  rw [hp.scores_eq, mem_singleton]
  constructor
  · intro e
    exact ⟨p, hp.center hk, e.symm⟩
  · rintro ⟨c,hc,rfl⟩
    rw [hp.unique hk hc]

lemma sharp (hn : 0 < n) (hf : n ≤ d.choose k) :
    (∀ S : Family d, S.card = n → (∀ s ∈ S, s.card = k) →
      (∃! c : V d, Center S c) ∧ ∀ c : V d, Center S c → ‖mean S - c‖ ^ 2 ≤ bound d k n) ∧
    (∃ (S : Family d) (c : V d), S.card = n ∧ (∀ s ∈ S, s.card = k) ∧
      Center S c ∧ ‖mean S - c‖ ^ 2 = bound d k n) := by
  classical
  let F := powersetCard n (layer d k)
  let B := F.biUnion scores
  have hupper : ∀ v ∈ B, v ≤ bound d k n :=
    fun v hv => le_max' (insert 0 B) v (mem_insert_of_mem hv)
  constructor
  · intro S hs hk
    have hne := card_pos.mp (hs.symm ▸ hn : 0 < S.card)
    obtain ⟨p,hp⟩ := exists_cert hne
    refine ⟨⟨p, hp.center hk, fun _ hx => hp.unique hk hx⟩, ?_⟩
    intro c hc
    exact hupper _ (mem_biUnion.mpr ⟨S, families_iff.mpr ⟨hs,hk⟩,
      (scores_iff hne hk _).mpr ⟨c,hc,rfl⟩⟩)
  · have hb : bound d k n ∈ B := by
      rcases mem_insert.mp (show bound d k n ∈ insert 0 B from max'_mem _ _) with he|hm
      · obtain ⟨S,hS⟩ : F.Nonempty := powersetCard_nonempty.mpr (by simpa [layer] using hf)
        obtain ⟨hs,hk⟩ := families_iff.mp hS
        obtain ⟨c,hc⟩ := exists_cert (card_pos.mp (hs.symm ▸ hn : 0 < S.card))
        have hv : ‖mean S - c‖ ^ 2 ∈ B :=
          mem_biUnion.mpr ⟨S,hS, by rw [hc.scores_eq]; exact mem_singleton_self _⟩
        have eq := le_antisymm (hupper _ hv) (he.le.trans (sq_nonneg _))
        exact eq ▸ hv
      · exact hm
    obtain ⟨S,hS,hv⟩ := mem_biUnion.mp hb
    obtain ⟨hs,hk⟩ := families_iff.mp hS
    obtain ⟨c,hc,he⟩ := (scores_iff (card_pos.mp (hs.symm ▸ hn : 0 < S.card)) hk _).mp hv
    exact ⟨S,c,hs,hk,hc,he⟩

lemma jung_lt (hd : 0 < d) (hk : 0 < k) (hn : 0 < n) :
    (k : ℝ) * (d - (k : ℝ)) / d - ((n : ℝ) - 1) / n < (k : ℝ) * d / (d + 1) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply lt_of_le_of_lt (sub_le_self _ (div_nonneg (sub_nonneg.mpr hn') (by positivity)))
  apply (div_lt_div_iff₀ hd' (by positivity)).mpr
  have h : (d : ℝ) - (k : ℝ) < (d : ℝ) * d / (d + 1) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith
  have h' := (lt_div_iff₀ (by positivity : (0 : ℝ) < d + 1)).mp h
  linarith [mul_lt_mul_of_pos_left h' (by positivity : (0 : ℝ) < k)]

end
end Displacement

open Displacement in
theorem OMA.solution : type_of% @OMA.S_mo_433993_c2.main := by
  intro d k n hkd hn hf
  obtain ⟨hu,ha⟩ := sharp hn hf
  refine ⟨hu, ha, ?_⟩
  obtain ⟨S,c,hs,hk,hc,he⟩ := ha
  have hne := card_pos.mp (hs.symm ▸ hn : 0 < S.card)
  obtain ⟨p,hp⟩ := exists_cert hne
  have hd := Nat.zero_lt_of_lt hkd
  have h := hp.estimate hne hk hd
  rw [← hp.unique hk hc, he, hs] at h
  refine ⟨h, ?_, ?_, fun hpos => h.trans_lt (jung_lt hd hpos hn)⟩
  · intro r
    have hr := hp.overlap_estimate hne hk hd r
    rwa [← hp.unique hk hc, he, hs] at hr
  · intro hfull
    have hm := full_center hne hk (hs.trans hfull)
    rw [← he, hp.unique hk hc, hp.unique hk hm, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
