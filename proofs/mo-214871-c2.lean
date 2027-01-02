import OMAStatements.S_mo_214871_c2

open Set Metric MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology Pointwise RealInnerProductSpace
open OMA.S_mo_214871_c2

namespace VolumeProof

variable {n : ℕ} {m : ℝ} {k : ℕ} {N C : Finset (E n)}

private lemma inB {x : E n} : x ∈ B n ↔ ‖x‖ ≤ 1 := by
  simp [B, mem_closedBall]

private lemma compactB (n : ℕ) : IsCompact (B n) := isCompact_closedBall _ _

private lemma rad (k : ℕ) : 0 < radius k ∧ 4 * radius k < 1 := by
  unfold radius
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  linarith [(Nat.cast_nonneg (α := ℝ) k)]

private lemma nets (n k : ℕ) : ∃ N : Finset (E n), Net k N := by
  obtain ⟨s, hs, hf, hc⟩ := finite_cover_balls_of_compact (compactB n) (rad k).1
  refine ⟨hf.toFinset, by simpa using hs, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨y, hf.mem_toFinset.mpr hy, (mem_ball.mp hxy).le⟩

private lemma bestExists (m : ℝ) (k : ℕ) (N : Finset (E n)) :
    ∃ P, Best m k N P := by
  classical
  let F := N.powerset.filter (Allowed m k N)
  have mem (C) : C ∈ F ↔ Allowed m k N C := by
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have hn : F.Nonempty := ⟨∅, (mem _).mpr (by simp [Allowed])⟩
  obtain ⟨C, hC, hmax⟩ := F.exists_max_image (fun D => volume (Balls k D)) hn
  have hc : IsCompact (Balls k C) := C.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  exact ⟨⟨_, hc.insert 0⟩, C, (mem _).mp hC, rfl, fun D hD => hmax D ((mem _).mpr hD)⟩

private def Good (m : ℝ) (S : Set (E n)) :=
  S ⊆ B n ∧ ∀ x ∈ S, ∀ y ∈ S, Fits m x y

private lemma moveFit {x y u v : E n} {r b : ℝ} (h : Fits b x y)
    (hu : dist u x ≤ r) (hv : dist v y ≤ r) : Fits (b + 2*r) u v := by
  rw [dist_eq_norm] at hu hv
  rcases h with h | h
  · left
    calc
      ‖u + v‖ = ‖(x + y) + ((u - x) + (v - y))‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_add_le (x+y) ((u-x)+(v-y)), norm_add_le (u-x) (v-y)]
  · right
    calc
      ‖u - v‖ = ‖(x - y) + ((u - x) - (v - y))‖ := by congr 1; abel
      _ ≤ _ := by linarith [norm_add_le (x-y) ((u-x)-(v-y)), norm_sub_le (u-x) (v-y)]

private lemma nearNorm (u x : E n) : ‖u‖ ≤ dist u x + ‖x‖ := by
  simpa using dist_triangle u x 0

private lemma ballsGood (hC : Allowed m k N C) : Good m (Balls k C) := by
  constructor
  · intro u hu
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.mp hu
    apply inB.mpr
    linarith [nearNorm u x, mem_closedBall.mp hux, hC.2.1 x hx]
  · intro u hu v hv
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.mp hu
    obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp hv
    simpa only [sub_add_cancel] using
      moveFit (hC.2.2 x hx y hy) (mem_closedBall.mp hux) (mem_closedBall.mp hvy)

private lemma bestGood (hm : 1 ≤ m) {P : Compacts (E n)} (h : Best m k N P) :
    Good m (P : Set (E n)) := by
  obtain ⟨C, hC, e, _⟩ := h
  rw [e]
  have hb := ballsGood hC
  have sub : insert 0 (Balls k C) ⊆ B n := insert_subset (inB.mpr (by simp)) hb.1
  refine ⟨sub, ?_⟩
  rintro x hx y hy
  rcases hx with rfl | hx
  · left
    simpa using (inB.mp (sub hy)).trans hm
  rcases hy with rfl | hy
  · left
    simpa using (inB.mp (hb.1 hx)).trans hm
  exact hb.2 _ hx _ hy

/- 缩小后用与之相交的网格球覆盖。每个中心的误差至多为 r。 -/
private lemma lower (hm : 1 ≤ m) (hN : Net k N) {P : Compacts (E n)}
    (hP : Best m k N P) {S : Set (E n)} (hS : Good m S) :
    ENNReal.ofReal ((1 - 4 * radius k) ^ n) * volume S ≤ volume (P : Set (E n)) := by
  classical
  obtain ⟨C, _, he, hmax⟩ := hP
  let a := 1 - 4 * radius k
  have ha : 0 ≤ a := sub_nonneg.mpr (rad k).2.le
  have hr := (rad k).1
  have small (x) (hx : x ∈ S) : ‖a • x‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg ha]
    simpa using mul_le_mul_of_nonneg_left (inB.mp (hS.1 hx)) ha
  let D := N.filter fun u => ∃ x ∈ S, dist u (a • x) ≤ radius k
  have hD : Allowed m k N D := by
    refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
    · intro u hu
      obtain ⟨x, hx, hd⟩ := (Finset.mem_filter.mp hu).2
      have hb := small x hx
      have he' := nearNorm u (a • x)
      dsimp [a] at hb
      linarith
    · intro u hu v hv
      obtain ⟨x, hx, hux⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨y, hy, hvy⟩ := (Finset.mem_filter.mp hv).2
      have h : Fits (a*m) (a • x) (a • y) := by
        unfold Fits
        rw [← smul_add, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg ha]
        exact (hS.2 x hx y hy).imp (fun h => mul_le_mul_of_nonneg_left h ha)
          (fun h => mul_le_mul_of_nonneg_left h ha)
      have ht : a*m + 2 * radius k ≤ m - 2 * radius k := by
        dsimp [a]
        nlinarith
      exact (moveFit h hux hvy).imp (·.trans ht) (·.trans ht)
  have cov : a • S ⊆ Balls k D := by
    rintro _ ⟨x, hx, rfl⟩
    have hax := small x hx
    have ha1 : a ≤ 1 := by unfold a; linarith
    obtain ⟨u, hu, hd⟩ := hN.2 _ (inB.mpr (hax.trans ha1))
    exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, x, hx, (dist_comm _ _).le.trans hd⟩,
      mem_closedBall.mpr hd⟩
  rw [he]
  apply le_trans _ ((hmax D hD).trans (measure_mono (subset_insert _ _)))
  have hvol := measure_mono (μ := volume) cov
  rw [Measure.addHaar_smul_of_nonneg volume ha] at hvol
  simpa [E, a] using hvol

private lemma closedFits (m : ℝ) (n : ℕ) : IsClosed {z : E n × E n | Fits m z.1 z.2} := by
  change IsClosed ({z : E n × E n | ‖z.1 + z.2‖ ≤ m} ∪ {z : E n × E n | ‖z.1 - z.2‖ ≤ m})
  apply IsClosed.union <;> apply isClosed_le <;> fun_prop

/- Vietoris 拓扑下，闭的两点约束在紧集取极限时保持。 -/
private lemma relationLimit {X : Type} [TopologicalSpace X] (R : X → X → Prop)
    (hc : IsClosed {p : X × X | R p.1 p.2})
    {P : ℕ → Compacts X} {L : Compacts X}
    (hp : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, R x y) (ht : Tendsto P atTop (𝓝 L)) :
    ∀ x ∈ L, ∀ y ∈ L, R x y := by
  have ht' : Tendsto (fun i => P i ×ˢ P i) atTop (𝓝 (L ×ˢ L)) :=
    (Compacts.continuous_prod.tendsto (L,L)).comp (ht.prodMk_nhds ht)
  have hs : ((L ×ˢ L : Compacts (X × X)) : Set (X × X)) ⊆ {p | R p.1 p.2} := by
    apply (Compacts.isClosed_subsets_of_isClosed hc).mem_of_tendsto ht'
    exact .of_forall fun i z hz => hp i _ hz.1 _ hz.2
  exact fun x hx y hy => hs (show (x,y) ∈ (L ×ˢ L : Compacts (X × X)) from ⟨hx,hy⟩)

private lemma goodLimit {P : ℕ → Compacts (E n)} {L : Compacts (E n)}
    (hp : ∀ i, Good m (P i : Set (E n))) (ht : Tendsto P atTop (𝓝 L)) :
    Good m (L : Set (E n)) := by
  have hB := Compacts.isClosed_subsets_of_isClosed (compactB n).isClosed
  refine ⟨hB.mem_of_tendsto ht (.of_forall fun i => (hp i).1), ?_⟩
  exact relationLimit (Fits m) (closedFits m n) (fun i => (hp i).2) ht

private lemma radZero : Tendsto radius atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 5 tendsto_natCast_atTop_atTop)

private lemma boundLim (S : Set (E n)) :
    Tendsto (fun k => ENNReal.ofReal ((1 - 4 * radius k) ^ n) * volume S)
      atTop (𝓝 (volume S)) := by
  have ht : Tendsto (fun k => (1 - 4 * radius k) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (4 : ℝ))).mul radZero)).pow n
  simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ht)
    (b := volume S) (Or.inl (by simp))

/- 若极限体积过小，取一个体积仍过小的开邻域。收敛子列最终
包含于该邻域，与有限网的下界趋向比较区域的体积矛盾。 -/
private lemma optimal {N : ℕ → Finset (E n)} {P : ℕ → Compacts (E n)}
    {L : Compacts (E n)} {φ : ℕ → ℕ} (hm : 1 ≤ m) (hN : ∀ k, Net k (N k))
    (hP : ∀ k, Best m k (N k) (P k)) (hφ : StrictMono φ)
    (ht : Tendsto (P ∘ φ) atTop (𝓝 L)) (S : Set (E n)) (hS : Good m S) :
    volume S ≤ volume (L : Set (E n)) := by
  by_contra! h
  obtain ⟨U, hu, ho, hv⟩ := (L : Set (E n)).exists_isOpen_lt_of_lt _ h
  have hev : ∀ᶠ i in atTop, (P (φ i) : Set (E n)) ⊆ U :=
    ht ((Compacts.isOpen_subsets_of_isOpen ho).mem_nhds (show (L : Set (E n)) ⊆ U from hu))
  apply hv.not_ge
  apply le_of_tendsto ((boundLim S).comp hφ.tendsto_atTop)
  filter_upwards [hev] with i hi
  exact (lower hm (hN _) (hP (φ i)) hS).trans (measure_mono hi)

private lemma flipFit {x y : E n} (h : Fits m x y) : Fits m y x := by
  unfold Fits
  rw [add_comm, norm_sub_rev]
  exact h

/- 在相容点与原点之间，严格凸性给出对每个旧点的严格余量。 -/
private lemma strictAdd {x y : E n} {a : ℝ} (hm : 1 ≤ m) (hx : x ≠ 0)
    (hy : ‖y‖ ≤ 1) (h : ‖x + y‖ ≤ m) (ha : 0 < a) (ha' : a < 1) :
    ‖a • x + y‖ < m := by
  have h₁ : x + y ∈ closedBall (0 : E n) m := by simpa [mem_closedBall] using h
  have h₂ : y ∈ closedBall (0 : E n) m := by simpa [mem_closedBall] using hy.trans hm
  have hn : x + y ≠ y := by simpa using hx
  have ht := strictConvex_closedBall ℝ (0 : E n) m h₁ h₂ hn ha
    (sub_pos.mpr ha') (by ring)
  rw [interior_closedBall _ (by linarith : m ≠ 0), mem_ball, dist_zero_right,
    smul_add, sub_smul, one_smul] at ht
  rwa [show a • x + a • y + (y - a • y) = a • x + y by abel] at ht

private lemma openFits (m : ℝ) (n : ℕ) :
    IsOpen {p : E n × E n | ‖p.1 + p.2‖ < m ∨ ‖p.1 - p.2‖ < m} := by
  change IsOpen ({p : E n × E n | ‖p.1 + p.2‖ < m} ∪ {p : E n × E n | ‖p.1 - p.2‖ < m})
  apply IsOpen.union <;> apply isOpen_lt <;> fun_prop

private lemma openAround {X : Type} [TopologicalSpace X] (R : X → X → Prop)
    (ho : IsOpen {p : X × X | R p.1 p.2}) {S : Set X} (hc : IsCompact S)
    {z : X} (h : ∀ y ∈ S, R z y) :
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ u ∈ U, ∀ y ∈ S, R u y := by
  have sub : ({z} : Set X) ×ˢ S ⊆ {p : X × X | R p.1 p.2} := by
    rintro ⟨u,y⟩ ⟨hu, hy⟩
    change u = z at hu
    subst u
    exact h y hy
  obtain ⟨U,V,hu,_,hzu,hsv,huv⟩ := generalized_tube_lemma isCompact_singleton hc ho sub
  exact ⟨U,hu,hzu rfl,fun u hu' y hy => huv (show (u,y) ∈ U ×ˢ V from ⟨hu', hsv hy⟩)⟩

/- 若漏掉相容点，向原点稍作收缩后可以添加整个开邻域，严格增加体积。 -/
private lemma saturated {S : Set (E n)} (hm : 1 ≤ m) (hc : IsCompact S)
    (hzero : (0 : E n) ∈ S) (hs : Good m S) (hmax : ∀ T : Set (E n), Good m T → volume T ≤ volume S) : TypeII m S := by
  refine ⟨hs.1, fun x hx => ⟨hs.2 x, fun h => ?_⟩⟩
  by_contra hnot
  have ho := hc.isClosed.isOpen_compl
  have he : ∀ᶠ a : ℝ in 𝓝[<] 1, a • x ∈ Sᶜ := by
    have ht : Tendsto (fun a : ℝ => a • x) (𝓝[<] 1) (𝓝 x) := by
      have hi : Tendsto (fun a : ℝ => a) (𝓝[<] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.smul (tendsto_const_nhds (x := x))
    exact ht (ho.mem_nhds hnot)
  have hlo : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  have hhi : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 := self_mem_nhdsWithin
  obtain ⟨a, hax, ha, ha'⟩ := (he.and (hlo.and hhi)).exists
  let z := a • x
  have hz : ‖z‖ < 1 := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le (inB.mp hx)) ha'
  let R := fun u y : E n => ‖u + y‖ < m ∨ ‖u - y‖ < m
  have hzS : ∀ y ∈ S, R z y := by
    intro y hy
    change ‖a • x + y‖ < m ∨ ‖a • x - y‖ < m
    have h0 : x ≠ 0 := by rintro rfl; exact hnot hzero
    rcases h y hy with h' | h'
    · exact Or.inl (strictAdd hm h0 (inB.mp (hs.1 hy)) h' ha ha')
    · right
      rw [sub_eq_add_neg] at h' ⊢
      exact strictAdd hm h0 (by simpa using inB.mp (hs.1 hy)) h' ha ha'
  obtain ⟨U,hu,hzu,huv⟩ := openAround R (openFits m n) hc hzS
  let A := U ∩ Sᶜ ∩ ball 0 1 ∩ ball z (1/2)
  have hA : IsOpen A := ((hu.inter ho).inter isOpen_ball).inter isOpen_ball
  have hza : z ∈ A := ⟨⟨⟨hzu, hax⟩,
    by simpa [mem_ball] using hz⟩, mem_ball_self (by norm_num)⟩
  have cross (u) (hu' : u ∈ A) (y) (hy : y ∈ S) : Fits m u y :=
    (huv u hu'.1.1.1 y hy).imp le_of_lt le_of_lt
  have g : Good m (S ∪ A) := by
    refine ⟨union_subset hs.1 (fun _ h => ball_subset_closedBall h.1.2), ?_⟩
    rintro u (hu'|hu') v (hv|hv)
    · exact hs.2 u hu' v hv
    · exact flipFit (cross _ hv _ hu')
    · exact cross _ hu' _ hv
    · right
      rw [← dist_eq_norm]
      linarith [dist_triangle_right u v z, mem_ball.mp hu'.2, mem_ball.mp hv.2]
  have hd : Disjoint S A := disjoint_left.mpr fun _ hs' ha₁ => ha₁.1.1.2 hs'
  have hb := hmax _ g
  rw [measure_union hd hA.measurableSet] at hb
  exact (ENNReal.lt_add_right hc.measure_lt_top.ne (hA.measure_pos volume ⟨z,hza⟩).ne').not_ge hb

/- I 型。取闭包中范数最大的 z，垂直于 z 的非零向量不可能在闭包内。
若沿这样的方向有三项等差数列，两两相加会使中心加倍并保持步长。 -/
private def Stable (T : Set (E n)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T ∨ x - y ∈ T

private lemma stableClosure {S : Set (E n)} (h : TypeI S) : Stable (closure S) := by
  let A := {p : E n × E n | p.1 + p.2 ∈ closure S ∨ p.1 - p.2 ∈ closure S}
  have hc : IsClosed A := by
    change IsClosed (((fun p : E n × E n => p.1 + p.2) ⁻¹' closure S) ∪
      ((fun p : E n × E n => p.1 - p.2) ⁻¹' closure S))
    apply IsClosed.union <;> apply IsClosed.preimage _ isClosed_closure <;> fun_prop
  have hs : closure S ×ˢ closure S ⊆ A := by
    rw [← closure_prod_eq]
    apply closure_minimal _ hc
    exact fun p hp => ((h.2 _).mp hp.1 _ hp.2).imp (fun h => subset_closure h) (fun h => subset_closure h)
  exact fun x hx y hy => hs (show (x,y) ∈ closure S ×ˢ closure S from ⟨hx,hy⟩)

private lemma perp (hn : 2 ≤ n) (z : E n) :
    ∃ v : E n, v ≠ 0 ∧ ⟪z,v⟫ = 0 := by
  have h : (ℝ ∙ z)ᗮ ≠ ⊥ := by
    intro he
    have hd := (ℝ ∙ z).finrank_add_finrank_orthogonal
    rw [he] at hd
    by_cases hz : z = 0
    · subst z
      rw [Submodule.span_zero_singleton ℝ] at hd
      simp [E] at hd
      omega
    · simp [E, finrank_span_singleton hz] at hd
      omega
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨v,hv',Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv⟩

private lemma noTriple {T : Set (E n)} (hc : IsCompact T) (hs : Stable T)
    {v : E n} (hv : v ∉ T) (hv' : v + v ∉ T) (x : E n) (hx : x ∈ T)
    (hp : v + x ∈ T) (hm : -v + x ∈ T) : False := by
  let A := T ∩ (fun y => v + y) ⁻¹' T ∩ (fun y => -v + y) ⁻¹' T
  have ha : IsCompact A := (hc.inter_right (hc.isClosed.preimage (continuous_const.add
    continuous_id))).inter_right (hc.isClosed.preimage (continuous_const.add continuous_id))
  obtain ⟨y, ⟨⟨hy, hpy⟩, hmy⟩, hmax⟩ :=
    ha.exists_isMaxOn ⟨x, ⟨hx,hp⟩,hm⟩ continuous_norm.continuousOn
  change v + y ∈ T at hpy
  change -v + y ∈ T at hmy
  have ha' : y + y ∈ A := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases hs _ hpy _ hmy with h|h
      · rwa [show v + y + (-v + y) = y + y by abel] at h
      · exact (hv' (by rwa [show v + y - (-v + y) = v + v by abel] at h)).elim
    · change v + (y + y) ∈ T
      rcases hs _ hpy _ hy with h|h
      · rwa [← add_assoc]
      · exact (hv (by simpa using h)).elim
    · change -v + (y + y) ∈ T
      rcases hs _ hy _ hmy with h|h
      · rwa [show y + (-v + y) = -v + (y + y) by abel] at h
      · exact (hv (by rwa [show y - (-v + y) = v by abel] at h)).elim
  have hi : ‖y + y‖ ≤ ‖y‖ := hmax ha'
  rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hi
  have hy0 : y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg y])
  exact hv (by simpa [hy0] using hpy)

/- 沿正负两个方向平移。若没有三项等差数列，原集被这两个平移
产生的差集的逆像覆盖，而它们的测度都趋于零。 -/
private lemma nullI (hn : 2 ≤ n) (S : Set (E n)) (h : TypeI S) : volume S = 0 := by
  let T := closure S
  have hc : IsCompact T := (compactB n).of_isClosed_subset isClosed_closure
    (closure_minimal h.1 (compactB n).isClosed)
  have hs : Stable T := stableClosure h
  have h0 : (0 : E n) ∈ S := (h.2 0).mpr fun y hy => Or.inl (by simpa)
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn ⟨0, subset_closure h0⟩ continuous_norm.continuousOn
  obtain ⟨v, hv, hperp⟩ := perp hn z
  have miss (w : E n) (hw : w ≠ 0) (ho : ⟪z,w⟫ = 0) : w ∉ T := by
    intro hT
    have hw' := norm_pos_iff.mpr hw
    rcases hs _ hz _ hT with h'|h'
    · have hle : ‖z + w‖ ≤ ‖z‖ := hmax h'
      nlinarith [norm_add_sq_real z w, norm_nonneg (z + w)]
    · have hle : ‖z - w‖ ≤ ‖z‖ := hmax h'
      nlinarith [norm_sub_sq_real z w, norm_nonneg (z - w)]
  let f := fun w : E n => volume ((w +ᵥ T) \ T)
  have hf : Tendsto f (𝓝 0) (𝓝 0) := tendsto_measure_vadd_sdiff_isCompact_isClosed hc hc.isClosed
  have ht : Tendsto (fun k => radius k • v) atTop (𝓝 (0 : E n)) := by
    simpa using radZero.smul (tendsto_const_nhds (x := v))
  have ht' : Tendsto (fun k => -(radius k • v)) atTop (𝓝 (0 : E n)) := by
    simpa using ht.neg
  have hlim := (hf.comp ht).add (hf.comp ht')
  rw [zero_add] at hlim
  apply le_zero_iff.mp
  apply le_trans (measure_mono (μ := volume) (show S ⊆ T from subset_closure))
  apply ge_of_tendsto hlim
  refine .of_forall fun k => ?_
  let w := radius k • v
  have hw : w ≠ 0 := smul_ne_zero (rad k).1.ne' hv
  have hw' : w + w ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero (by norm_num) hw
  have ho : ⟪z,w⟫ = 0 := by simp [w, inner_smul_right, hperp]
  let A := fun u : E n => (fun x => u + x) ⁻¹' ((u +ᵥ T) \ T)
  have cov : T ⊆ A w ∪ A (-w) := by
    intro x hx
    by_cases hp : w + x ∈ T
    · exact Or.inr ⟨mem_vadd_set.mpr ⟨x,hx,rfl⟩, noTriple hc hs (miss w hw ho)
        (miss _ hw' (by rw [inner_add_right, ho, zero_add])) x hx hp⟩
    · exact Or.inl ⟨mem_vadd_set.mpr ⟨x,hx,rfl⟩, hp⟩
  apply (measure_mono cov).trans
  apply (measure_union_le _ _).trans
  change volume (A w) + volume (A (-w)) ≤ f w + f (-w)
  simp only [A, f, measure_preimage_add, le_refl]

private lemma notDiscrete (hn : 2 ≤ n) :
    ∃ S : Set (E n), TypeI S ∧ 0 ∈ S ∧ 0 ∈ closure (S \ {0}) := by
  obtain ⟨v, hv, _⟩ := perp hn (0 : E n)
  let S := (fun t : ℝ => t • v) '' Icc (-‖v‖⁻¹) ‖v‖⁻¹
  have hvp := norm_pos_iff.mpr hv
  have hz : (0 : E n) ∈ S := ⟨0, ⟨neg_nonpos.mpr (by positivity), by positivity⟩, zero_smul _ _⟩
  refine ⟨S, ⟨?_, ?_⟩, hz, ?_⟩
  · rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩
    apply inB.mpr
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ha,ha'⟩) hvp.le).trans (inv_mul_cancel₀ hvp.ne').le
  · intro x
    constructor
    · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩ _ ⟨b, ⟨hb,hb'⟩, rfl⟩
      by_cases h : -‖v‖⁻¹ ≤ a - b ∧ a - b ≤ ‖v‖⁻¹
      · exact Or.inr ⟨a-b, h, sub_smul _ _ _⟩
      · left
        exact ⟨a+b, ⟨by grind, by grind⟩, add_smul _ _ _⟩
    · intro h
      simpa using h 0 hz
  · have ht : Tendsto (fun k => radius k • v) atTop (𝓝 (0 : E n)) := by
      simpa using radZero.smul (tendsto_const_nhds (x := v))
    apply mem_closure_of_tendsto ht
    filter_upwards [radZero.eventually (Iio_mem_nhds (inv_pos.mpr hvp))] with k hk
    exact ⟨⟨radius k, ⟨(neg_nonpos.mpr (inv_pos.mpr hvp).le).trans (rad k).1.le, le_of_lt hk⟩, rfl⟩, smul_ne_zero (rad k).1.ne' hv⟩

private lemma origin (hm : 1 ≤ m) {R : Set (E n)} (h : TypeII m R) : (0 : E n) ∈ R := by
  apply (h.2 _ (inB.mpr (by simp))).mpr
  intro y hy
  left
  simpa using (inB.mp (h.1 hy)).trans hm

private lemma ballPos (n : ℕ) : 0 < volume (B n) :=
  lt_of_lt_of_le (isOpen_ball.measure_pos volume
    ⟨(0 : E n), mem_ball_self (by norm_num : (0:ℝ) < 1)⟩)
    (measure_mono ball_subset_closedBall)

private lemma lineCase : TypeI (B 1) ∧ 0 < volume (B 1) := by
  have mem (x : E 1) : x ∈ B 1 ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 := by
    rw [inB, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, abs_le]
  refine ⟨⟨Subset.rfl, fun x => ⟨?_, ?_⟩⟩, ballPos _⟩
  · intro hx y hy
    rw [mem] at hx hy
    rw [mem, mem]
    simp only [PiLp.add_apply, PiLp.sub_apply]
    grind
  · intro h
    simpa using h 0 (inB.mpr (by simp))

private lemma shrinkFit {x y : E n} (hm : 1 ≤ m) (hy : ‖y‖ ≤ 1)
    (h : Fits m x y) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : Fits m (a • x) y := by
  rcases ha.eq_or_lt with e | ha
  · left
    simpa [← e] using hy.trans hm
  rcases ha'.eq_or_lt with e | ha'
  · simpa [e] using h
  by_cases hx : x = 0
  · simpa [hx] using h
  rcases h with h|h
  · exact Or.inl (strictAdd hm hx hy h ha ha').le
  · right
    rw [sub_eq_add_neg] at h ⊢
    exact (strictAdd hm hx (by simpa using hy) h ha ha').le

private lemma geometry {R : Set (E n)} (hm : 1 ≤ m) (hupper : m ≤ Real.sqrt 2) (hr : TypeII m R) :
    IsCompact R ∧ closedBall 0 (Real.sqrt (m^2 - 1)) ⊆ R ∧
    ∀ x ∈ R, ∀ a : ℝ, |a| ≤ 1 → a • x ∈ R := by
  have pair (x) (hx : x ∈ R) := (hr.2 x (hr.1 hx)).mp hx
  refine ⟨?_, ?_, ?_⟩
  · have h : R = B n ∩ ⋂ y ∈ R, {x | Fits m x y} := by
      ext x
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
      exact ⟨fun hx => ⟨hr.1 hx, pair x hx⟩, fun hx => (hr.2 _ hx.1).mpr hx.2⟩
    have hc (y : E n) : IsClosed {x | Fits m x y} := by
      change IsClosed ({x : E n | ‖x + y‖ ≤ m} ∪ {x : E n | ‖x - y‖ ≤ m})
      apply IsClosed.union <;> apply isClosed_le <;> fun_prop
    rw [h]
    exact (compactB n).inter_right (isClosed_biInter fun y _ => hc y)
  · intro x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have h₁ : ‖x‖ ^ 2 ≤ m ^ 2 - 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ m ^ 2 - 1 by nlinarith), norm_nonneg x]
    have h₂ : ‖x‖ ≤ 1 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), norm_nonneg x]
    apply (hr.2 x (inB.mpr h₂)).mpr
    intro y hy
    have hy' := inB.mp (hr.1 hy)
    unfold Fits
    by_contra! hn
    nlinarith [norm_add_sq_real x y, norm_sub_sq_real x y, norm_nonneg y]
  · intro x hx a ha
    have hb : a • x ∈ B n := by
      rw [inB, norm_smul, Real.norm_eq_abs]
      exact mul_le_one₀ ha (norm_nonneg x) (inB.mp (hr.1 hx))
    apply (hr.2 _ hb).mpr
    intro y hy
    have hxy := pair x hx y hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp ha
    rcases le_total 0 a with h | h
    · exact shrinkFit hm (inB.mp (hr.1 hy)) hxy h h₂
    have hh : Fits m (-x) y := by
      unfold Fits
      rw [show -x + y = -(x-y) by abel, show -x - y = -(x+y) by abel, norm_neg, norm_neg]
      exact Or.symm hxy
    simpa using shrinkFit hm (inB.mp (hr.1 hy)) hh (neg_nonneg.mpr h) (by linarith : -a ≤ 1)

private lemma coverCount (hm : 1 ≤ m) {L : Set (E n)} (hl : TypeII m L)
    (hmax : ∀ R : Set (E n), TypeII m R → volume R ≤ volume L)
    {p : ℝ} (hp : 0 ≤ p) (q : ℕ) :
    Covers (n := n) m p q ↔ (q = 0 ∧ p = 0) ∨
      (q = 1 ∧ ENNReal.ofReal (p / 100) * volume (B n) ≤ volume L) := by
  constructor
  · rintro ⟨F,hF,hd,hv⟩
    have ht : q ≤ 1 := by
      by_contra! hq
      let i : Fin q := ⟨0, by omega⟩
      let j : Fin q := ⟨1, hq⟩
      exact disjoint_left.mp (hd (show i ≠ j from fun e => by
        have he := congrArg Fin.val e
        change (0:ℕ) = 1 at he
        omega)) (origin hm (hF i)) (origin hm (hF j))
    interval_cases q
    · left
      refine ⟨rfl, le_antisymm ?_ hp⟩
      by_contra! hpos
      have hb := ballPos n
      have hlt := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (show 0 < p / 100 by positivity)).ne' hb.ne'
      simp only [iUnion_of_empty, measure_empty] at hv
      exact hlt.not_ge hv
    · have hu : (⋃ i, F i) = F 0 := by
        apply le_antisymm _ (subset_iUnion F 0)
        exact iUnion_subset fun i => (congrArg F (Subsingleton.elim i 0)).le
      rw [hu] at hv
      exact Or.inr ⟨rfl, hv.trans (hmax _ (hF 0))⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,h⟩)
    · exact ⟨fun _ => L, fun _ => hl, fun i => Fin.elim0 i, by simp⟩
    · refine ⟨fun _ => L, fun _ => hl, fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
      exact h.trans (measure_mono (subset_iUnion (fun _ : Fin 1 => L) 0))

private lemma zeroLimit {P : ℕ → Compacts (E n)} {L : Compacts (E n)}
    (hz : ∀ k, (0 : E n) ∈ P k) (ht : Tendsto P atTop (𝓝 L)) : (0 : E n) ∈ L := by
  by_contra hn
  have he : ∀ᶠ k in atTop, (P k : Set (E n)) ⊆ ({0} : Set (E n))ᶜ :=
    ht ((Compacts.isOpen_subsets_of_isOpen isClosed_singleton.isOpen_compl).mem_nhds
      (show (L : Set (E n)) ⊆ ({0} : Set (E n))ᶜ from
        fun x hx h => hn ((show x = 0 from h) ▸ hx)))
  obtain ⟨k,hk⟩ := he.exists
  exact hk (hz k) rfl

end VolumeProof

open VolumeProof

theorem OMA.solution : type_of% @OMA.S_mo_214871_c2.main := by
  refine ⟨lineCase, fun n hn => ⟨nullI hn, notDiscrete hn⟩, ?_⟩
  intro n m hm hupper
  refine ⟨fun R hr => geometry hm hupper hr, nets n, ?_⟩
  intro N hN
  choose P₀ h₀ using fun k => bestExists m k (N k)
  refine ⟨⟨P₀,h₀⟩, ?_⟩
  intro P hP
  have hg (k) := bestGood hm (hP k)
  constructor
  · obtain ⟨L, _, φ, hφ, ht⟩ :=
      (Compacts.isCompact_subsets_of_isCompact (compactB n)).tendsto_subseq
        (x := P) (fun k => (hg k).1)
    exact ⟨φ, L, hφ, ht⟩
  intro φ L hφ ht
  have hL := goodLimit (P := P ∘ φ) (fun i => hg (φ i)) ht
  have hzero : (0 : E n) ∈ L := by
    apply zeroLimit _ ht
    intro k
    obtain ⟨C, _, e, _⟩ := hP (φ k)
    change (0 : E n) ∈ (P (φ k) : Set (E n))
    rw [e]
    exact mem_insert _ _
  have hmax := optimal hm hN hP hφ ht
  have htype := saturated hm L.isCompact hzero hL hmax
  have hmax' (R : Set (E n)) (hr : TypeII m R) : volume R ≤ volume (L : Set (E n)) :=
    hmax R ⟨hr.1,fun x hx => (hr.2 x (hr.1 hx)).mp hx⟩
  have hlo (k) := lower hm (hN k) (hP k) hL
  have heq : volume (L : Set (E n)) = ⨆ k, volume (P k : Set (E n)) := by
    apply le_antisymm
    · apply le_of_tendsto (boundLim (L : Set (E n)))
      exact .of_forall fun k => (hlo k).trans (le_iSup (fun i => volume (P i : Set (E n))) k)
    · exact iSup_le fun k => hmax _ (hg k)
  refine ⟨htype, hmax', hlo, heq, ?_⟩
  intro p hp _hp' q
  rw [← heq]
  exact coverCount hm htype hmax' hp q

