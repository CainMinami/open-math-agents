import OMAStatements.S_mo_287681_c2

namespace OMA.S_mo_287681_c2
open Set Filter Topology Metric
noncomputable section
variable {n d : ℕ} {D K : Set (Space n)} {f : Space n → Space n}

private theorem compactHull {F : Set (Space n → ℂ)}
    (hc : ∀ g ∈ F, ContinuousOn g D) {L : Set (Space n)}
    (hL : IsCompact L) (hLD : L ⊆ D) (h : hull D F K ⊆ L) :
    IsCompact (hull D F K) := by
  apply hL.of_isClosed_subset _ h
  apply isClosed_of_closure_subset
  intro x hx
  have xl := closure_minimal h hL.isClosed hx
  refine ⟨hLD xl, fun g hg r hr => ?_⟩
  have cl : IsClosed {z | z ∈ L ∧ ‖g z‖ ≤ r} :=
    hL.isClosed.isClosed_le ((hc g hg).mono hLD).norm continuousOn_const
  have sub : hull D F K ⊆ {z | z ∈ L ∧ ‖g z‖ ≤ r} := fun _ hz => ⟨h hz, hz.2 g hg r hr⟩
  exact (closure_minimal sub cl hx).2

private theorem transfer (n d : ℕ) (D : Set (Space n)) (f : Space n → Space n)
    (s : Fin d → Space n → Space n) (F G : Set (Space n → ℂ))
    (hf : ContinuousOn f D) (hs : listsFibers D f s)
    (hp : ∀ K ⊆ f '' D, IsCompact K → IsCompact (D ∩ f ⁻¹' K))
    (hc : ∀ g ∈ G, ContinuousOn g (f '' D))
    (ht : ∀ g ∈ F, ∀ c : ℂ, ∀ m : ℕ,
        (fun y => 1 - ∏ i, (1 - (c * g (s i y)) ^ m)) ∈ G)
    (hD : convexFor D F) : convexFor (f '' D) G := by
  intro K hK ck
  have ch := hD _ inter_subset_left (hp K hK ck)
  have sub : hull D F (D ∩ f ⁻¹' K) ⊆ D := fun _ h => h.1
  apply compactHull hc (ch.image_of_continuousOn (hf.mono sub)) (image_mono sub)
  rintro y hy
  obtain ⟨x, hx, rfl⟩ := hy.1
  refine ⟨x, ⟨hx, ?_⟩, rfl⟩
  intro g hg r hr
  by_cases he : K = ∅
  · have bad := hy.2 _ (ht g hg 0 1) (-1) (by simp [he])
    exact False.elim ((not_le_of_gt (lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0)
      (norm_nonneg _))) bad)
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr he
  obtain ⟨w, hw, rfl⟩ := hK hz
  have r0 := (norm_nonneg _).trans (hr w ⟨hw, hz⟩)
  by_contra! h
  have gx := r0.trans_lt h
  -- 归一化后取高次幂，使紧集上所有分支的值同时趋于零。
  let P : Space d → ℂ := fun u => 1 - ∏ i, (1 - u i)
  have cp : Continuous P := by unfold P; fun_prop
  obtain ⟨ε, hε, hsmall⟩ := Metric.continuousAt_iff.mp (cp.continuousAt (x := 0))
    (1/2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε ((div_lt_one gx).mpr h)
  have bound := hy.2 _ (ht g hg (g x)⁻¹ m) (1/2) (by
    intro a ha
    let u : Space d := fun i => ((g x)⁻¹ * g (s i a)) ^ m
    have hu : ‖u‖ < ε := by
      apply (pi_norm_lt_iff hε).mpr
      intro i
      have hi := (hs a (hK ha) _).mpr ⟨i, rfl⟩
      have hb := hr (s i a) ⟨hi.1, show f (s i a) ∈ K from hi.2.symm ▸ ha⟩
      dsimp [u]
      rw [norm_pow, norm_mul, norm_inv, inv_mul_eq_div]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hb gx.le) m) hm
    have hh := hsmall (x := u) (by simpa using hu)
    have p0 : P 0 = 0 := by simp [P]
    rw [p0, dist_zero_right] at hh
    exact hh.le)
  obtain ⟨i, hi⟩ := (hs (f x) hy.1 x).mp ⟨hx, rfl⟩
  -- 在待分离的点上，乘积中至少有一个因子为零。
  have zero : ∏ j, (1 - ((g x)⁻¹ * g (s j (f x))) ^ m) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, inv_mul_cancel₀ (norm_pos_iff.mp gx), one_pow, sub_self]
  rw [zero, sub_zero, norm_one] at bound
  norm_num at bound

private theorem diffProd {U : Set (Space n)} {a : Fin d → Space n → ℂ}
    (ha : ∀ i, DifferentiableOn ℂ (a i) U) :
    DifferentiableOn ℂ (fun z => ∏ i, a i z) U := by
  generalize (Finset.univ : Finset (Fin d)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ha i).mul ih

private theorem preserve (n d : ℕ) (D : Set (Space n)) (f : Space n → Space n)
    (hd : holDomain D) (hf : finiteCover D f d) : holDomain (f '' D) := by
  obtain ⟨df, s, hs, loc⟩ := hf
  have op : IsOpen (f '' D) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U, hu, hU, _⟩ := (loc y hy).2
    exact mem_of_superset hu hU
  refine ⟨op, hd.2.1.image f df.continuousOn, ?_⟩
  refine transfer n d D f s {g | DifferentiableOn ℂ g D} _ df.continuousOn hs ?_
    (fun g hg => DifferentiableOn.continuousOn hg) ?_ hd.2.2
  · intro K hk ck
    -- 用有限个紧邻域上的局部逆分支覆盖整个原像。
    have localLift : ∀ y ∈ K, ∃ V ∈ 𝓝 y, IsCompact (D ∩ f ⁻¹' (V ∩ K)) := by
      intro y hy
      obtain ⟨U, hu, hU, b, db, hb⟩ := (loc y (hk hy)).2
      obtain ⟨V, cv, vy, vu⟩ := exists_compact_subset isOpen_interior
        (mem_interior_iff_mem_nhds.mpr hu)
      have sub := vu.trans interior_subset
      refine ⟨V, mem_interior_iff_mem_nhds.mp vy, ?_⟩
      have eq : D ∩ f ⁻¹' (V ∩ K) = ⋃ i, b i '' (V ∩ K) := by
        ext x
        constructor
        · rintro ⟨hx, hfx⟩
          obtain ⟨σ, hσ⟩ := hb (f x) (sub hfx.1)
          obtain ⟨i, hi⟩ := (hs (f x) (hU (sub hfx.1)) x).mp ⟨hx, rfl⟩
          exact mem_iUnion.mpr ⟨σ.symm i, f x, hfx, by rw [hσ, σ.apply_symm_apply, hi]⟩
        · intro hx
          obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
          obtain ⟨σ, hσ⟩ := hb z (sub hz.1)
          have hi := (hs z (hk hz.2) (b i z)).mpr ⟨σ i, (hσ i).symm⟩
          exact ⟨hi.1, show f (b i z) ∈ V ∩ K from hi.2.symm ▸ hz⟩
      rw [eq]
      exact isCompact_iUnion fun i => (cv.inter_right ck.isClosed).image_of_continuousOn
        ((db i).continuousOn.mono (inter_subset_left.trans sub))
    choose V hv cv using localLift
    obtain ⟨t, ht⟩ := ck.elim_nhds_subcover' V hv
    have eq : D ∩ f ⁻¹' K = ⋃ i ∈ t, D ∩ f ⁻¹' (V i.val i.property ∩ K) := by
      ext x
      constructor
      · rintro ⟨hx, hfx⟩
        obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (ht hfx)
        exact mem_iUnion₂.mpr ⟨i, hi, hx, h, hfx⟩
      · intro hx
        obtain ⟨i, _, h⟩ := mem_iUnion₂.mp hx
        exact ⟨h.1, h.2.2⟩
    rw [eq]
    exact t.isCompact_biUnion fun i _ => cv i.val i.property
  · intro g hg c m y hy
    obtain ⟨U, hu, hU, b, db, hb⟩ := (loc y hy).2
    have dg : DifferentiableOn ℂ g D := hg
    have dl : DifferentiableOn ℂ (fun z => 1 - ∏ i, (1 - (c * g (b i z)) ^ m)) U := by
      refine (differentiableOn_const (1 : ℂ)).sub (g := fun z => ∏ i, (1 - (c * g (b i z)) ^ m)) ?_
      apply diffProd (a := fun i z => 1 - (c * g (b i z)) ^ m)
      intro i
      have maps : MapsTo (b i) U D := by
        intro z hz
        obtain ⟨σ, hσ⟩ := hb z hz
        exact ((hs z (hU hz) _).mpr ⟨σ i, (hσ i).symm⟩).1
      exact (differentiableOn_const (1 : ℂ)).sub (((differentiableOn_const c).mul
        (dg.comp (db i) maps)).pow m)
    apply DifferentiableAt.differentiableWithinAt
    apply (dl.differentiableAt hu).congr_of_eventuallyEq
    filter_upwards [hu] with z hz
    obtain ⟨σ, hσ⟩ := hb z hz
    simp only [hσ]
    rw [Equiv.prod_comp σ (fun i => 1 - (c * g (s i z)) ^ m)]

private theorem rootSq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  unfold Complex.sqrt
  rw [← Complex.cpow_mul_nat]
  norm_num

private def cyl : Set (Space 2) := {x | x 0 ≠ 0}

private theorem cylOpen : IsOpen cyl :=
  isOpen_ne_fun (continuous_apply 0) continuous_const

private theorem cylHol : holDomain cyl := by
  refine ⟨cylOpen, ?_, ?_⟩
  · have eq : cyl = univ.pi (fun i : Fin 2 => if i = 0 then ({0}ᶜ : Set ℂ) else univ) := by
      ext x
      simp [cyl, Set.mem_pi]
    rw [eq, isConnected_univ_pi]
    intro i
    split
    · exact isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) _
    · exact isConnected_univ
  intro K hk ck
  obtain ⟨R, hr⟩ := ck.exists_bound_of_continuousOn (continuousOn_id)
  have dg : DifferentiableOn ℂ (fun x : Space 2 => (x 0)⁻¹) cyl :=
    (differentiable_apply (𝕜 := ℂ) 0).differentiableOn.inv (fun _ hx => hx)
  obtain ⟨M, hm⟩ := ck.exists_bound_of_continuousOn (dg.continuousOn.mono hk)
  have cl : IsClosed {x : Space 2 | 1 ≤ M * ‖x 0‖} :=
    isClosed_le continuous_const (continuous_const.mul (continuous_apply 0).norm)
  apply compactHull (fun g hg => DifferentiableOn.continuousOn hg)
    ((isCompact_closedBall (0 : Space 2) (max R 0)).inter_right cl)
  · rintro x ⟨_, hx⟩
    change x 0 ≠ 0
    intro h
    change 1 ≤ M * ‖x 0‖ at hx
    norm_num [h] at hx
  · intro x hx
    constructor
    · rw [mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).mpr
      intro i
      exact (hx.2 _ (differentiable_apply (𝕜 := ℂ) i).differentiableOn R
        (fun w hw => (norm_le_pi_norm w i).trans (hr w hw))).trans (le_max_left R 0)
    · have hi := hx.2 _ dg M hm
      rw [norm_inv] at hi
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (show x 0 ≠ 0 from hx.1))).mp hi

private def squareMap (x : Space 2) : Space 2 := ![x 0 ^ 2, x 1]
private def sheets (r : Space 2 → ℂ) (i : Fin 2) (z : Space 2) : Space 2 :=
  ![if i = 0 then r z else -r z, z 1]
private def root (z : Space 2) := Complex.sqrt (z 0)

private theorem sqImage : squareMap '' cyl = cyl := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact pow_ne_zero 2 (show x 0 ≠ 0 from hx)
  · intro hy
    refine ⟨![root y, y 1], ?_, ?_⟩
    · change Complex.sqrt (y 0) ≠ 0
      intro h
      apply hy
      rw [← rootSq (y 0), h]
      norm_num
    · funext i
      fin_cases i <;> simp [squareMap, root, rootSq]

private theorem sqList : listsFibers cyl squareMap (sheets root) := by
  rw [listsFibers, sqImage]
  intro y hy x
  have h : root y ^ 2 = y 0 := rootSq _
  constructor
  · rintro ⟨_, rfl⟩
    change root (squareMap x) ^ 2 = x 0 ^ 2 at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
    · exact ⟨0, by funext i; fin_cases i <;> simp [sheets, he]; rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> simp [sheets, he]; rfl⟩
  · rintro ⟨i, rfl⟩
    have ne : root y ≠ 0 := fun e => hy (by rw [← h, e]; norm_num)
    constructor
    · fin_cases i <;> simp [cyl, sheets, ne]
    · funext j
      fin_cases i <;> fin_cases j <;> simp [squareMap, sheets, h]

private theorem sqCover : finiteCover cyl squareMap 2 := by
  refine ⟨?_, sheets root, sqList, ?_⟩
  · apply differentiableOn_pi.mpr
    intro i
    fin_cases i
    · exact ((differentiable_apply (𝕜 := ℂ) (0 : Fin 2)).pow 2).differentiableOn
    · exact (differentiable_apply (𝕜 := ℂ) (1 : Fin 2)).differentiableOn
  rw [sqImage]
  intro y hy
  have yn : y 0 ≠ 0 := hy
  have rn : root y ≠ 0 := by
    intro h
    apply yn
    have e : root y ^ 2 = y 0 := rootSq _
    rw [← e, h]
    norm_num
  constructor
  · intro i j he
    have h := congrFun he 0
    fin_cases i <;> fin_cases j <;> simp [sheets] at h ⊢
    all_goals exfalso; apply rn; first | linear_combination h / 2 | linear_combination -h / 2
  -- 把中心移到 1 附近以选取局部全纯平方根。
  let q : Space 2 → ℂ := fun z => z 0 * (y 0)⁻¹
  let U := cyl ∩ q ⁻¹' Complex.slitPlane
  have dq : Differentiable ℂ q :=
    (differentiable_apply (𝕜 := ℂ) 0).mul (differentiable_const _)
  have hu : U ∈ 𝓝 y := by
    apply (cylOpen.inter (Complex.isOpen_slitPlane.preimage dq.continuous)).mem_nhds
    exact ⟨hy, show q y ∈ Complex.slitPlane by
      simp [q, yn]⟩
  let r := fun z => root y * Complex.sqrt (q z)
  refine ⟨U, hu, inter_subset_left, sheets r, ?_, ?_⟩
  · have dr : DifferentiableOn ℂ r U :=
      (differentiableOn_const (root y)).mul
        (Complex.differentiableOn_sqrt.comp dq.differentiableOn (fun _ hz => hz.2))
    intro i
    apply differentiableOn_pi.mpr
    intro j
    fin_cases j
    · change DifferentiableOn ℂ (fun z => if i = 0 then r z else -r z) U
      by_cases hi : i = 0
      · simpa [hi] using dr
      · simpa [hi] using dr.neg
    · exact (differentiable_apply (𝕜 := ℂ) (1 : Fin 2)).differentiableOn
  · intro z _
    have e : r z ^ 2 = root z ^ 2 := by
      dsimp [r, root, q]
      rw [mul_pow, rootSq, rootSq, rootSq]
      field_simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
    · exact ⟨Equiv.refl _, fun i => by fin_cases i <;> simp [sheets, h]⟩
    · refine ⟨Equiv.swap 0 1, ?_⟩
      intro i
      fin_cases i <;> simp [sheets, h]

private theorem strictExample : ¬ InjOn squareMap cyl := by
  intro h
  have e := h (show (![1, 0] : Space 2) ∈ cyl by simp [cyl])
    (show (![-1, 0] : Space 2) ∈ cyl by simp [cyl]) (by simp [squareMap])
  have := congrFun e 0
  norm_num at this

end
end OMA.S_mo_287681_c2

open OMA.S_mo_287681_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_287681_c2.main := by
  refine ⟨preserve, ⟨cyl, squareMap, ?_, cylHol, sqCover, strictExample,
    preserve 2 2 cyl squareMap cylHol sqCover⟩, transfer⟩
  intro h
  have hz : (0 : Space 2) ∈ cyl := h.symm ▸ Set.mem_univ _
  exact hz rfl
