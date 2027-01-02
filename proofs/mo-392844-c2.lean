import OMAStatements.S_mo_392844_c2

open OMA.S_mo_392844_c2
open scoped Topology

namespace ProfiniteProof

noncomputable section

variable {R : Type} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
  {M P : PF R} {I : Type}

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] in
lemma separated (x : M) (hx : ∀ U : OpenAddSubgroup M, x ∈ U) : x = 0 := by
  by_contra h
  obtain ⟨W, hW, hs⟩ := ((nhds_basis_clopen (0 : M)).mem_iff' _).mp
    (isOpen_compl_singleton.mem_nhds (show (0 : M) ∈ ({x} : Set M)ᶜ from Ne.symm h))
  obtain ⟨U, hU⟩ := IsTopologicalAddGroup.exist_openAddSubgroup_sub_clopen_nhds_of_zero
    hW.2 hW.1
  exact hs (hU (hx U)) rfl

def core (U : OpenAddSubgroup M) : Submodule R M where
  carrier := {x | ∀ r : R, r • x ∈ U}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy r
    rw [smul_add]
    exact U.add_mem (hx r) (hy r)
  smul_mem' := by
    intro a x hx r
    rw [← mul_smul]
    exact hx _

omit [IsTopologicalRing R] [T2Space R] [TotallyDisconnectedSpace R] in
lemma coreOpen (U : OpenAddSubgroup M) : IsOpen (core U : Set M) := by
  have ho : IsOpen {z : R × M | z.1 • z.2 ∈ U} :=
    U.isOpen.preimage (continuous_fst.smul continuous_snd)
  obtain ⟨A, B, _, hb, ha, hz, hs⟩ := generalized_tube_lemma
    (isCompact_univ (X := R)) (isCompact_singleton (x := (0 : M))) ho
    (by rintro ⟨r, x⟩ ⟨_, hx⟩; change x = 0 at hx; simp [hx])
  apply (core U).toAddSubgroup.isOpen_of_mem_nhds (g := (0 : M))
  exact Filter.mem_of_superset (hb.mem_nhds (hz rfl))
    (fun x h r => hs (a := (r, x)) ⟨ha trivial, h⟩)

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] in
lemma coreClosed (U : OpenAddSubgroup M) : IsClosed (core U : Set M) := by
  change IsClosed {x : M | ∀ r : R, r • x ∈ U}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun r => U.isClosed.preimage (continuous_const.smul continuous_id)

def comb {J : Type} [Fintype J] (l : J → P →L[R] R) (v : J → M) : P →L[R] M :=
  ∑ j, (l j).smulRight (v j)

omit [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] in
lemma comb_apply {J : Type} [Fintype J] (l : J → P →L[R] R) (v : J → M) (x : P) :
    comb l v x = ∑ j, (l j x) • v j := by
  rw [comb, sum_apply]
  rfl

def coord (A : Set I) : free R I →L[R] R :=
  { toFun := fun x => (x : hull R I).val A
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    cont := (continuous_apply A).comp continuous_subtype_val }

/- 对任意指定的生成元像，按有限商的纤维分块。 -/
lemma approx (f : I → M) (U : OpenAddSubgroup M) :
    ∃ (J : Type) (_ : Fintype J) (l : J → free R I →L[R] R) (v : J → M),
      ∀ i, f i - comb l v (gen R i) ∈ core U := by
  classical
  let K := (core U).toAddSubgroup
  let J := M ⧸ K
  let : Finite J := K.quotient_finite_of_isOpen (coreOpen U)
  let : Fintype J := Fintype.ofFinite _
  let q : M →+ J := QuotientAddGroup.mk' K
  obtain ⟨v, hv⟩ := (QuotientAddGroup.mk'_surjective K).hasRightInverse
  let l : J → free R I →L[R] R := fun j => coord {i | q (f i) = j}
  refine ⟨J, inferInstance, l, v, fun i => ?_⟩
  have he : comb l v (gen R i) = v (q (f i)) := by
    rw [comb_apply, Finset.sum_eq_single (q (f i))]
    · change mass R i {i | q (f i) = q (f i)} • _ = _
      simp [mass]
    · intro j _ hj
      change mass R i {i | q (f i) = j} • _ = _
      simp [mass, Ne.symm hj]
    · simp
  rw [he]
  have hh : -v (q (f i)) + f i ∈ K := QuotientAddGroup.eq.mp (hv (q (f i)))
  rwa [sub_eq_neg_add]

lemma generated (T : Submodule R (free R I)) (hc : IsClosed (T : Set (free R I)))
    (hg : ∀ i, gen R i ∈ T) (x : free R I) : x ∈ T := by
  let a : free R I →L[R] (Set I → R) := (hull R I).subtypeL
  have h : hull R I ≤ T.map a.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨gen R i, hg i, rfl⟩
    · exact (hc.isCompact.image a.continuous).isClosed
  obtain ⟨y, hy, he⟩ := h (show a x ∈ hull R I from (x : hull R I).property)
  have hyx : y = x := Subtype.ext he
  exact hyx ▸ hy

lemma extendUnique {f g : free R I →L[R] M} (h : ∀ i, f (gen R i) = g (gen R i)) :
    f = g := by
  apply ContinuousLinearMap.ext
  intro x
  apply sub_eq_zero.mp
  exact generated (LinearMap.ker (f - g).toLinearMap)
    (isClosed_eq (f - g).continuous continuous_const) (fun i => sub_eq_zero.mpr (h i)) x

/- 在 F × M 内取生成元图像的闭线性包。投影满来自稠密性，
   投影单来自其在每个有限商上都落在一个线性映射的图中。 -/
lemma freeOn (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (I : Type) :
    FreeOn (free R I) (gen R) := by
  intro M f
  let L := (Submodule.span R (Set.range fun i => (gen R i, f i))).topologicalClosure
  have hm (i) : (gen R i, f i) ∈ L :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self i))
  let a := ContinuousLinearMap.fst R (free R I) M
  let b := ContinuousLinearMap.snd R (free R I) M
  let π := a.comp L.subtypeL
  let : CompactSpace L := isCompact_iff_compactSpace.mp
    (Submodule.isClosed_topologicalClosure _).isCompact
  have hs : Function.Surjective π := by
    intro x
    exact generated (LinearMap.range π.toLinearMap)
      (isCompact_range π.continuous).isClosed (fun i => ⟨⟨_, hm i⟩, rfl⟩) x
  have hi : Function.Injective π := by
    apply (LinearMap.ker_eq_bot (f := π.toLinearMap)).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    change a z.val = 0 at hz
    apply Subtype.ext
    apply Prod.ext hz
    change b z.val = 0
    apply separated
    intro U
    obtain ⟨J, inst, l, v, hl⟩ := approx f U
    let t := b - (comb l v).comp a
    have hL : L ≤ (core U).comap t.toLinearMap := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact hl i
      · exact (coreClosed U).preimage t.continuous
    have he : b z.val - comb l v (a z.val) ∈ core U := hL z.property
    rw [hz, map_zero, sub_zero] at he
    simpa using (show (1 : R) • b z.val ∈ U from he 1)
  let e := LinearEquiv.ofBijective π.toLinearMap ⟨hi, hs⟩
  have ce : Continuous e.toEquiv := π.continuous
  let inv : free R I →L[R] L :=
    ⟨e.symm.toLinearMap, ce.homeoOfEquivCompactToT2.symm.continuous⟩
  let g := (b.comp L.subtypeL).comp inv
  have hg (i) : g (gen R i) = f i := by
    have h : inv (gen R i) = ⟨_, hm i⟩ := e.symm_apply_apply ⟨_, hm i⟩
    change b (inv (gen R i)).val = _
    rw [h]
    rfl
  exact ⟨g, hg, fun u hu => extendUnique (fun i => (hu i).trans (hg i).symm)⟩

lemma freeProj (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (I : Type) :
    Projective (free R I) := by
  intro X Y q hq f
  choose u hu using fun i : I => hq (f (gen R i))
  obtain ⟨g, hg, _⟩ := freeOn R I X u
  have he : q.comp g = f := by
    apply extendUnique
    intro i
    change q (g (gen R i)) = _
    rw [hg, hu]
  exact ⟨g, fun x => DFunLike.congr_fun he x⟩

lemma cover (hp : Projective P) :
    ∃ (a : P →L[R] free R P) (b : free R P →L[R] P),
      (∀ i, b (gen R i) = i) ∧ ∀ x, b (a x) = x := by
  obtain ⟨b, hb, _⟩ := freeOn R P P id
  obtain ⟨a, ha⟩ := hp _ _ b (fun x => ⟨gen R x, hb x⟩) (ContinuousLinearMap.id R P)
  exact ⟨a, b, hb, ha⟩

lemma projIff (P : PF R) : Projective P ↔ ∃ I : Type, Retract P (free R I) := by
  constructor
  · intro hp
    obtain ⟨a, b, _, h⟩ := cover hp
    exact ⟨P, a, b, h⟩
  · rintro ⟨I, a, b, hab⟩ X Y q hq f
    obtain ⟨g, hg⟩ := freeProj R I X Y q hq (f.comp b)
    refine ⟨g.comp a, fun x => ?_⟩
    change q (g (a x)) = _
    rw [hg, ContinuousLinearMap.comp_apply, hab]

lemma approxId (hp : Projective P) (U : OpenAddSubgroup P) :
    ∃ (J : Type) (_ : Fintype J) (l : J → P →L[R] R) (v : J → P),
      ∀ x, x - comb l v x ∈ U := by
  obtain ⟨a, b, hb, ha⟩ := cover hp
  obtain ⟨J, inst, l, v, hl⟩ := approx (M := P) id U
  let t := b - comb l v
  have ht (x) : t x ∈ core U := by
    apply generated ((core U).comap t.toLinearMap) ((coreClosed U).preimage t.continuous)
    intro i
    change b (gen R i) - comb l v (gen R i) ∈ core U
    rw [hb]
    exact hl i
  refine ⟨J, inst, fun j => (l j).comp a, v, fun x => ?_⟩
  have hx : (1 : R) • (b (a x) - comb l v (a x)) ∈ U := ht (a x) 1
  rw [one_smul, ha, comb_apply] at hx
  rw [comb_apply]
  exact hx

variable {p : ℕ} [Fact p.Prime] {ε : R →+* ℤ_[p]} {d s : ℕ}
  {C : Resolution R p ε d}

/- 模任意开加法子群，恒等映射可用经有限自由模分解的映射代替。
   对其每个坐标使用正则系数的消失性。 -/
lemma approxBoundary (hp : Projective P)
    (hr : Vanishes C { space := R } s)
    (f : C.Q (s+1) →L[R] P) (hf : ∀ x, f (C.D (s+1) x) = 0)
    (U : OpenAddSubgroup P) :
    ∃ b : C.Q s →L[R] P, ∀ x, f x - b (C.D s x) ∈ U := by
  obtain ⟨J, inst, l, v, hl⟩ := approxId hp U
  choose w hw using fun j => hr ((l j).comp f)
    (fun x => by rw [ContinuousLinearMap.comp_apply, hf, map_zero])
  refine ⟨comb w v, fun x => ?_⟩
  have he : comb w v (C.D s x) = comb l v (f x) := by
    rw [comb_apply, comb_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (fun r : R => r • v j) (hw j x)
  rw [he]
  exact hl _

/- 余边界的原像由有限对偶基上的取值参数化。参数空间紧致，
   每个开加法子群给出一个闭条件，任意两个条件可同时细化。 -/
lemma transfer (hp : Projective P) (hr : Vanishes C { space := R } s) :
    Vanishes C P s := by
  intro f hf
  obtain ⟨k, a, v, hv⟩ := C.dual s
  let l : Fin k → C.Q s →L[R] R := fun i => (ContinuousLinearMap.proj i).comp a
  let T (U : OpenAddSubgroup P) : Set (Fin k → P) :=
    {w | ∀ x, f x - comb l w (C.D s x) ∈ U}
  have hn (U) : (T U).Nonempty := by
    obtain ⟨b, hb⟩ := approxBoundary hp hr f hf U
    refine ⟨fun i => b (v i), fun x => ?_⟩
    have he (y : C.Q s) : comb l (fun i => b (v i)) y = b y := by
      rw [comb_apply]
      change (∑ i, a y i • b (v i)) = b y
      simpa only [map_sum, map_smul] using congrArg b (hv y)
    rw [he]
    exact hb x
  have hc (U) : IsClosed (T U) := by
    unfold T
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    simp only [comb_apply]
    exact U.isClosed.preimage (continuous_const.sub
      (continuous_finsetSum _ fun i _ => continuous_const.smul (continuous_apply i)))
  have hd : Directed (· ⊇ ·) T := by
    intro U V
    exact ⟨U ⊓ V, fun w hw x => (hw x).1, fun w hw x => (hw x).2⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hn (fun U => (hc U).isCompact) hc
  exact ⟨comb l w, fun x => (sub_eq_zero.mp
    (separated _ (fun U => Set.mem_iInter.mp hw U x))).symm⟩

end
end ProfiniteProof

theorem OMA.solution : type_of% @OMA.S_mo_392844_c2.main := by
  intro p _ G _ _ _ _ _ _ _ R _ _ _ _ _ _ _ _ ι _
  refine ⟨fun I => ⟨ProfiniteProof.freeOn R I, ProfiniteProof.freeProj R I⟩,
    ProfiniteProof.projIff, ?_⟩
  intro ε _ _ d C reg _ hr P hp s hs
  exact ProfiniteProof.transfer hp (hr s hs)
