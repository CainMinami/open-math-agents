import OMAStatements.S_mo_349626_c2
open OMA.S_mo_349626_c2 Set Topology Metric Filter
noncomputable section
namespace Counter
def d (x : ℝ) := infDist x (range ((↑) : ℤ → ℝ))
lemma dc : Continuous d := continuous_infDist_pt _
lemma dn (x : ℝ) : 0 ≤ d x := infDist_nonneg
def S : Set Plane := {p | 0 ≤ p.2 ∧ 0 < p.2 + d p.1}

lemma surf : Surface S := by
  intro x U hU
  obtain ⟨a,ha,haU⟩ := Metric.mem_nhds_iff.mp hU
  have ho : IsOpen {p : Plane | 0 < p.2 + d p.1} :=
    isOpen_lt continuous_const (continuous_snd.add (dc.comp continuous_fst))
  obtain ⟨b,hb,hbS⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (show x.val ∈ _ from x.property.2))
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have sub : box x.val r ⊆ S :=
    fun p hp => ⟨hp.2,hbS (lt_of_lt_of_le hp.1 (min_le_right a b) : dist p x.val < b)⟩
  let f : ↥(box x.val r) → ↥S := fun p => ⟨p.val, sub p.property⟩
  refine ⟨x.val,r,f,hr,x.property.1,?_,⟨⟨mem_ball_self hr,x.property.1⟩,rfl⟩,?_,?_⟩
  · exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  · apply mem_of_superset (ball_mem_nhds x hr)
    intro y hy
    exact ⟨⟨y.val,hy,y.property.1⟩,rfl⟩
  · rintro _ ⟨y,rfl⟩
    exact haU (show dist y.val x.val < a from lt_of_lt_of_le y.property.1 (min_le_left a b))

def A (n : ℕ) : ℝ := n + 2
lemma big (n : ℕ) : 1 < A n := by unfold A; linarith [(Nat.cast_nonneg (α := ℝ) n)]
lemma pos (n : ℕ) : 0 < A n := by linarith [big n]
def L (n : ℕ) (x : ℝ) := max 0 (1 / A n - d x)
lemma low (n : ℕ) (x : ℝ) : L n x < A n := by
  have h : 1 / A n < 1 := (div_lt_iff₀ (pos n)).mpr (by linarith [big n])
  exact max_lt (pos n) (by linarith [dn x,big n])
def stage (n : ℕ) : Set ↥S :=
  {p | |p.val.1| ≤ A n ∧ p.val.2 ≤ A n ∧ 1 / A n ≤ p.val.2 + d p.val.1}

lemma stages (n : ℕ) : ∃ e : Disk → ↥S, IsEmbedding e ∧ range e = stage n := by
  let X : Disk → ℝ := fun p => 2 * A n * p.val.1 - A n
  let Y : Disk → ℝ := fun p => L n (X p) + (A n - L n (X p)) * p.val.2
  have hA := pos n
  have hx (p : Disk) : |X p| ≤ A n := by
    unfold X
    rw [abs_le]
    constructor <;> nlinarith [p.property.1.1,p.property.1.2]
  have hy (p : Disk) : L n (X p) ≤ Y p ∧ Y p ≤ A n := by
    unfold Y
    constructor <;> nlinarith [low n (X p),p.property.2.1,p.property.2.2]
  have hl (p : Disk) := max_le_iff.mp (show max 0 (1 / A n - d (X p)) ≤ Y p from (hy p).1)
  let e : Disk → ↥S := fun p => ⟨(X p,Y p), (hl p).1, by
    change 0 < Y p + d (X p)
    linarith [(hl p).2,one_div_pos.mpr hA]⟩
  refine ⟨e,?_,?_⟩
  · have : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
    have cx : Continuous X := by unfold X; fun_prop
    have cl : Continuous (fun p => L n (X p)) :=
      continuous_const.max (continuous_const.sub (dc.comp cx))
    have cy : Continuous Y := by unfold Y; fun_prop
    apply Continuous.isClosedEmbedding (f := e) ((cx.prodMk cy).subtype_mk _) _ |>.isEmbedding
    intro p q he
    have h : (X p,Y p) = (X q,Y q) := congrArg Subtype.val he
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    apply Subtype.ext
    apply Prod.ext
    · apply mul_left_cancel₀ (show 2 * A n ≠ 0 by positivity)
      exact sub_left_inj.mp h1
    · unfold Y at h2
      rw [h1] at h2
      exact mul_left_cancel₀ (sub_ne_zero.mpr (low n (X q)).ne') (add_left_cancel h2)
  · ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨hx q,(hy q).2,show 1 / A n ≤ Y q + d (X q) by linarith [(hl q).2]⟩
    · rintro ⟨h1,h2,h3⟩
      rw [abs_le] at h1
      have hp : L n p.val.1 ≤ p.val.2 := max_le p.property.1 (by linarith)
      have hd := sub_pos.mpr (low n p.val.1)
      let q : Disk := ⟨((p.val.1 + A n) / (2 * A n),
          (p.val.2 - L n p.val.1) / (A n - L n p.val.1)),
        ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity : 0 < 2 * A n)).mpr (by linarith)⟩,
        ⟨div_nonneg (by linarith) hd.le, (div_le_iff₀ hd).mpr (by linarith)⟩⟩
      have eq : X q = p.val.1 := by
        change 2 * A n * ((p.val.1 + A n) / (2 * A n)) - A n = _
        rw [mul_div_cancel₀ _ (by positivity : 2 * A n ≠ 0)]
        ring
      refine ⟨q,Subtype.ext (Prod.ext eq ?_)⟩
      change Y q = p.val.2
      unfold Y
      rw [eq]
      change L n p.val.1 + (A n - L n p.val.1) *
        ((p.val.2 - L n p.val.1) / (A n - L n p.val.1)) = _
      rw [mul_div_cancel₀ _ hd.ne']
      ring

lemma cover (p : ↥S) : ∃ n, stage n ∈ 𝓝 p := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max |p.val.1| (max p.val.2 (1 / (p.val.2 + d p.val.1))))
  have h := lt_of_lt_of_le hn (show (n : ℝ) ≤ A n by unfold A; linarith)
  rw [max_lt_iff,max_lt_iff] at h
  have h3 : 1 / A n < p.val.2 + d p.val.1 := by
    rw [div_lt_iff₀ (pos n), mul_comm]
    exact (div_lt_iff₀ p.property.2).mp h.2.2
  have cx : Continuous (fun q : ↥S => q.val.1) := continuous_subtype_val.fst
  have cy : Continuous (fun q : ↥S => q.val.2) := continuous_subtype_val.snd
  refine ⟨n,?_⟩
  filter_upwards [(isOpen_lt cx.abs (continuous_const (y := A n))).mem_nhds h.1,
    (isOpen_lt cy (continuous_const (y := A n))).mem_nhds h.2.1,
    (isOpen_lt (continuous_const (y := 1 / A n)) (cy.add (dc.comp cx))).mem_nhds h3]
    with q hq hq' hq''
  exact ⟨le_of_lt hq,le_of_lt hq',le_of_lt hq''⟩

lemma system : ∃ e : ℕ → Disk → ↥S, (∀ n, IsEmbedding (e n)) ∧
    Monotone (fun n => range (e n)) ∧ (⋃ n, range (e n)) = univ ∧
    ∀ U : Set ↥S, IsOpen U ↔ ∀ n, IsOpen (e n ⁻¹' U) := by
  choose e he hr using stages
  refine ⟨e,he,?_,?_,?_⟩
  · intro n m h
    dsimp
    rw [hr,hr]
    have hm : A n ≤ A m := by unfold A; gcongr
    exact fun p hp => ⟨hp.1.trans hm,hp.2.1.trans hm,
      (one_div_le_one_div_of_le (pos n) hm).trans hp.2.2⟩
  · apply eq_univ_of_forall
    intro p
    obtain ⟨n,hn⟩ := cover p
    exact mem_iUnion.mpr ⟨n,by rw [hr]; exact mem_of_mem_nhds hn⟩
  · intro U
    refine ⟨fun h n => h.preimage (he n).continuous,fun h => isOpen_iff_mem_nhds.mpr ?_⟩
    intro p hp
    obtain ⟨n,hn⟩ := cover p
    rw [← hr] at hn
    obtain ⟨q,rfl⟩ := mem_of_mem_nhds hn
    rw [← nhdsWithin_eq_nhds.mpr hn,← (he n).map_nhds_eq]
    exact (h n).mem_nhds (show q ∈ e n ⁻¹' U from hp)

lemma punct (p : Plane) (r : ℝ) (hr : 0 < r) (hp : 0 ≤ p.2) :
    IsPreconnected (box p r \ {p}) := by
  let X := Ioo (p.1-r) (p.1+r)
  let Y := Ioo (p.2-r) (p.2+r) ∩ Ici (0:ℝ)
  let T := X ×ˢ (Y ∩ Ioi p.2)
  let Lf := (X ∩ Iio p.1) ×ˢ Y
  let R := (X ∩ Ioi p.1) ×ˢ Y
  let B := X ×ˢ (Y ∩ Iio p.2)
  have hbox : box p r = X ×ˢ Y := by
    ext q
    simp only [box,mem_inter_iff,mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,
      abs_lt,mem_ofPred_eq,X,Y,mem_prod,mem_Ioo,mem_Ici]
    constructor
    · rintro ⟨⟨⟨_,_⟩,⟨_,_⟩⟩,_⟩
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by assumption⟩
    · rintro ⟨⟨_,_⟩,⟨_,_⟩,_⟩
      exact ⟨⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,by assumption⟩
  have eq : box p r \ {p} = T ∪ Lf ∪ R ∪ B := by
    rw [hbox]
    ext q
    simp only [Set.mem_sdiff,mem_singleton_iff,Prod.ext_iff,T,Lf,R,B,mem_union,mem_prod,
      mem_inter_iff,mem_Ioi,mem_Iio]
    rcases lt_trichotomy q.1 p.1 with h|h|h <;>
      rcases lt_trichotomy q.2 p.2 with k|k|k <;> grind
  rw [eq]
  have l : p.1-r/2 ∈ X ∩ Iio p.1 := ⟨⟨by linarith,by linarith⟩,by simp only [mem_Iio]; linarith⟩
  have u : p.1+r/2 ∈ X ∩ Ioi p.1 := ⟨⟨by linarith,by linarith⟩,by simp only [mem_Ioi]; linarith⟩
  have t : p.2+r/2 ∈ Y ∩ Ioi p.2 :=
    ⟨⟨⟨by linarith,by linarith⟩,by rw [mem_Ici]; linarith⟩,by simp only [mem_Ioi]; linarith⟩
  have hT : IsPreconnected T := (show X.OrdConnected by unfold X; infer_instance).isPreconnected.prod
    (show (Y ∩ Ioi p.2).OrdConnected by unfold Y; infer_instance).isPreconnected
  have hy : IsPreconnected Y := (show Y.OrdConnected by unfold Y; infer_instance).isPreconnected
  have hl : IsPreconnected Lf :=
    (show (X ∩ Iio p.1).OrdConnected by unfold X; infer_instance).isPreconnected.prod hy
  have hu : IsPreconnected R :=
    (show (X ∩ Ioi p.1).OrdConnected by unfold X; infer_instance).isPreconnected.prod hy
  have h1 := IsPreconnected.union' (s := T) (t := Lf) ⟨(p.1-r/2,p.2+r/2),⟨l.1,t⟩,l,t.1⟩ hT hl
  have h2 := IsPreconnected.union' (s := T ∪ Lf) (t := R) ⟨(p.1+r/2,p.2+r/2),Or.inl ⟨u.1,t⟩,u,t.1⟩ h1 hu
  rcases B.eq_empty_or_nonempty with h|⟨b,hb⟩
  · rwa [h,union_empty]
  exact IsPreconnected.union' (s := T ∪ Lf ∪ R) (t := B) ⟨(p.1-r/2,b.2),Or.inl (Or.inr ⟨l,hb.2.1⟩),l.1,hb.2⟩ h2
    (isPreconnected_Ioo.prod
      (show (Y ∩ Iio p.2).OrdConnected by unfold Y; infer_instance).isPreconnected)

variable {M : Type} [TopologicalSpace M]
lemma hole (s : Surface M) (x : M) (U : Set M) (h : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ {x}) := by
  obtain ⟨p,r,f,hr,hp,hf,⟨k,rfl⟩,hv,hs⟩ := s x U h
  refine ⟨range f,hv,hs,?_⟩
  let W : Set ↥(box p r) := {q | q.val ≠ p}
  have hW : IsPreconnected W := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have eq : Subtype.val '' W = box p r \ {p} := by
      ext q
      exact ⟨by rintro ⟨z,hz,rfl⟩; exact ⟨z.property,hz⟩,fun hq => ⟨⟨q,hq.1⟩,hq.2,rfl⟩⟩
    rw [eq]
    exact punct p r hr hp
  have eq : range f \ {f ⟨p,k⟩} = f '' W := by
    ext y
    constructor
    · rintro ⟨⟨q,rfl⟩,hne⟩
      exact ⟨q,fun hq => hne (congrArg f (Subtype.ext hq)),rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨⟨q,rfl⟩,fun he => hq (congrArg Subtype.val (hf.injective he))⟩
  rw [eq]
  exact hW.image f hf.continuous.continuousOn

def z (n : ℕ) : Plane := (n,0)
lemma missing (n : ℕ) : z n ∉ S := by
  have h : d n = 0 := infDist_zero_of_mem ⟨(n : ℤ),by simp⟩
  simp [S,z,h]

lemma far {m n : ℕ} (h : m ≠ n) : 1 ≤ dist (z m) (z n) := by
  rw [Prod.dist_eq]
  apply le_max_of_le_left
  change 1 ≤ dist (m : ℝ) n
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne h with h|h
  · have hh : (m:ℝ) + 1 ≤ n := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ -((m:ℝ)-n)) (neg_le_abs _)
  · have hh : (n:ℝ) + 1 ≤ m := by exact_mod_cast h
    exact le_trans (by linarith : 1 ≤ (m:ℝ)-n) (le_abs_self _)

def shell (n : ℕ) : Set ↥S := {q | dist q.val (z n) = 1/2}
lemma compact_shell (n : ℕ) : IsCompact (shell n) := by
  apply IsInducing.subtypeVal.isCompact_iff.mpr
  have eq : Subtype.val '' shell n = sphere (z n) (1/2) ∩ {q | 0 ≤ q.2} := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp,p.property.1⟩
    · rintro ⟨hq,h0⟩
      change 0 ≤ q.2 at h0
      change dist q (z n) = 1/2 at hq
      suffices q ∈ S from ⟨⟨q,this⟩,hq,rfl⟩
      refine ⟨h0,?_⟩
      by_contra! hh
      have hy : q.2 = 0 := by linarith [dn q.1]
      have hd : d q.1 = 0 := by linarith [dn q.1]
      obtain ⟨i,hi⟩ := (Real.isClosed_range_intCast.mem_iff_infDist_zero
        (range_nonempty _)).mpr hd
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
      change max |q.1 - (n:ℝ)| |q.2 - 0| = 1/2 at hq
      rw [← hi,hy,sub_zero,abs_zero,max_eq_left (abs_nonneg _)] at hq
      have hh' : 2 * |i - (n:ℤ)| = (1:ℤ) := by
        norm_cast
        exact_mod_cast (show 2 * |(i:ℝ) - n| = (1:ℝ) by linarith)
      omega
  rw [eq]
  exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_snd)

variable [T2Space M] [CompactSpace M] [FirstCountableTopology M]
def nearPoint (n k : ℕ) : ↥S :=
  ⟨(n,1/((k:ℝ)+1)),by
    change 0 ≤ 1/((k:ℝ)+1) ∧ 0 < 1/((k:ℝ)+1) + d n
    exact ⟨by positivity,add_pos_of_pos_of_nonneg (by positivity) (dn _)⟩⟩

lemma cluster (F : Set M) (e : ↥S ≃ₜ ↥(Fᶜ)) (n : ℕ) :
    ∃ x ∈ F, ∀ V ∈ 𝓝 x, ∃ q : ↥S, (e q).val ∈ V ∧ dist q.val (z n) < 1/2 := by
  obtain ⟨x,φ,hφ,hx⟩ := CompactSpace.tendsto_subseq (fun k => (e (nearPoint n k)).val)
  have ht : Tendsto (fun k => (nearPoint n (φ k)).val) atTop (𝓝 (z n)) :=
    (tendsto_const_nhds.prodMk_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).comp hφ.tendsto_atTop
  refine ⟨x,?_,?_⟩
  · by_contra hn
    let y : ↥(Fᶜ) := ⟨x,hn⟩
    have he : Tendsto (fun k => e (nearPoint n (φ k))) atTop (𝓝 y) :=
      tendsto_subtype_rng.mpr hx
    have hc := (continuous_subtype_val.comp e.symm.continuous).continuousAt.tendsto.comp he
    simp only [Function.comp_def,Homeomorph.symm_apply_apply] at hc
    exact missing n ((tendsto_nhds_unique ht hc).symm ▸ (e.symm y).property)
  · intro V hv
    obtain ⟨k,hk,hk'⟩ := ((hx.eventually (eventually_mem_set.mpr hv)).and
      (ht.eventually (eventually_mem_set.mpr (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))))).exists
    exact ⟨nearPoint n (φ k),hk,hk'⟩

lemma obstruction (s : Surface M) (F : Set M) (hF : F.Finite) :
    IsEmpty (↥S ≃ₜ ↥(Fᶜ)) := by
  constructor
  intro e
  choose x hf hx using cluster F e
  have inj : Function.Injective x := by
    intro m n he
    by_contra hne
    let K := (fun q => (e q).val) '' shell m
    have hk : IsClosed K := ((compact_shell m).image
      (continuous_subtype_val.comp e.continuous)).isClosed
    have hnot : x m ∉ K := by
      rintro ⟨q,_,hq⟩
      exact (e q).property ((show (e q).val = x m from hq).symm ▸ hf m)
    have hf' : IsClosed (F \ {x m}) := (hF.sdiff).isClosed
    obtain ⟨V,hV,hs,hc⟩ := hole s (x m) (Kᶜ ∩ (F \ {x m})ᶜ)
      (inter_mem (hk.isOpen_compl.mem_nhds hnot)
        (hf'.isOpen_compl.mem_nhds (fun h => h.2 rfl)))
    let W : Set ↥(Fᶜ) := Subtype.val ⁻¹' (V \ {x m})
    have hw : IsPreconnected W := by
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      have eq : Subtype.val '' W = V \ {x m} := by
        ext y
        constructor
        · rintro ⟨q,hq,rfl⟩
          exact hq
        · intro hy
          exact ⟨⟨y,fun hyf => (hs hy.1).2 ⟨hyf,hy.2⟩⟩,hy,rfl⟩
      rwa [eq]
    obtain ⟨a,ha,da⟩ := hx m V hV
    obtain ⟨b,hb,db⟩ := hx n V (he ▸ hV)
    have mem (q : ↥S) (hq : (e q).val ∈ V) : e q ∈ W :=
      ⟨hq,fun hh => (e q).property ((show (e q).val = x m from hh).symm ▸ hf m)⟩
    have db' : 1/2 ≤ dist b.val (z m) := by
      linarith [far hne,dist_triangle (z m) b.val (z n),dist_comm (z m) b.val]
    let f : ↥(Fᶜ) → ℝ := fun q => dist (e.symm q).val (z m)
    have cf : Continuous f :=
      (continuous_subtype_val.comp e.symm.continuous).dist continuous_const
    have hmid : (1:ℝ)/2 ∈ Icc (f (e a)) (f (e b)) := by
      simp only [f,Homeomorph.symm_apply_apply]
      exact ⟨da.le,db'⟩
    obtain ⟨q,hq,hval⟩ := hw.intermediate_value (mem a ha) (mem b hb) cf.continuousOn hmid
    exact (hs hq.1).1 ⟨e.symm q,hval,by simp⟩
  exact (Set.infinite_range_of_injective inj) (hF.subset (range_subset_iff.mpr hf))

end Counter

theorem OMA.solution : type_of% @OMA.S_mo_349626_c2.main := by
  exact ⟨Counter.S,Counter.surf,Counter.system,fun _ _ _ _ _ => Counter.obstruction⟩
