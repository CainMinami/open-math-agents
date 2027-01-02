import OMAStatements.S_mo_105715_c2

/-!
连通域构造借鉴 Waterman 与 Bergman 的 Connected fields of arbitrary characteristic
（1966，https://doi.org/10.1215/kjm/1250524535）中用实参数标记不定元的想法。
这里给分式域赋予商拓扑，并用紧集穷竭证明商映射的乘积性质。
-/
open Filter Topology Set Function
open OMA.S_mo_105715_c2
noncomputable section
namespace FlatField

lemma frob (K : Type) [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] : HasFlatMap K := by
  refine ⟨fun z => z ^ p, ⟨0, 1, by simp [hp.out.ne_zero]⟩, fun x => ?_⟩
  have ht : Tendsto (fun y : K => (y - x) ^ (p - 1)) (𝓝[≠] x) (𝓝 0) := by
    have h := ((continuous_id.sub (continuous_const (y := x))).pow (p - 1)).continuousWithinAt
      (x := x) (s := {x}ᶜ)
    simpa [ContinuousWithinAt, Nat.sub_ne_zero_of_lt hp.out.one_lt] using! h
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change y ≠ x at hy
  rw [← sub_pow_char, eq_div_iff (sub_ne_zero.mpr hy), ← pow_succ,
    Nat.sub_add_cancel hp.out.one_lt.le]

lemma necessary (K : Type) [Field K] [TopologicalSpace K] [T2Space K]
    [IsTopologicalDivisionRing K] (h : ¬ HasFlatMap K) : ConnectedSpace K ∧ CharZero K := by
  classical
  constructor
  · refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs => ?_⟩
    by_contra! bad
    obtain ⟨a, ha⟩ := bad.1
    obtain ⟨b, hb⟩ := nonempty_compl.mpr bad.2
    change b ∉ s at hb
    apply h
    refine ⟨fun z => if z ∈ s then 1 else 0, ⟨a, b, by simp [ha, hb]⟩, fun x => ?_⟩
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ s
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.isOpen.mem_nhds hx)] with y hy
      simp [hx, hy]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.isClosed.isOpen_compl.mem_nhds hx)] with y hy
      simp [hx, show y ∉ s from hy]
  · rcases CharP.exists' K with hz | ⟨p, hp, hc⟩
    · exact hz
    · exact (h (frob K p)).elim

section Quotient
variable {A B : Type} [TopologicalSpace A] [LocallyCompactSpace A]
  [SigmaCompactSpace A] [TopologicalSpace B] {q : A → B}

/-- 逐步覆盖每个紧集中的纤维部分，在商空间的乘积中构造开矩形邻域。 -/
lemma square (hq : IsQuotientMap q)
    (hr : IsClosed {z : A × A | q z.1 = q z.2}) :
    IsQuotientMap (Prod.map q q) := by
  refine ⟨isCoinducing_iff.mpr (fun W => ⟨fun hw => ?_,
    fun h => h.preimage (hq.continuous.prodMap hq.continuous)⟩),
    hq.surjective.prodMap hq.surjective⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x, y⟩ hxy
  obtain ⟨a, rfl⟩ := hq.surjective x
  obtain ⟨b, rfl⟩ := hq.surjective y
  let R := {r : Set A × Set A // IsCompact r.1 ∧ IsCompact r.2 ∧
    ∀ u ∈ r.1, ∀ v ∈ r.2, (q u, q v) ∈ W}
  let base : R := ⟨({a}, {b}), isCompact_singleton, isCompact_singleton, by
    simp only [mem_singleton_iff, forall_eq]; exact hxy⟩
  let enlarge (n : ℕ) (s : Set A) := s ∪ (compactCovering A n ∩ q ⁻¹' (q '' s))
  have ec (n : ℕ) (s : Set A) (hs : IsCompact s) : IsCompact (enlarge n s) := by
    apply hs.union
    have hc := (((isCompact_compactCovering A n).prod hs).inter_right hr).image
      (continuous_fst (X := A) (Y := A))
    convert hc using 1
    ext u
    constructor
    · rintro ⟨hu, v, hv, he⟩
      exact ⟨(u,v), ⟨⟨hu,hv⟩,he.symm⟩, rfl⟩
    · rintro ⟨⟨u,v⟩, ⟨⟨hu,hv⟩,he⟩, rfl⟩
      exact ⟨hu,v,hv,Eq.symm he⟩
  have orig {n : ℕ} {s : Set A} {u} (hu : u ∈ enlarge n s) : ∃ v ∈ s, q v = q u := by
    rcases hu with h | h
    · exact ⟨u,h,rfl⟩
    · exact h.2
  have step (n : ℕ) (r : R) : ∃ t : R, enlarge n r.val.1 ⊆ interior t.val.1 ∧
      enlarge n r.val.2 ⊆ interior t.val.2 := by
    have h1 := ec n _ r.property.1
    have h2 := ec n _ r.property.2.1
    have sub : enlarge n r.val.1 ×ˢ enlarge n r.val.2 ⊆ Prod.map q q ⁻¹' W := by
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      obtain ⟨u',hu',eu⟩ := orig hu
      obtain ⟨v',hv',ev⟩ := orig hv
      change (q u,q v) ∈ W
      rw [← eu, ← ev]
      exact r.property.2.2 _ hu' _ hv'
    obtain ⟨U,V,oU,oV,hU,hV,hUV⟩ := generalized_tube_lemma h1 h2 hw sub
    obtain ⟨S,cS,iS,sS⟩ := exists_compact_between h1 oU hU
    obtain ⟨T,cT,iT,sT⟩ := exists_compact_between h2 oV hV
    exact ⟨⟨(S,T),cS,cT,fun _ hu _ hv => hUV (show (_,_) ∈ U ×ˢ V from
      ⟨sS hu,sT hv⟩)⟩, iS,iT⟩
  choose nextR hn using step
  let r : ℕ → R := Nat.rec base nextR
  have grow (n : ℕ) : enlarge n (r n).val.1 ⊆ interior (r (n+1)).val.1 ∧
      enlarge n (r n).val.2 ⊆ interior (r (n+1)).val.2 := hn n (r n)
  have aux (s : ℕ → Set A) (h : ∀ n, enlarge n (s n) ⊆ interior (s (n+1))) :
      Monotone s ∧ IsOpen (q '' (⋃ n, s n)) := by
    have hm : Monotone s := monotone_nat_of_le_succ fun n _ hu =>
      interior_subset (h n (Or.inl hu))
    refine ⟨hm, hq.isCoinducing.isOpen_preimage.mp (isOpen_iff_mem_nhds.mpr ?_)⟩
    rintro u ⟨v,hv,he⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    obtain ⟨j,hj⟩ := exists_mem_compactCovering u
    have hu : u ∈ enlarge (max i j) (s (max i j)) :=
      Or.inr ⟨compactCovering_subset A (le_max_right i j) hj, v, hm (le_max_left i j) hi, he⟩
    exact mem_of_superset (mem_interior_iff_mem_nhds.mp (h _ hu))
      (fun z hz => ⟨z,mem_iUnion.mpr ⟨_,hz⟩,rfl⟩)
  obtain ⟨m1,o1⟩ := aux (fun n => (r n).val.1) fun n => (grow n).1
  obtain ⟨m2,o2⟩ := aux (fun n => (r n).val.2) fun n => (grow n).2
  apply mem_of_superset ((o1.prod o2).mem_nhds
    ⟨⟨a,mem_iUnion.mpr ⟨0,rfl⟩,rfl⟩,⟨b,mem_iUnion.mpr ⟨0,rfl⟩,rfl⟩⟩)
  rintro ⟨_,_⟩ ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp hv
  exact (r (max i j)).property.2.2 _ (m1 (le_max_left i j) hi) _ (m2 (le_max_right i j) hj)
end Quotient

open MvPolynomial
abbrev P := MvPolynomial ℕ (ZMod 2)
abbrev D := MvPolynomial unitInterval (ZMod 2)
abbrev K := FractionRing D
local instance : Countable P := by
  exact AddMonoidAlgebra.coeff_injective.countable
local instance : TopologicalSpace P := ⊥
local instance : DiscreteTopology P := ⟨rfl⟩
abbrev V := ℕ → unitInterval
abbrev Raw := (P × P) × V

def ev (u : V) : P →+* K :=
  (algebraMap D K).comp (rename u).toRingHom

/-- 有限个不定元中，原本不同的参数在充分小的邻域中仍然不同。
将扰动后的参数映回原值可见，原来非零的多项式仍然非零。 -/
lemma ev_ne {T : Type} [TopologicalSpace T] {p : T → P} {u : T → V}
    (hp : Continuous p) (hu : Continuous u) : IsOpen {t | ev (u t) (p t) ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  change ev (u t) (p t) ≠ 0 at ht
  have eph : ∀ᶠ y in 𝓝 t, p y = p t :=
    hp.continuousAt.preimage_mem_nhds (isOpen_discrete {p t} |>.mem_nhds rfl)
  obtain ⟨s,Q,hQ⟩ := exists_finset_rename (p t)
  let f (y : T) (i : s) := u y i
  have ef : ∀ᶠ y in 𝓝 t, ∀ i j : s, f t i ≠ f t j → f y i ≠ f y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : f t i ≠ f t j
    · have hc (k : s) : Continuous (fun y => f y k) := (continuous_apply _).comp hu
      exact (((hc i).continuousAt.ne_iff_eventually_ne (hc j).continuousAt).mp h).mono
        fun _ he _ => he
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  have aux (y : T) : ev (u y) (p t) = 0 ↔ rename (f y) Q = 0 := by
    change algebraMap D K (rename (u y) (p t)) = 0 ↔ _
    rw [hQ, rename_rename, map_eq_zero_iff _ (IsFractionRing.injective D K)]
    rfl
  filter_upwards [eph,ef] with y he hf
  rw [he, ne_eq, aux]
  intro hz
  have hf' : FactorsThrough (f t) (f y) := fun i j hij => by_contra fun hn => hf i j hn hij
  let g := extend (f y) (f t) id
  have hg : g ∘ f y = f t := funext (hf'.extend_apply id)
  apply ht
  rw [aux, ← hg, ← rename_rename, hz, map_zero]

abbrev A := {z : Raw // ev z.2 z.1.2 ≠ 0}
local instance : LocallyCompactSpace A :=
  (ev_ne (continuous_fst.snd : Continuous (fun z : Raw => z.1.2)) continuous_snd).locallyCompactSpace

def q (z : A) : K := ev z.val.2 z.val.1.1 / ev z.val.2 z.val.1.2
local instance fieldTopology : TopologicalSpace K := TopologicalSpace.coinduced q inferInstance

lemma quot : IsQuotientMap q := by
  classical
  refine ⟨⟨rfl⟩,fun z => ?_⟩
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective D z
  obtain ⟨s,p,r,hp,hr⟩ := exists_finset_rename₂ a b
  let e : s ↪ ℕ := (Fintype.equivFin s).toEmbedding.trans Fin.valEmbedding
  let u : V := extend e (fun i : s => i.val) (fun _ => 0)
  have hu : u ∘ e = (fun i : s => i.val) := funext (e.injective.extend_apply (fun i : s => i.val) (fun _ => (0 : unitInterval)))
  have E (w : MvPolynomial s (ZMod 2)) :
      ev u (rename e w) = algebraMap D K (rename (↑) w) := by
    change algebraMap D K (rename u (rename e w)) = _
    rw [rename_rename, hu]
  have hn : ev u (rename e r) ≠ 0 := by
    rw [E, ← hr]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine ⟨⟨((rename e p,rename e r),u),hn⟩,?_⟩
  change ev u (rename e p) / ev u (rename e r) = _
  rw [E,E,← hp,← hr]

local instance : FirstCountableTopology P := ⟨fun x => by rw [nhds_discrete]; infer_instance⟩
local instance : SecondCountableTopology A :=
  TopologicalSpace.Subtype.secondCountableTopology {z : Raw | ev z.2 z.1.2 ≠ 0}

lemma chart {T : Type} [TopologicalSpace T] {p r : T → P} {u : T → V}
    (hp : Continuous p) (hr : Continuous r) (hu : Continuous u)
    (hn : ∀ t, ev (u t) (r t) ≠ 0) :
    Continuous fun t => ev (u t) (p t) / ev (u t) (r t) := by
  let j : T → A := fun t => ⟨((p t,r t),u t),hn t⟩
  have hj : Continuous j := ((hp.prodMk hr).prodMk hu).subtype_mk _
  change Continuous (q ∘ j)
  exact quot.continuous.comp hj

/-- 交错排列两组变量，使两个分式共用同一赋值。 -/
lemma common :
    ∃ (u : A × A → V) (a b c d : A × A → P),
      Continuous u ∧ Continuous a ∧ Continuous b ∧ Continuous c ∧ Continuous d ∧
      (∀ z, ev (u z) (b z) ≠ 0) ∧ (∀ z, ev (u z) (d z) ≠ 0) ∧
      (∀ z, q z.1 = ev (u z) (a z) / ev (u z) (b z)) ∧
      (∀ z, q z.2 = ev (u z) (c z) / ev (u z) (d z)) := by
  let e := Equiv.natSumNatEquivNat
  let l := e ∘ Sum.inl
  let r := e ∘ Sum.inr
  let u (z : A × A) : V := Sum.elim z.1.val.2 z.2.val.2 ∘ e.symm
  have hu : Continuous u := by
    apply continuous_pi
    intro n
    change Continuous (fun z : A × A => Sum.elim z.1.val.2 z.2.val.2 (e.symm n))
    cases e.symm n with
    | inl i => exact (continuous_apply i).comp (continuous_fst.subtype_val.snd)
    | inr i => exact (continuous_apply i).comp (continuous_snd.subtype_val.snd)
  have el (z : A × A) (p : P) : ev (u z) (rename l p) = ev z.1.val.2 p := by
    change algebraMap D K (rename (u z) (rename l p)) = _
    have h : u z ∘ l = z.1.val.2 := by ext i; simp [u,l]
    rw [rename_rename,h]
    rfl
  have er (z : A × A) (p : P) : ev (u z) (rename r p) = ev z.2.val.2 p := by
    change algebraMap D K (rename (u z) (rename r p)) = _
    have h : u z ∘ r = z.2.val.2 := by ext i; simp [u,r]
    rw [rename_rename,h]
    rfl
  have cl : Continuous (rename l : P → P) := continuous_of_discreteTopology
  have cr : Continuous (rename r : P → P) := continuous_of_discreteTopology
  refine ⟨u, fun z => rename l z.1.val.1.1, fun z => rename l z.1.val.1.2,
    fun z => rename r z.2.val.1.1, fun z => rename r z.2.val.1.2, hu,
    cl.comp continuous_fst.subtype_val.fst.fst, cl.comp continuous_fst.subtype_val.fst.snd,
    cr.comp continuous_snd.subtype_val.fst.fst, cr.comp continuous_snd.subtype_val.fst.snd,
    fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [el]; exact z.1.property
  · rw [er]; exact z.2.property
  · rw [el,el]; rfl
  · rw [er,er]; rfl

lemma relClosed : IsClosed {z : A × A | q z.1 = q z.2} := by
  obtain ⟨u,a,b,c,d,hu,ha,hb,hc,hd,nb,nd,h1,h2⟩ := common
  rw [← isOpen_compl_iff]
  have h := ev_ne ((ha.mul hd).sub (hc.mul hb)) hu
  convert h using 1
  ext z
  change ¬ q z.1 = q z.2 ↔ ev (u z) (a z * d z - c z * b z) ≠ 0
  rw [h1,h2,div_eq_div_iff (nb z) (nd z),map_sub,map_mul,map_mul,ne_eq,sub_eq_zero]

lemma qq : IsQuotientMap (Prod.map q q) := square quot relClosed

local instance haus : T2Space K :=
  t2_iff_isClosed_diagonal.mpr (qq.isCoinducing.isClosed_preimage.mp relClosed)

local instance ops : IsTopologicalDivisionRing K where
  continuous_add := by
    apply qq.continuous_iff.mpr
    obtain ⟨u,a,b,c,d,hu,ha,hb,hc,hd,nb,nd,h1,h2⟩ := common
    have h := chart ((ha.mul hd).add (hb.mul hc)) (hb.mul hd) hu
      (fun z => by simp only [Pi.mul_apply, map_mul]; exact mul_ne_zero (nb z) (nd z))
    apply h.congr
    intro z
    change _ = q z.1 + q z.2
    rw [h1,h2,div_add_div _ _ (nb z) (nd z)]
    simp only [Pi.add_apply,Pi.mul_apply,map_add,map_mul]
  continuous_mul := by
    apply qq.continuous_iff.mpr
    obtain ⟨u,a,b,c,d,hu,ha,hb,hc,hd,nb,nd,h1,h2⟩ := common
    have h := chart (ha.mul hc) (hb.mul hd) hu
      (fun z => by simp only [Pi.mul_apply, map_mul]; exact mul_ne_zero (nb z) (nd z))
    apply h.congr
    intro z
    change _ = q z.1 * q z.2
    rw [h1,h2,div_mul_div_comm]
    simp only [Pi.mul_apply,map_mul]
  continuous_neg := by
    apply quot.continuous_iff.mpr
    have v : Continuous (Subtype.val : A → Raw) := continuous_subtype_val
    apply (chart v.fst.fst.neg v.fst.snd v.snd (fun z => z.property)).congr
    intro z
    simp only [comp_apply,Pi.neg_apply,map_neg,neg_div,q]
  continuousAt_inv₀ := by
    intro x hx
    have ho : IsOpen ({0}ᶜ : Set K) := isClosed_singleton.isOpen_compl
    suffices ContinuousOn (Inv.inv : K → K) {0}ᶜ from this.continuousAt (ho.mem_nhds hx)
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply (quot.restrictPreimage_isOpen ho).continuous_iff.mpr
    let S := q ⁻¹' ({0}ᶜ : Set K)
    have v : Continuous (fun z : S => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hn (z : S) : ev z.val.val.2 z.val.val.1.1 ≠ 0 := by
      intro he
      have hz : q z.val ≠ 0 := z.property
      exact hz (by rw [q,he,zero_div])
    apply (chart v.fst.snd v.fst.fst v.snd hn).congr
    intro z
    change _ = (q z.val)⁻¹
    rw [q,inv_div]

/-- 连接两个不同不定元的连续曲线经仿射变换后，可连接零与任意域元素。 -/
lemma conn : ConnectedSpace K := by
  let f (i : unitInterval) := algebraMap D K (X i)
  have hf : Continuous f := by
    have hu : Continuous (fun i : unitInterval => (fun _ : ℕ => i)) :=
      continuous_pi fun _ => continuous_id
    apply (chart (continuous_const (y := (X 0 : P))) (continuous_const (y := (1 : P))) hu
      (fun _ => by rw [map_one]; exact one_ne_zero)).congr
    intro i
    rw [map_one,div_one]
    change algebraMap D K (rename (fun _ : ℕ => i) (X 0)) = _
    rw [rename_X]
  have hn : f 1 - f 0 ≠ 0 := sub_ne_zero.mpr fun h =>
    one_ne_zero (X_injective (IsFractionRing.injective D K h))
  refine connectedSpace_iff_univ.mpr ⟨univ_nonempty, isPreconnected_of_forall 0 ?_⟩
  intro y _
  have hg : Continuous (fun i => (f i - f 0) / (f 1 - f 0) * y) := by fun_prop
  exact ⟨range (fun i => (f i - f 0) / (f 1 - f 0) * y),subset_univ _,⟨0,by simp⟩,⟨1,by simp [hn]⟩,isPreconnected_range hg⟩

end FlatField
namespace RationalFlat

/-- 每个已赋值的有理点带有一个正权重。插入新点时可选充分小的权重，
从而保留各旧点处的二次上界。 -/
structure Stage where
  s : Finset ℚ
  f : ℚ → ℚ
  w : ℚ → ℚ
  pos : ∀ x ∈ s, 0 < w x
  gap : ∀ x ∈ s, ∀ y ∈ s, x < y →
    f x < f y ∧ (f y - f x) * (w x + w y) < (y - x)^2

lemma splitBound {a b d u v : ℚ} (hu : 0 < u) (hv : 0 < v)
    (h : d * (u + v) < (a + b)^2) : d < a^2/u + b^2/v := by
  apply (lt_div_iff₀ (show 0 < u*v by positivity)).mpr ?_ |>.trans_eq
    (show (a^2*v + b^2*u)/(u*v) = a^2/u + b^2/v by field_simp)
  apply lt_of_mul_lt_mul_right _ (add_pos hu hv).le
  nlinarith only [mul_lt_mul_of_pos_right h (mul_pos hu hv), sq_nonneg (a*v - b*u)]

lemma insertValue (B : Stage) (z : ℚ) (hz : z ∉ B.s) :
    ∃ t v : ℚ, 0 < v ∧ ∀ x ∈ B.s,
      (x < z → B.f x < t ∧ (t - B.f x) * (B.w x + v) < (z-x)^2) ∧
      (z < x → t < B.f x ∧ (B.f x - t) * (v + B.w x) < (x-z)^2) := by
  let L (x : ℚ) := if x < z then B.f x else B.f x - (x-z)^2 / B.w x
  let U (x : ℚ) := if x < z then B.f x + (z-x)^2 / B.w x else B.f x
  have ne (x) (hx : x ∈ B.s) : x ≠ z := fun h => hz (h ▸ hx)
  have sep (x) (hx : x ∈ B.s) (y) (hy : y ∈ B.s) : L x < U y := by
    have px := B.pos x hx
    have py := B.pos y hy
    dsimp [L,U]
    split_ifs with h k k
    · rcases lt_or_ge y x with h' | h'
      · have g := (B.gap y hy x hx h').2
        have e := mul_pos (sub_pos.mpr (B.gap y hy x hx h').1) px
        have d := (sub_lt_iff_lt_add'.mp ((lt_div_iff₀ py).mpr
          (show (B.f x - B.f y) * B.w y < (z-y)^2 by nlinarith)))
        linarith
      · have e : B.f x ≤ B.f y := h'.eq_or_lt.elim (fun he => by rw [he]) fun hl =>
          (B.gap x hx y hy hl).1.le
        exact e.trans_lt (lt_add_of_pos_right _ (by positivity))
    · exact (B.gap x hx y hy (lt_of_lt_of_le h (le_of_not_gt k))).1
    · have l := lt_of_le_of_ne (le_of_not_gt h) (ne x hx).symm
      have g := (B.gap y hy x hx (k.trans l)).2
      have e := splitBound (a := z-y) (b := x-z) (d := B.f x - B.f y) py px
        (by rw [show z-y+(x-z) = x-y by ring]; exact g)
      linarith
    · have l := lt_of_le_of_ne (le_of_not_gt h) (ne x hx).symm
      rcases lt_or_ge y x with h' | h'
      · have g := (B.gap y hy x hx h').2
        have e := mul_pos (sub_pos.mpr (B.gap y hy x hx h').1) py
        have d := (lt_div_iff₀ px).mpr
          (show (B.f x - B.f y) * B.w x < (x-z)^2 by nlinarith)
        linarith
      · have e : B.f x ≤ B.f y := h'.eq_or_lt.elim (fun he => by rw [he]) fun hl =>
          (B.gap x hx y hy hl).1.le
        exact (sub_lt_self _ (by positivity)).trans_le e
  obtain ⟨t,ht,ht'⟩ := Order.exists_between_finsets (B.s.image L) (B.s.image U) (by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact sep x hx y hy)
  have E : ∀ᶠ v : ℚ in 𝓝[>] 0, ∀ x ∈ B.s,
      (x < z → B.f x < t ∧ (t - B.f x) * (B.w x + v) < (z-x)^2) ∧
      (z < x → t < B.f x ∧ (B.f x - t) * (v + B.w x) < (x-z)^2) := by
    refine (B.s.finite_toSet.eventually_all).mpr fun x hx => ?_
    have a := ht _ (Finset.mem_image_of_mem L hx)
    have b := ht' _ (Finset.mem_image_of_mem U hx)
    have px := B.pos x hx
    apply Eventually.filter_mono nhdsWithin_le_nhds
    rcases (ne x hx).lt_or_gt with h | h
    · simp only [L,U,if_pos h] at a b
      have e := (lt_div_iff₀ px).mp (show t - B.f x < (z-x)^2 / B.w x by linarith)
      have c : Continuous (fun v : ℚ => (t - B.f x) * (B.w x + v)) := by fun_prop
      filter_upwards [c.continuousAt.eventually (gt_mem_nhds (by simpa using e :
        (t - B.f x) * (B.w x + (0 : ℚ)) < (z-x)^2))] with v hv
      exact ⟨fun _ => ⟨a,hv⟩, fun hh => (h.not_gt hh).elim⟩
    · simp only [L,U,if_neg h.not_gt] at a b
      have e := (lt_div_iff₀ px).mp (show B.f x - t < (x-z)^2 / B.w x by linarith)
      have c : Continuous (fun v : ℚ => (B.f x - t) * (v + B.w x)) := by fun_prop
      filter_upwards [c.continuousAt.eventually (gt_mem_nhds (by simpa using e :
        (B.f x - t) * ((0 : ℚ) + B.w x) < (x-z)^2))] with v hv
      exact ⟨fun hh => (h.not_gt hh).elim, fun _ => ⟨b,hv⟩⟩
  obtain ⟨v,hv,h⟩ := (Eventually.and (show ∀ᶠ v : ℚ in 𝓝[>] 0, 0 < v from self_mem_nhdsWithin) E).exists
  exact ⟨t,v,hv,h⟩

def Extends (B C : Stage) : Prop :=
  ∀ x ∈ B.s, x ∈ C.s ∧ C.f x = B.f x ∧ C.w x = B.w x

lemma grow (B : Stage) (z : ℚ) : ∃ C : Stage, z ∈ C.s ∧ Extends B C := by
  by_cases hz : z ∈ B.s
  · exact ⟨B,hz,fun _ hx => ⟨hx,rfl,rfl⟩⟩
  obtain ⟨t,v,hv,h⟩ := insertValue B z hz
  let g := update B.f z t
  let w := update B.w z v
  have ne (x) (hx : x ∈ B.s) : x ≠ z := fun he => hz (he ▸ hx)
  have pos : ∀ x ∈ insert z B.s, 0 < w x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simpa [w] using hv
    · simpa [w,ne x hx] using B.pos x hx
  have gap : ∀ x ∈ insert z B.s, ∀ y ∈ insert z B.s, x < y →
      g x < g y ∧ (g y - g x) * (w x + w y) < (y-x)^2 := by
    intro x hx y hy lt
    rcases Finset.mem_insert.mp hx with ex | hxx <;>
      rcases Finset.mem_insert.mp hy with ey | hyy <;> subst_vars
    · exact (lt_irrefl _ lt).elim
    · simpa [g,w,ne y hyy] using (h y hyy).2 lt
    · simpa [g,w,ne x hxx] using (h x hxx).1 lt
    · simpa [g,w,ne x hxx,ne y hyy] using B.gap x hxx y hyy lt
  refine ⟨⟨insert z B.s,g,w,pos,gap⟩,Finset.mem_insert_self ..,?_⟩
  intro x hx
  exact ⟨Finset.mem_insert_of_mem hx,update_of_ne (ne x hx) _ _,update_of_ne (ne x hx) _ _⟩

lemma build : ∃ f w : ℚ → ℚ, (∀ x, 0 < w x) ∧ ∀ x y, x < y →
    f x < f y ∧ (f y - f x) * (w x + w y) < (y - x)^2 := by
  obtain ⟨e,he⟩ := exists_surjective_nat ℚ
  choose nextB hn using grow
  let base : Stage := ⟨∅,id,id,by simp,by simp⟩
  let B : ℕ → Stage := Nat.rec base (fun n b => nextB b (e n))
  have mono {m n : ℕ} (h : m ≤ n) : Extends (B m) (B n) := by
    induction n,h using Nat.le_induction with
    | base => exact fun _ hx => ⟨hx,rfl,rfl⟩
    | succ n _ ih =>
      intro x hx
      obtain ⟨h1,h2,h3⟩ := ih x hx
      obtain ⟨k1,k2,k3⟩ := (hn (B n) (e n)).2 x h1
      exact ⟨k1,k2.trans h2,k3.trans h3⟩
  have cover (x : ℚ) : ∃ n, x ∈ (B n).s := by
    obtain ⟨i,rfl⟩ := he x
    exact ⟨i+1,(hn (B i) (e i)).1⟩
  choose n mem using cover
  refine ⟨fun x => (B (n x)).f x,fun x => (B (n x)).w x,
    fun x => (B (n x)).pos x (mem x),fun x y lt => ?_⟩
  obtain ⟨hx,fx,wx⟩ := mono (le_max_left (n x) (n y)) x (mem x)
  obtain ⟨hy,fy,wy⟩ := mono (le_max_right (n x) (n y)) y (mem y)
  dsimp only
  rw [← fx,← fy,← wx,← wy]
  exact (B _).gap x hx y hy lt

lemma example_rat : ∃ f : ℚ → ℚ, StrictMono f ∧ ∀ x, HasDerivAt f 0 x := by
  obtain ⟨f,w,hw,h⟩ := build
  refine ⟨f,fun {x y} lt => (h x y lt).1,fun x => ?_⟩
  rw [hasDerivAt_iff_tendsto_slope,tendsto_zero_iff_abs_tendsto_zero]
  have hb : Tendsto (fun y : ℚ => |y - x| / w x) (𝓝[≠] x) (𝓝 0) := by
    have hc : Continuous (fun y : ℚ => |y - x| / w x) := by fun_prop
    simpa using hc.continuousWithinAt (x := x) (s := {x}ᶜ) |>.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change y ≠ x at hy
  rw [comp_apply,slope_def_field,abs_div]
  have hp := abs_pos.mpr (sub_ne_zero.mpr hy)
  rw [div_le_div_iff₀ hp (hw x),← sq,sq_abs]
  rcases hy.lt_or_gt with lt | lt
  · obtain ⟨a,b⟩ := h y x lt
    rw [abs_of_neg (sub_neg.mpr a)]
    nlinarith only [b,mul_pos (sub_pos.mpr a) (hw y)]
  · obtain ⟨a,b⟩ := h x y lt
    rw [abs_of_pos (sub_pos.mpr a)]
    nlinarith only [b,mul_pos (sub_pos.mpr a) (hw y)]

end RationalFlat

namespace OrderedFlat

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [TopologicalSpace F] [OrderTopology F]

/-- 在连通有序域上，斜率的统一局部严格上界也是全局严格上界。
关键是从固定起点出发，该估计一直成立的区间的所有右端点构成开闭集。 -/
lemma bound [ConnectedSpace F] {f : F → F} {m : F}
    (h : ∀ t, ∀ᶠ z in 𝓝[≠] t, (f z - f t) / (z - t) < m)
    {x y : F} (hxy : x < y) : f y - f x < m * (y - x) := by
  let S := {t : F | ∀ z, x < z → z ≤ t → f z - f x < m * (z - x)}
  have hx : x ∈ S := fun _ lt le => (lt.not_ge le).elim
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    by_cases he : t < x
    · exact mem_of_superset (gt_mem_nhds he) fun u hu z hz hzu =>
        (hz.not_ge (hzu.trans (le_of_lt hu))).elim
    have ht' : f t - f x ≤ m * (t-x) := by
      rcases (le_of_not_gt he).eq_or_lt with e | e
      · simp [e]
      · exact (ht _ e le_rfl).le
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp (h t))
    refine mem_of_superset (gt_mem_nhds hb) fun u hu z hz hzu => ?_
    rcases le_or_gt z t with le | lt
    · exact ht z hz le
    · have hs := (div_lt_iff₀ (sub_pos.mpr lt)).mp
        (hab (show z ∈ Ioo a b from ⟨ha.trans lt,hzu.trans_lt hu⟩) lt.ne')
      linarith
  have hc : IsOpen Sᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    change ¬ ∀ z, x < z → z ≤ t → f z - f x < m * (z-x) at ht
    push Not at ht
    obtain ⟨z,hxz,hzt,hz⟩ := ht
    obtain ⟨a,b,⟨ha,hb⟩,hab⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (eventually_nhdsWithin_iff.mp (h z))
    obtain ⟨w,hw,hwz⟩ := exists_between (max_lt ha hxz)
    obtain ⟨haw,hxw⟩ := max_lt_iff.mp hw
    have hs := (div_lt_iff_of_neg (sub_neg.mpr hwz)).mp
      (hab (show w ∈ Ioo a b from ⟨haw,hwz.trans hb⟩) hwz.ne)
    refine mem_of_superset (lt_mem_nhds (hwz.trans_le hzt)) fun u hu hU => ?_
    have e := hU w hxw (le_of_lt hu)
    linarith
  have hS : S = univ :=
    (isClopen_iff.mp ⟨isOpen_compl_iff.mp hc,ho⟩).resolve_left (nonempty_iff_ne_empty.mp ⟨x,hx⟩)
  have hy : y ∈ S := hS.symm ▸ mem_univ y
  exact hy y hxy le_rfl

lemma weak [ConnectedSpace F] {f : F → F}
    (h : ∀ t, Tendsto (fun z => (f z - f t) / (z - t)) (𝓝[≠] t) (𝓝 0))
    {x y : F} (hxy : x < y) : f y ≤ f x := by
  by_contra! lt
  have hm := div_pos (sub_pos.mpr lt) (sub_pos.mpr hxy)
  have hb := bound (f := f) (fun t => (h t).eventually (gt_mem_nhds hm)) hxy
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')] at hb
  exact lt_irrefl _ hb

lemma rigidity (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] : ¬ HasFlatMap K ↔ ConnectedSpace K := by
  refine ⟨fun h => (FlatField.necessary K h).1, fun hc => ?_⟩
  rintro ⟨f,⟨x,y,hne⟩,h⟩
  have eq (a b : K) (lt : a < b) : f a = f b := by
    have hn : ∀ t, Tendsto (fun z => (-f z - -f t) / (z - t)) (𝓝[≠] t) (𝓝 0) := by
      intro t
      simpa only [neg_sub_neg, ← neg_sub (f _ ) (f t), neg_div, neg_zero] using (h t).neg
    exact le_antisymm (neg_le_neg_iff.mp (weak (f := fun z => -f z) hn lt)) (weak h lt)
  rcases lt_trichotomy x y with lt | e | lt
  · exact hne (eq x y lt)
  · exact hne (congrArg f e)
  · exact hne (eq y x lt).symm

end OrderedFlat

open FlatField in
theorem OMA.solution : type_of% @OMA.S_mo_105715_c2.main := by
  exact ⟨RationalFlat.example_rat, necessary, OrderedFlat.rigidity,
    K, inferInstance, fieldTopology, haus, ops, conn,
    @frob K _ fieldTopology ops 2 ⟨Nat.prime_two⟩ inferInstance⟩
