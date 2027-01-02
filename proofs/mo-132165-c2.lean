import OMAStatements.S_mo_132165_c2

/-!
将整数格变换为 2 A⁻¹ ℤⁿ。若 A 作用后的单位球中没有非零整数点，新格点间的 ℓ₁ 距离都大于 2。
在半径稍大于 1 的正单纯形上，选择与附近格点坐标保持距离的切片。
如果整个单纯形都被略微放大的球覆盖，切片的连通性就迫使同一格点
覆盖三个接近不同坐标轴的点，违反范数上界。由此得到只依赖于维数的空隙。
在空隙中加入一个小球，再对并集应用 Blichfeldt 定理。
-/

open MeasureTheory Set Module OMA.S_mo_132165_c2
open scoped Pointwise
namespace CrossGap
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
noncomputable def D (x : V n) := ∑ i, |x i|

lemma cont : Continuous (D (n := n)) := by unfold D; fun_prop

lemma coord (x : V n) (i : Fin n) : |x i| ≤ D x :=
  Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma tri (x y : V n) : D (x + y) ≤ D x + D y := by
  unfold D
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

lemma flip (x y : V n) : D (x-y) = D (y-x) := by
  simp only [D, Pi.sub_apply, abs_sub_comm (x _) (y _)]

lemma scale (a : ℝ) (x : V n) : D (a • x) = |a| * D x := by
  simp [D, abs_mul, Finset.mul_sum]

lemma defect (x y : V n) (i : Fin n) :
    |x i| + |y i| - |x i + y i| ≤ D x + D y - D (x+y) := by
  unfold D
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.single_le_sum (f := fun j => |x j| + |y j| - |(x+y) j|)
    (fun j _ => sub_nonneg.mpr (abs_add_le _ _)) (Finset.mem_univ i)

lemma avoid {α : Type} (s : Finset α) :
    ∃ d : ℝ, 0 < d ∧ d < 1/100 ∧ ∀ f : α → ℝ, ∃ t : ℝ,
      0 < t ∧ t < 1/10 ∧ ∀ a ∈ s, 10*d ≤ |f a - t| := by
  classical
  suffices ∃ r : ℝ, 0 < r ∧ r ≤ 1/100 ∧ ∀ f : α → ℝ, ∃ t : ℝ,
      r ≤ t ∧ t ≤ 1/10-r ∧ ∀ a ∈ s, r ≤ |f a - t| by
    obtain ⟨r,hr,hb,h⟩ := this
    refine ⟨r/10, by linarith, by linarith, fun f => ?_⟩
    obtain ⟨t,ht,hu,hf⟩ := h f
    exact ⟨t, by linarith, by linarith, fun a ha => by linarith [hf a ha]⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨1/100, by norm_num, le_rfl, fun f => ⟨1/20, by norm_num, by norm_num, by simp⟩⟩
  | @insert a s _ ih =>
    obtain ⟨r,hr,hb,h⟩ := ih
    refine ⟨r/2, by linarith, by linarith, fun f => ?_⟩
    obtain ⟨t,ht,hu,hf⟩ := h f
    rcases le_total (f a) t with ha|ha
    · refine ⟨t+r/2, by linarith, by linarith, fun b h' => ?_⟩
      rcases Finset.mem_insert.mp h' with rfl|hs
      · linarith [neg_le_abs (f b - (t+r/2))]
      · rcases le_abs.mp (hf b hs) with h1|h1 <;> rw [le_abs] <;> (first | left; linarith | right; linarith)
    · refine ⟨t-r/2, by linarith, by linarith, fun b h' => ?_⟩
      rcases Finset.mem_insert.mp h' with rfl|hs
      · linarith [le_abs_self (f b - (t-r/2))]
      · rcases le_abs.mp (hf b hs) with h1|h1 <;> rw [le_abs] <;> (first | left; linarith | right; linarith)

def Sep (L : Set (V n)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 2 < D (x-y)

-- Each member of a fixed finite cover can contain at most one nearby centre.
lemma spacing (n : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d < 1/100 ∧ ∀ L : Set (V n), Sep L →
    ∃ t : ℝ, 2*d < t ∧ t < 3/20 ∧
      ∀ x ∈ L, D x ≤ 3 → ∀ i, 10*d ≤ |x i - t| := by
  classical
  let U (x : V n) := {y | D (y-x) < 1}
  have ho : ∀ x, IsOpen (U x) := fun x =>
    isOpen_lt (cont.comp (continuous_id.sub (continuous_const (y := x)))) continuous_const
  let K : Set (V n) := Icc (fun _ => -3) (fun _ => 3)
  obtain ⟨s,hs⟩ := (show IsCompact K from isCompact_Icc).elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, by simp [U,D]⟩)
  obtain ⟨d,hd,hu,h⟩ := avoid (s ×ˢ (Finset.univ : Finset (Fin n)))
  refine ⟨d,hd,hu,fun L hL => ?_⟩
  have pick : ∀ a : V n, ∃ b : V n, ∀ x ∈ L, x ∈ U a → x = b := by
    intro a
    by_cases he : ∃ x ∈ L, x ∈ U a
    · obtain ⟨b,hb,hba⟩ := he
      refine ⟨b,fun x hx hxa => ?_⟩
      by_contra hne
      change D (x-a) < 1 at hxa
      change D (b-a) < 1 at hba
      have H := tri (x-a) (a-b)
      rw [sub_add_sub_cancel, flip a b] at H
      linarith [hL x hx b hb hne]
    · exact ⟨0,fun x hx hxa => (he ⟨x,hx,hxa⟩).elim⟩
  choose b hb using pick
  obtain ⟨t,ht,ht',hf⟩ := h (fun p => b p.1 p.2 - 1/20)
  refine ⟨t+1/20,by linarith,by linarith,fun x hx h3 i => ?_⟩
  have hxK : x ∈ K := ⟨fun j => (abs_le.mp ((coord x j).trans h3)).1,
    fun j => (abs_le.mp ((coord x j).trans h3)).2⟩
  obtain ⟨a,ha,hxa⟩ := mem_iUnion₂.mp (hs hxK)
  rw [hb a x hx hxa]
  rw [add_comm t, ← sub_sub]
  exact hf (a,i) (Finset.mem_product.mpr ⟨ha,Finset.mem_univ _⟩)

variable {L : Set (V n)} {d t : ℝ}

def face (n : ℕ) (d : ℝ) : Set (V n) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1+2*d}

lemma size {p : V n} (hp : p ∈ face n d) : D p = 1+2*d := by
  unfold D
  rw [← hp.2]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hp.1 i)

lemma bounds (hd : d < 1/100) {p x : V n} (hp : p ∈ face n d)
    (hx : 2 < D x) (hc : D (x-p) < 1+d) :
    D x ≤ 3 ∧ ∀ i, 2*d < p i → p i - 2*d ≤ x i := by
  have H := tri (x-p) p
  rw [sub_add_cancel, size hp] at H
  refine ⟨by linarith, fun i hi => ?_⟩
  have G := defect (x-p) p i
  rw [Pi.sub_apply, sub_add_cancel, sub_add_cancel, size hp, abs_of_nonneg (hp.1 i)] at G
  by_cases h : 0 ≤ x i
  · rw [abs_of_nonneg h] at G
    linarith [neg_le_abs (x i - p i)]
  · rw [abs_of_neg (not_le.mp h)] at G
    linarith [neg_le_abs (x i - p i), hp.1 i]

-- On a slice avoiding centre coordinates, overlapping patches would violate separation.
lemma travel (hd : 0 < d) (hu : d < 1/100) (hL : Sep L) (hz : ∀ x ∈ L, 2 < D x)
    (ht : 2*d < t) (hg : ∀ x ∈ L, D x ≤ 3 → ∀ i, 10*d ≤ |x i - t|)
    (hc : ∀ p ∈ face n d, ∃ x ∈ L, D (x-p) < 1+d)
    (i : Fin n) {p q x : V n} (hp : p ∈ face n d) (hq : q ∈ face n d)
    (hpi : p i = t) (hqi : q i = t) (hx : x ∈ L) (hxp : D (x-p) < 1+d) :
    D (x-q) < 1+d := by
  let S := {r ∈ face n d | r i = t}
  have cv : Convex ℝ S := by
    rintro a ⟨⟨ha,ha'⟩,hai⟩ b ⟨⟨hb,hb'⟩,hbi⟩ u v hu' hv' huv
    simp only [S,face,mem_ofPred_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine ⟨⟨fun j => add_nonneg (mul_nonneg hu' (ha j)) (mul_nonneg hv' (hb j)), ?_⟩, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha', hb', ← add_mul, huv, one_mul]
    · rw [hai,hbi,← add_mul,huv,one_mul]
  let U (y : V n) := {r | D (y-r) < 1+d}
  have ho : ∀ y, IsOpen (U y) := fun y =>
    isOpen_lt (cont.comp ((continuous_const (y := y)).sub continuous_id)) continuous_const
  let W := ⋃ y ∈ L \ {x}, U y
  have hw : IsOpen W := isOpen_biUnion fun y _ => ho y
  have cover : S ⊆ U x ∪ W := by
    intro r hr
    obtain ⟨y,hy,hyr⟩ := hc r hr.1
    by_cases he : y = x
    · subst y; exact Or.inl hyr
    · exact Or.inr (mem_iUnion₂.mpr ⟨y,⟨hy,he⟩,hyr⟩)
  by_contra hn
  have qw : q ∈ W := (cover ⟨hq,hqi⟩).resolve_left hn
  obtain ⟨r,hr,hrx,hrw⟩ := cv.isPreconnected (U x) W (ho x) hw cover
    ⟨p,⟨hp,hpi⟩,hxp⟩ ⟨q,⟨hq,hqi⟩,qw⟩
  obtain ⟨y,⟨hy,hne⟩,hry⟩ := mem_iUnion₂.mp hrw
  have ri : r i = t := hr.2
  have big : ∀ z ∈ L, D (z-r) < 1+d → 10*d ≤ z i - r i := by
    intro z hz' hzr
    obtain ⟨h3,hb⟩ := bounds hu hr.1 (hz z hz') hzr
    rcases le_abs.mp (hg z hz' h3 i) with h|h
    · linarith
    · linarith [hb i (by linarith)]
  change D (x-r) < 1+d at hrx
  change D (y-r) < 1+d at hry
  have bx := big x hx hrx
  have by' := big y hy hry
  have G := defect (x-r) (r-y) i
  rw [sub_add_sub_cancel, flip r y, Pi.sub_apply, Pi.sub_apply] at G
  have H := hL y hy x hx hne
  rw [flip] at H
  rcases le_total (x i - r i + (r i - y i)) 0 with h|h
  · rw [abs_of_nonpos h] at G
    linarith [le_abs_self (x i-r i), neg_le_abs (r i-y i)]
  · rw [abs_of_nonneg h] at G
    linarith [le_abs_self (x i-r i), neg_le_abs (r i-y i)]

lemma hole (hn : 3 ≤ n) :
    ∃ d : ℝ, 0 < d ∧ d < 1/100 ∧ ∀ L : Set (V n), Sep L → (∀ x ∈ L, 2 < D x) →
    ∃ p : V n, D p = 1+2*d ∧ ∀ x ∈ L, 1+d ≤ D (x-p) := by
  obtain ⟨d,hd,hu,hs⟩ := spacing n
  refine ⟨d,hd,hu,fun L hL hz => ?_⟩
  obtain ⟨t,ht,ht',hg⟩ := hs L hL
  by_contra! bad
  have hc : ∀ p ∈ face n d, ∃ x ∈ L, D (x-p) < 1+d := fun p hp => bad p (size hp)
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have jk : j ≠ k := by simp [j,k]
  let a := 1+2*d-2*t
  have ha : 2*d < a := by unfold a; linarith
  let P (u v w : Fin n) : V n := Pi.single u a + Pi.single v t + Pi.single w t
  have hf (u v w : Fin n) : P u v w ∈ face n d := by
    constructor
    · intro l
      simp only [P, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · simp [P, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, a]; ring
  obtain ⟨x,hx,hxp⟩ := hc _ (hf i j k)
  have step := travel hd hu hL hz ht hg hc
  have hxq := step k (hf i j k) (hf j i k)
    (by simp [P,ik.symm,jk.symm]) (by simp [P,ik.symm,jk.symm]) hx hxp
  have hxr := step j (hf i j k) (hf k i j)
    (by simp [P,ij.symm,jk]) (by simp [P,ij.symm,jk]) hx hxp
  have large (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w)
      (h : D (x-P u v w) < 1+d) : a - 2*d ≤ |x u| := by
    have he : P u v w u = a := by simp [P,uv,uw]
    have H := (bounds hu (hf u v w) (hz x hx) h).2 u (he.symm ▸ ha)
    rw [he] at H
    exact H.trans (le_abs_self _)
  have sum3 : ∑ l ∈ ({i,j,k} : Finset (Fin n)), |x l| ≤ D x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  simp [ij,ik,jk] at sum3
  have up := tri (x-P i j k) (P i j k)
  rw [sub_add_cancel, size (hf i j k)] at up
  have h1 := large i j k ij ik hxp
  have h2 := large j i k ij.symm jk hxq
  have h3 := large k i j ik.symm jk.symm hxr
  unfold a at h1 h2 h3
  linarith

abbrev grid (n : ℕ) := (Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n)))).toAddSubgroup

lemma collision {S : Set (V n)} (hs : IsCompact S) (hv : 2^n < (volume S).toReal) :
    ∃ z ∈ grid n, z ≠ 0 ∧ ∃ u ∈ S, ∃ v ∈ S, (2 : ℝ) • z = u-v := by
  let b := Pi.basisFun ℝ (Fin n)
  have hf : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico]
  have hm : volume (ZSpan.fundamentalDomain b) < volume ((2⁻¹ : ℝ) • S) := by
    rw [hf, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    by_contra! h
    have H := ENNReal.toReal_mono ENNReal.one_ne_top h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one,
      finrank_pi, Fintype.card_fin, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at H
    exact hv.not_ge H
  let : Countable (Submodule.span ℤ (range ⇑b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range ⇑b)))
  obtain ⟨x,y,hxy,h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain' b volume)
    (hs.smul (2⁻¹ : ℝ)).measurableSet.nullMeasurableSet hm
  obtain ⟨_,⟨v,hv',rfl⟩,u,hu,he⟩ := Set.not_disjoint_iff.mp h
  rw [Set.mem_inv_smul_set_iff₀ (by norm_num : (2 : ℝ) ≠ 0)] at hv' hu
  refine ⟨(x : V n) - (y : V n), (grid n).sub_mem x.property y.property,
    sub_ne_zero.mpr (fun e => hxy (Subtype.ext e)), _,hu,_,hv',?_⟩
  rw [← smul_sub]
  congr 1
  change (y : V n) + u = (x : V n) + v at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm u]; exact he.symm)

lemma compactBall (n : ℕ) : IsCompact (ball n) := by
  have hc : IsClosed (ball n) := isClosed_le cont continuous_const
  refine (show IsCompact (Icc (fun _ : Fin n => (-1 : ℝ)) (fun _ => 1)) from
    isCompact_Icc).of_isClosed_subset hc ?_
  intro x hx
  exact ⟨fun i => (abs_le.mp ((coord x i).trans hx)).1,
    fun i => (abs_le.mp ((coord x i).trans hx)).2⟩

lemma diff (x y : V n) : D (x-y) ≤ D x + D y := by
  simpa [sub_eq_add_neg,D] using tri x (-y)

lemma enlarge {B : Set (V n)} (hb : IsCompact B) {r : ℝ} (hr : 0 < r)
    (a : V n) (hdis : Disjoint B (a +ᵥ (r • B)))
    (hv : 2^n / (1+r^n/2) ≤ (volume B).toReal) :
    2^n < (volume (B ∪ (a +ᵥ (r • B)))).toReal := by
  have hk := (hb.smul r).vadd a
  rw [measure_union hdis hk.measurableSet, ENNReal.toReal_add hb.measure_ne_top hk.measure_ne_top,
    measure_vadd, Measure.addHaar_smul_of_nonneg _ hr.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_pi, Fintype.card_fin]
  have hp : 0 < (volume B).toReal := lt_of_lt_of_le (by positivity) hv
  rw [div_le_iff₀ (by positivity)] at hv
  nlinarith [mul_pos (pow_pos hr n) hp]

end CrossGap

open CrossGap

theorem OMA.solution : type_of% @OMA.S_mo_132165_c2.main := by
  intro n hn
  obtain ⟨d,hd,hu,hh⟩ := hole hn
  let r := d/2
  have hr : 0 < r := by unfold r; positivity
  have hrd : r < d := by unfold r; linarith
  refine ⟨2^n / (1+r^n/2), by positivity, ?_, fun A hv => ?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos (show (0 : ℝ) < 2^n by positivity) (pow_pos hr n)]
  by_contra bad
  have free : ∀ z ∈ grid n, z ≠ 0 → 2 < D ((2 : ℝ) • A.symm z) := by
    intro z hz hnz
    rw [scale, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_contra! h
    have hz' := ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ z).mp hz
    simp only [Pi.basisFun_repr, Set.mem_range, eq_intCast] at hz'
    choose w hw using hz'
    have he : (fun i => (w i : ℝ)) = z := funext hw
    apply bad
    refine ⟨w, ?_, ?_⟩
    · intro e
      apply hnz
      rw [← he, e]
      simp; rfl
    · rw [he]
      exact ⟨A.symm z, show D (A.symm z) ≤ 1 by linarith, A.apply_symm_apply z⟩
  let L : Set (V n) := {x | ∃ z ∈ grid n, z ≠ 0 ∧ (2 : ℝ) • A.symm z = x}
  have sep : Sep L := by
    rintro _ ⟨z,hz,_,rfl⟩ _ ⟨w,hw,_,rfl⟩ hne
    have e : z ≠ w := fun h => hne (by rw [h])
    simpa only [map_sub,smul_sub] using free (z-w) ((grid n).sub_mem hz hw) (sub_ne_zero.mpr e)
  obtain ⟨p,hp,gap⟩ := hh L sep (by rintro _ ⟨z,hz,hne,rfl⟩; exact free z hz hne)
  let B := A '' ball n
  let C := A p +ᵥ (r • B)
  have hb : IsCompact B := (compactBall n).image A.toLinearMap.continuous_of_finiteDimensional
  have small : ∀ u ∈ B, D (A.symm u) ≤ 1 := by
    rintro _ ⟨y,hy,rfl⟩
    rw [A.symm_apply_apply]
    exact hy
  have near : ∀ u ∈ C, D (A.symm u - p) ≤ r := by
    rintro _ ⟨_,⟨v,hv',rfl⟩,rfl⟩
    change D (A.symm (A p + r • v) - p) ≤ r
    rw [map_add, A.symm_apply_apply, add_sub_cancel_left, map_smul, scale, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (small v hv')
  have dis : Disjoint B C := by
    rw [Set.disjoint_iff]
    intro u h
    have H := tri (p-A.symm u) (A.symm u)
    rw [sub_add_cancel, CrossGap.flip, hp] at H
    linarith [small u h.1, near u h.2]
  obtain ⟨z,hz,hne,u,hu',v,hv',he⟩ := collision (hb.union ((hb.smul r).vadd (A p)))
    (enlarge hb hr (A p) dis hv)
  have far : 2 < D (A.symm u - A.symm v) := by
    rw [← map_sub, ← he, map_smul]
    exact free z hz hne
  have cross : ∀ a ∈ C, ∀ b ∈ B, ∀ w ∈ grid n, w ≠ 0 → (2 : ℝ) • w = a-b → False := by
    intro a ha b hb' w hw hw' e
    have mem : A.symm a - A.symm b ∈ L :=
      ⟨w,hw,hw',by rw [← map_smul, e, map_sub]⟩
    have G := gap _ mem
    rw [sub_right_comm] at G
    linarith [diff (A.symm a - p) (A.symm b), near a ha, small b hb']
  rcases hu' with h|h <;> rcases hv' with g|g
  · linarith [diff (A.symm u) (A.symm v), small u h, small v g]
  · exact cross v g u h (-z) ((grid n).neg_mem hz) (neg_ne_zero.mpr hne)
      (by rw [smul_neg, he, neg_sub])
  · exact cross u h v g z hz hne he
  · have H := diff (A.symm u - p) (A.symm v - p)
    rw [sub_sub_sub_cancel_right] at H
    linarith [near u h, near v g]
