import OMAStatements.S_mo_301126

/-!
This proof builds on Connor Anderson’s accepted solution. The multiplicity
calculation below partitions all nonexceptional coordinates with one indicator.

Sihuang Hu posed the problem in https://mathoverflow.net/questions/301126.
River Li's partial answer (https://mathoverflow.net/a/333885, CC BY-SA 4.0)
reduced it to maximizing the cubic and bounded the number of distinct values
of an optimizer by four. The quadratic perturbation below also applies to
a repeated upper value and to a lower endpoint. It yields an exact finite test.
-/

-- Credit: @mohui666 for #219488. Quadratic perturbation by @sashaMSU.
open Filter Topology
namespace OMA.S_mo_301126

private lemma triple {a b c u : ℝ} (hab : a < b) (hbc : b ≤ c) (hcu : c < u) :
    ∃ x y z : ℝ, a < x ∧ x < y ∧ y < z ∧ z < u ∧
      x+y+z = a+b+c ∧ x^2+y^2+z^2 = a^2+b^2+c^2 ∧
      a^3+b^3+c^3 < x^3+y^3+z^3 := by
  let D := fun z : ℝ => (b-a-(z-c))^2 - 4*(z-c)*(z-b)
  have hc : 0 < D c := by simpa [D] using sq_pos_of_pos (sub_pos.mpr hab)
  have hd : Continuous D := by unfold D; fun_prop
  obtain ⟨z,hzc,hzu,hza,hD⟩ : ∃ z, c < z ∧ z < u ∧ z < c+(b-a) ∧ 0 < D z := by
    have H : ∀ᶠ z in nhds c, z < u ∧ z < c+(b-a) ∧ 0 < D z :=
      (gt_mem_nhds hcu).and ((gt_mem_nhds (by linarith : c < c+(b-a))).and
        (hd.continuousAt.eventually (lt_mem_nhds hc)))
    exact (Filter.Eventually.and self_mem_nhdsWithin (H.filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ z in nhdsWithin c (Set.Ioi c), c < z ∧ _).exists
  let t := Real.sqrt (D z)
  have ht : 0 < t := Real.sqrt_pos.2 hD
  have he : t^2 = (b-a-(z-c))^2 - 4*(z-c)*(z-b) := Real.sq_sqrt hD.le
  have hb : b < z := hbc.trans_lt hzc
  have hl : t < b-a-(z-c) := by
    nlinarith [mul_pos (sub_pos.mpr hzc) (sub_pos.mpr hb)]
  let x := (a+b+c-z-t)/2
  let y := (a+b+c-z+t)/2
  have gain : x^3+y^3+z^3 - (a^3+b^3+c^3) = 3*(z-a)*(z-b)*(z-c) := by
    unfold x y
    linear_combination 3/4*(a+b+c-z)*he
  refine ⟨x,y,z,?_,?_,?_,hzu,?_,?_,?_⟩
  · unfold x; linarith
  · unfold x y; linarith
  · unfold y; linarith
  · unfold x y; ring
  · unfold x y; linear_combination he/2
  · have ha := hab.trans hb
    rw [← sub_pos, gain]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ha)) (sub_pos.mpr hb)) (sub_pos.mpr hzc)

private lemma sum_replace {m : ℕ} (f : ℝ → ℝ) (x : Fin m → ℝ) (i : Fin m) (v : ℝ) :
    (∑ j, f (Function.update x i v j)) = (∑ j, f (x j))-f (x i)+f v := by
  classical
  change ∑ j, (f ∘ Function.update x i v) j = _
  rw [Function.comp_update,Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  have h := Finset.sum_erase_add Finset.univ (f ∘ x) (Finset.mem_univ i)
  dsimp only [Function.comp_apply] at *
  linarith

private lemma improved {m : ℕ} (x : Fin m → ℝ) (u : ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 u) (i j k : Fin m) (hij : x i < x j)
    (hjk : x j ≤ x k) (hku : x k < u) (hne : j ≠ k) :
    ∃ w : Fin m → ℝ, (∀ i, w i ∈ Set.Icc 0 u) ∧
      (∑ i, w i) = ∑ i, x i ∧ (∑ i, (w i)^2) = ∑ i, (x i)^2 ∧
      (∑ i, (x i)^3) < ∑ i, (w i)^3 := by
  classical
  obtain ⟨a,b,c,ha,hab,hbc,hcu,hs,hq,ht⟩ := triple hij hjk hku
  have hji : j ≠ i := fun h => hij.ne (congrArg x h.symm)
  have hki : k ≠ i := fun h => (hij.trans_le hjk).ne (congrArg x h.symm)
  let w := Function.update (Function.update (Function.update x i a) j b) k c
  have sums (f : ℝ → ℝ) : (∑ t, f (w t)) =
      (∑ t, f (x t))-f (x i)-f (x j)-f (x k)+f a+f b+f c := by
    dsimp only [w]
    simp only [sum_replace,Function.update_of_ne hne.symm,Function.update_of_ne hki,
      Function.update_of_ne hji]
    ring
  refine ⟨w,?_,?_,?_,?_⟩
  · intro t
    have := (hx i).1
    obtain ⟨ht₀, htu⟩ := hx t
    simp only [w, Function.update_apply]
    split_ifs <;> constructor <;> linarith
  · have h := sums id
    simp only [id_eq] at h
    linarith
  · have h := sums (fun y => y^2)
    linarith
  · have h := sums (fun y => y^3)
    linarith

private lemma max_shape {m : ℕ} (hm : 0 < m) {u : ℝ} (input : Fin m → ℝ)
    (hi : ∀ i, input i ∈ Set.Icc 0 u) :
    ∃ (x : Fin m → ℝ) (s : ℝ) (j : Fin m), (∀ i, x i ∈ Set.Icc 0 u) ∧
      (∑ i, x i) = ∑ i, input i ∧ (∑ i, (x i)^2) = ∑ i, (input i)^2 ∧
      (∑ i, (input i)^3) ≤ ∑ i, (x i)^3 ∧ 0 ≤ s ∧ s ≤ x j ∧
      ∀ i, i ≠ j → x i = s ∨ x i = u := by
  classical
  let box := Set.Icc (0 : Fin m → ℝ) (fun _ => u)
  let K := box ∩ {x : Fin m → ℝ | ∑ i, x i = ∑ i, input i} ∩
    {x : Fin m → ℝ | ∑ i, (x i)^2 = ∑ i, (input i)^2}
  have inK : input ∈ K := ⟨⟨⟨fun i => (hi i).1,fun i => (hi i).2⟩,rfl⟩,rfl⟩
  have hcompact : IsCompact K := by
    apply (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)).inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  obtain ⟨x,hx,hmax⟩ := hcompact.exists_isMaxOn ⟨input,inK⟩
    (show ContinuousOn (fun x : Fin m → ℝ => ∑ i, (x i)^3) K by fun_prop)
  have hbox (i : Fin m) : x i ∈ Set.Icc 0 u := ⟨hx.1.1.1 i,hx.1.1.2 i⟩
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image x
    ⟨(⟨0,hm⟩ : Fin m),Finset.mem_univ _⟩
  have hmi (t : Fin m) : x i ≤ x t := hmin t (Finset.mem_univ t)
  have unique (j k : Fin m) (hj : x i < x j ∧ x j < u) (hk : x i < x k ∧ x k < u) : j=k := by
    by_contra hne
    have ordered (a b : Fin m) (ha : x i < x a) (hab : x a ≤ x b) (hb : x b < u)
        (hne : a ≠ b) : False := by
      obtain ⟨w,hw,h1,h2,h3⟩ := improved x u hbox i a b ha hab hb hne
      have hwK : w ∈ K := ⟨⟨⟨fun t => (hw t).1,fun t => (hw t).2⟩,h1.trans hx.1.2⟩,h2.trans hx.2⟩
      exact h3.not_ge (hmax hwK)
    rcases le_total (x j) (x k) with h | h
    · exact ordered j k hj.1 h hk.2 hne
    · exact ordered k j hk.1 h hj.2 (Ne.symm hne)
  by_cases ex : ∃ j, x i < x j ∧ x j < u
  · obtain ⟨j,hj⟩ := ex
    refine ⟨x,x i,j,hbox,hx.1.2,hx.2,hmax inK,(hbox i).1,hmi j,?_⟩
    intro t ht
    by_contra! h
    exact ht (unique t j ⟨(hmi t).lt_of_ne h.1.symm,(hbox t).2.lt_of_ne h.2⟩ hj)
  · refine ⟨x,x i,i,hbox,hx.1.2,hx.2,hmax inK,(hbox i).1,le_rfl,?_⟩
    intro t _
    by_contra! h
    exact ex ⟨t,(hmi t).lt_of_ne h.1.symm,(hbox t).2.lt_of_ne h.2⟩


private lemma canonical {m r : ℕ} {s v u a₁ a₂ a₃ : ℝ} (hu : u = 1/4)
    (hs : 0 ≤ s) (hsv : s ≤ v) (hv : v ≤ u)
    (h1 : r*s+v+(m-1-r : ℕ)*u=a₁)
    (h2 : r*s^2+v^2+(m-1-r : ℕ)*u^2=a₂)
    (h3 : a₃ ≤ r*s^3+v^3+(m-1-r : ℕ)*u^3) : candidate m r a₁ a₂ a₃ := by
  subst u
  by_cases hr : r=0
  · subst r
    simp only [Nat.cast_zero,zero_mul,zero_add] at h1 h2 h3
    have e : a₁-(m-1-0 : ℕ)*(1/4:ℝ) = v := by linarith
    simp only [candidate,Nat.cast_zero,zero_add,mul_zero,zero_mul,add_zero,div_zero,
      Real.sqrt_zero,sub_zero,div_one,e]
    exact ⟨hs.trans hsv,le_rfl,hv,h1,h2,h3⟩
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hp : (r:ℝ)+1 ≠ 0 := by positivity
  let z : ℝ := (m-1-r : ℕ)
  have ea : a₁-z*(1/4) = r*s+v := by dsimp [z]; linarith
  have eb : a₂-z*(1/4)^2 = r*s^2+v^2 := by dsimp [z]; linarith
  have ed : (((r+1:ℝ)*(r*s^2+v^2)-(r*s+v)^2)/r) = (v-s)^2 := by
    field_simp; ring
  have el : (r*s+v-(v-s))/(r+1)=s := (div_eq_iff hp).mpr (by ring)
  have ev : (r*s+v+r*(v-s))/(r+1)=v := (div_eq_iff hp).mpr (by ring)
  dsimp [z] at ea eb
  simp only [candidate, ea, eb, ed, Real.sqrt_sq (sub_nonneg.mpr hsv), el, ev]
  exact ⟨hs,hsv,hv,h1,h2,h3⟩

private lemma count_shape {m : ℕ} {u s : ℝ} (x : Fin m → ℝ) (j : Fin m)
    (h : ∀ i, i ≠ j → x i = s ∨ x i = u) :
    ∃ r : Fin m, ∀ f : ℝ → ℝ, (∑ i, f (x i)) =
      r.val*f s+f (x j)+(m-1-r.val : ℕ)*f u := by
  classical
  let A := Finset.univ.erase j
  let lower := fun i => x i = s
  have hc := Finset.card_filter_add_card_filter_not (s := A) lower
  have hsize : A.card = m - 1 := by simp [A]
  have hm := j.isLt
  let r := (A.filter lower).card
  have hupper : (A.filter (fun i => ¬ lower i)).card = m - 1 - r := by
    dsimp [r]
    omega
  refine ⟨⟨r, by dsimp [r]; omega⟩, fun f => ?_⟩
  rw [← Finset.sum_erase_add Finset.univ (fun i => f (x i)) (Finset.mem_univ j)]
  have values (i) (hi : i ∈ A) : f (x i) = if lower i then f s else f u := by
    split_ifs with e
    · exact congrArg f e
    · exact congrArg f ((h i (Finset.mem_erase.mp hi).1).resolve_left e)
  change (∑ i ∈ A, f (x i)) + f (x j) = _
  rw [Finset.sum_congr rfl values, Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, hupper]
  dsimp [r]
  ring

private lemma realize {m : ℕ} (r : Fin m) {l v u : ℝ}
    (hl : 0 ≤ l) (hlv : l ≤ v) (hvu : v ≤ u) :
    ∃ x : Fin m → ℝ, (∀ i, x i ∈ Set.Icc 0 u) ∧ ∀ f : ℝ → ℝ,
      (∑ i, f (x i)) = r.val*f l+f v+(m-1-r.val : ℕ)*f u := by
  classical
  let I := Fin r.val ⊕ (Unit ⊕ Fin (m-1-r.val))
  have hr := r.isLt
  have hI : Fintype.card (Fin m) = Fintype.card I := by
    simp only [I,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit]
    omega
  let e := Fintype.equivOfCardEq hI
  let y : I → ℝ := Sum.elim (fun _ => l) (Sum.elim (fun _ => v) (fun _ => u))
  refine ⟨fun i => y (e i),?_,fun f => ?_⟩
  · intro i
    change y (e i) ∈ Set.Icc 0 u
    generalize e i = w
    rcases w with a | (_ | b)
    · exact ⟨hl,hlv.trans hvu⟩
    · exact ⟨hl.trans hlv,hvu⟩
    · exact ⟨hl.trans (hlv.trans hvu),le_rfl⟩
  · calc
      _ = ∑ i : I, f (y i) := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by
        simp [I,y,Fintype.sum_sum_type]
        ring

end OMA.S_mo_301126
open OMA.S_mo_301126 in
theorem OMA.solution : type_of% @OMA.S_mo_301126.main := by
  intro m hm a₁ a₂ a₃ _ _ _
  constructor
  · rintro ⟨input,hi,h1,h2,h3⟩
    obtain ⟨x,s,j,hbox,hsum,hsq,hcube,hs,hsv,hshape⟩ := max_shape hm input hi
    obtain ⟨r,hr⟩ := count_shape x j hshape
    refine ⟨r,canonical (u := 1/4) rfl hs hsv (hbox j).2 ?_ ?_ ?_⟩
    · exact (hr id).symm.trans (hsum.trans h1)
    · exact (hr (fun t => t^2)).symm.trans (hsq.trans h2)
    · exact (h3.trans hcube).trans_eq (hr (fun t => t^3))
  · rintro ⟨r,hr⟩
    unfold candidate at hr
    dsimp only at hr
    obtain ⟨hl,hlv,hvu,h1,h2,h3⟩ := hr
    obtain ⟨x,hx,he⟩ := realize r hl hlv hvu
    exact ⟨x,hx,(he id).trans h1,(he (fun t => t^2)).trans h2,
      h3.trans_eq (he (fun t => t^3)).symm⟩

