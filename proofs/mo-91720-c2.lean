import OMAStatements.S_mo_91720_c2
open Set Filter Topology OMA.S_mo_91720_c2

private lemma left_min {f : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt f d z)
    (hm : ∀ᶠ s in 𝓝[<] z, f z ≤ f s) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [hm, self_mem_nhdsWithin] with s hs hz
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs) (sub_nonpos.mpr (le_of_lt hz))

private lemma line_min (f F : ℝ → ℝ) (z d q : ℝ)
    (hf : ∀ s, HasDerivAt f (F s) s) (hd : HasDerivAt F d z)
    (hm : IsLocalMin f z) : 0 ≤ d - q * F z := by
  have hz := hm.hasDerivAt_eq_zero (hf z)
  rw [hz, mul_zero, sub_zero]
  by_contra! h
  have neg := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2.eventually
    (gt_mem_nhds h)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp neg
  have ev : ∀ᶠ s in 𝓝[>] z, f z ≤ f s :=
    (show ∀ᶠ s in 𝓝 z, f z ≤ f s from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, zs, sb⟩ := (ev.and (Ioo_mem_nhdsGT (show z < b from hb))).exists
  obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope f F zs
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hn : slope F z c < 0 := hsub ⟨hc.1,hc.2.trans sb⟩
  rw [slope_def_field, hz, sub_zero, eq] at hn
  exact hn.not_ge (div_nonneg (div_nonneg (sub_nonneg.mpr hs)
    (sub_nonneg.mpr zs.le)) (sub_nonneg.mpr hc.1.le))

private lemma estimate (C K x r q k B U E e : ℝ) (hc : 0 ≤ C)
    (hr : 1 ≤ r) (hq : |q| ≤ C) (hk : k ≤ K) (hb : B ≤ C)
    (he : 0 < e) (hv : E * U + e * (x^2 + r) < 0) :
    E * (k * U) - (|K| + C^2 + C + 4) * E * U >
      e * (2 - q * (2*x) + B) := by
  have hs : q^2 ≤ C^2 := by simpa using pow_le_pow_left₀ (abs_nonneg q) hq 2
  have h1 : 2 - q * (2*x) + B ≤ (C^2 + C + 4) * (x^2 + r) := by
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ x^2 + r by nlinarith)
      (show 0 ≤ C^2 + C + 3 by positivity)
    nlinarith only [hm, hs, hb, hr, sq_nonneg (x+q)]
  have hu : E * U < 0 := by nlinarith [mul_pos he (show 0 < x^2 + r by nlinarith)]
  have h2 := mul_le_mul_of_nonpos_right (hk.trans (le_abs_self K)) hu.le
  have h3 := mul_lt_mul_of_pos_left hv (show 0 < C^2 + C + 4 by positivity)
  linarith only [h2,h3,mul_le_mul_of_nonneg_left h1 he.le]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_91720_c2.main := by
  intro n r a b D q w k u ut ux uxx g h cr sr compact low reg _ _ _ bounds cu _
    dt dx dy slab pde bc init T X Y hT hY
  obtain ⟨C,hC,bd⟩ := bounds
  obtain ⟨K,M,sl⟩ := slab T hT
  let A := |K| + C^2 + C + 4
  let E := fun t : ℝ => Real.exp (-A * t)
  have ep (t) : 0 < E t := Real.exp_pos _
  by_contra! bad
  have neg := mul_neg_of_pos_of_neg (ep T) bad
  have hp : 0 < X^2 + r Y := by nlinarith [low Y hY]
  let e := -(E T * u (T,X,Y)) / (2 * (X^2 + r Y))
  have he : 0 < e := div_pos (neg_pos.mpr neg) (by positivity)
  let v := fun p : P n => E p.1 * u p + e * (p.2.1^2 + r p.2.2)
  have start : v (T,X,Y) < 0 := by
    change E T * u (T,X,Y) + e * (X^2 + r Y) < 0
    have eq : e * (2 * (X^2 + r Y)) = -(E T * u (T,X,Y)) :=
      div_mul_cancel₀ _ (by positivity)
    linarith
  let R := max |X| (|M| / e + 1)
  have hx : |X| ≤ R := le_max_left _ _
  have vc : Continuous v := by
    have hu := cu.continuous
    have hr := cr.continuous
    unfold v E
    fun_prop
  obtain ⟨⟨t,x,y⟩,⟨ht,hx',hy⟩,mn⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod compact)).exists_isMinOn
      ⟨(T,X,Y), ⟨hT,le_rfl⟩, abs_le.mp hx,hY⟩ vc.continuousOn
  change t ∈ Icc 0 T at ht
  change r y ≤ D at hy
  have hv : v (t,x,y) < 0 :=
    lt_of_le_of_lt (mn (show (T,X,Y) ∈ _ from ⟨⟨hT,le_rfl⟩,abs_le.mp hx,hY⟩)) start
  have minimum (s : ℝ) (hs : s ∈ Icc 0 T) (z : ℝ) (l : OMA.S_mo_91720_c2.Y n) (hl : r l ≤ D) :
      v (t,x,y) ≤ v (s,z,l) := by
    by_cases hz : |z| ≤ R
    · exact mn (show (s,z,l) ∈ _ from ⟨hs,abs_le.mp hz,hl⟩)
    have far : |M| / e + 1 < |z| := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge hz)
    have fz : |M| ≤ |z| * e := (div_le_iff₀ he).mp (by linarith)
    have ez : |z| ≤ z^2 + r l := by nlinarith [sq_abs z, low l hl, sq_nonneg (|z|-1)]
    have es : E s ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold A; positivity)) hs.1)
    have eu := mul_le_mul_of_nonneg_left
      (show -|M| ≤ u (s,z,l) from le_trans (neg_le_neg (le_abs_self M)) (sl s hs z l hl).2)
      (ep s).le
    apply hv.le.trans
    change 0 ≤ E s * u (s,z,l) + e * (z^2 + r l)
    linarith only [fz,eu,mul_le_mul_of_nonneg_right ez he.le,
      mul_le_mul_of_nonneg_right es (abs_nonneg M)]
  have tp : 0 < t := by
    by_contra! ht0
    have et := le_antisymm ht0 ht.1
    have ini : 0 ≤ u (t,x,y) := et.symm ▸ init x y hy
    exact hv.not_ge (add_nonneg (mul_nonneg (ep t).le ini)
      (mul_nonneg he.le (add_nonneg (sq_nonneg x) (zero_le_one.trans (low y hy)))))
  have interior : r y < D := by
    by_contra! hy'
    have eq := le_antisymm hy hy'
    obtain ⟨d,hd,dr⟩ := reg y eq
    have inside : ∀ᶠ s in 𝓝[<] (0 : ℝ), r (y + s • a y) ≤ D := by
      filter_upwards [(hasDerivAt_iff_tendsto_slope_left_right.mp dr).1.eventually
        (lt_mem_nhds hd), self_mem_nhdsWithin] with s hs hlt
      rw [slope_def_field] at hs
      simp only [zero_smul, add_zero, eq, sub_zero] at hs
      have hn := (lt_div_iff_of_neg (show s < 0 from hlt)).mp hs
      linarith
    have der := ((bc t x y tp eq).const_mul (E t)).add
      ((dr.const_add (x^2)).const_mul e)
    have hm : ∀ᶠ s in 𝓝[<] (0 : ℝ), v (t,x,y + (0 : ℝ) • a y) ≤
        v (t,x,y + s • a y) := by
      simp only [zero_smul, add_zero]
      exact inside.mono fun s hs => minimum t ht x _ hs
    have hn := left_min der hm
    linarith [mul_pos he hd]
  let p : P n := (t,x,y)
  have time : E t * (-A * 1) * u p + E t * ut p ≤ 0 := by
    have der := ((((hasDerivAt_id' t).const_mul (-A)).exp.mul
      (dt t x y)).add_const (e * (x^2 + r y)))
    apply left_min der
    filter_upwards [Ioo_mem_nhdsLT tp] with s hs
    exact minimum s ⟨hs.1.le,hs.2.le.trans ht.2⟩ x y hy
  have axial : 0 ≤ E t * uxx p + e * 2 - q (x,y) * (E t * ux p + e * (2*x)) := by
    apply line_min (fun s => v (t,s,y)) (fun s => E t * ux (t,s,y) + e * (2*s)) x
    · intro s
      have ds : HasDerivAt (fun z : ℝ => z^2) (2*s) s := by
        have dh := (hasDerivAt_id' s).pow 2
        norm_num at dh
        exact dh
      exact ((dx t s y).1.const_mul (E t)).add ((ds.add_const (r y)).const_mul e)
    · have ds : HasDerivAt (fun z : ℝ => 2*z) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      exact ((dx t x y).2.const_mul (E t)).add (ds.const_mul e)
    · exact Eventually.of_forall fun s => minimum t ht s y hy
  have transverse : 0 ≤ E t * (∑ i, (h p i - w (x,y) i * g p i)) +
      e * (∑ i, (b y i - w (x,y) i * a y i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    let L := fun z : ℝ => y + z • (Pi.single i (1 : ℝ) : OMA.S_mo_91720_c2.Y n)
    let F := fun s => E t * g (t,x,L s) i + e * a (L s) i
    have df (s) : HasDerivAt (fun z => v (t,x,L z)) (F s) s :=
      (((dy t x y i s).1).const_mul (E t)).add
        ((((sr y i s).1).const_add (x^2)).const_mul e)
    have dF : HasDerivAt F (E t * h (t,x,L 0) i + e * b (L 0) i) 0 :=
      (((dy t x y i 0).2).const_mul (E t)).add (((sr y i 0).2).const_mul e)
    have l0 : L 0 = y := by simp [L]
    have lm : IsLocalMin (fun z => v (t,x,L z)) 0 := by
      have lc : Continuous L := by unfold L; fun_prop
      have lt : r (L 0) < D := by rw [l0]; exact interior
      filter_upwards [((cr.continuous.comp lc).continuousAt (x := 0)).eventually
        (gt_mem_nhds lt)] with s hs
      change v (t,x,L 0) ≤ v (t,x,L s)
      rw [l0]
      exact minimum t ht x _ (le_of_lt hs)
    have line := line_min _ F 0 _ (w (x,y) i) df dF lm
    simp only [F,l0] at line
    unfold p
    linarith only [line]
  obtain ⟨hq,_,hb⟩ := bd x y hy
  have strict := estimate C K x (r y) (q (x,y)) (k p) _ (u p) (E t) e
    hC (low y hy) hq (sl t ht x y hy).1 hb he hv
  have eqn := mul_le_mul_of_nonneg_left (pde t x y tp interior) (ep t).le
  unfold p at axial time transverse strict
  unfold A at time
  linarith only [eqn, time, axial, transverse, strict]
