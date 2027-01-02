import OMAStatements.S_mo_358276_c2

open OMA.S_mo_358276_c2 Finset
noncomputable section
open Classical
variable {n d : ℕ}

private lemma spec (i : Cut n d) : spans i.val (normal i) (offset i) :=
  i.property.2.choose_spec.choose_spec

/- A shattered set realizes opposite sign choices for every candidate dependence.
   Subtracting the two witnesses removes the affine offsets. -/
private lemma dimension (s : Finset (Cut n d)) (hs : (chambers n d).Shatters s) :
    s.card ≤ d := by
  have realize (g : s → ℝ) : ∃ x : Point d, ∀ i : s,
      0 < g i ↔ offset i.val < normal i.val x := by
    let t := s.filter fun a => ∃ h : a ∈ s, 0 < g ⟨a,h⟩
    obtain ⟨u, hu, he⟩ := hs (show t ⊆ s from filter_subset _ _)
    obtain ⟨x, _, _, hx⟩ := (mem_filter.mp hu).2
    refine ⟨x, fun i => ?_⟩
    have eq : i.val ∈ s ∩ u ↔ i.val ∈ t := by rw [he]
    simpa [t, i.property, hx] using eq.symm
  have ind : LinearIndependent ℝ (fun i : s => normal i.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    by_contra hj
    obtain ⟨x,hx⟩ := realize g
    obtain ⟨y,hy⟩ := realize (-g)
    have pos (i : s) (hi : g i ≠ 0) : 0 < g i * normal i.val (x - y) := by
      rw [map_sub]
      have h1 := hx i
      have h2 := hy i
      rw [Pi.neg_apply] at h2
      rcases lt_or_gt_of_ne hi with h | h
      · exact mul_pos_of_neg_of_neg h (sub_neg.mpr
          (lt_of_le_of_lt (le_of_not_gt (mt h1.mpr (not_lt.mpr h.le))) (h2.mp (neg_pos.mpr h))))
      · exact mul_pos h (sub_pos.mpr
          (lt_of_le_of_lt (le_of_not_gt (mt h2.mpr (not_lt.mpr (neg_nonpos.mpr h.le)))) (h1.mp h)))
    have hp : 0 < ∑ i : s, g i * normal i.val (x - y) := by
      refine sum_pos' (fun i _ => ?_) ⟨j, mem_univ _, pos j hj⟩
      by_cases h : g i = 0
      · simp [h]
      exact (pos i h).le
    have hz := LinearMap.congr_fun hg (x - y)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hz
    exact hp.ne' hz
  simpa [Form, Point, Module.finrank_linearMap_self] using ind.fintype_card_le_finrank

private lemma countCuts (n d : ℕ) :
    Fintype.card (Cut n d) ≤ ((n+1)^d - (n-1)^d)^d := by
  let B := {p : Grid n d // boundary p}
  let inside (u : Fin d → Fin (n-1)) : {p : Grid n d // ¬ boundary p} :=
    ⟨fun j => ⟨(u j).val + 1, by have := (u j).isLt; omega⟩, by
      rintro ⟨j,h⟩
      change (u j).val + 1 = 0 ∨ (u j).val + 1 = n at h
      have := (u j).isLt
      omega⟩
  have hi : Function.Injective inside := by
    intro u v h
    funext j
    apply Fin.ext
    have eq := congrArg (fun p => (p.val j).val) h
    exact Nat.add_right_cancel (show (u j).val + 1 = (v j).val + 1 from eq)
  have hB : Fintype.card B ≤ (n+1)^d - (n-1)^d := by
    have hin := Fintype.card_le_of_injective inside hi
    have htot := Fintype.card_subtype_compl (α := Grid n d) boundary
    have hle := Fintype.card_subtype_le (α := Grid n d) boundary
    unfold B
    simp only [Grid, Fintype.card_fun, Fintype.card_fin] at hin hle htot ⊢
    omega
  let g (i : Cut n d) (j : Fin d) : B := ⟨i.val j, i.property.1 j⟩
  have hg : Function.Injective g := by
    intro i j h
    exact Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
  apply (Fintype.card_le_of_injective g hg).trans
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left hB d

private lemma upper (hn : 1 ≤ n) (hd : 2 ≤ d) :
    regionCount n d ≤ (d + 1) * ((n + 1) ^ d - (n - 1) ^ d) ^ (d ^ 2) := by
  have hv : (chambers n d).vcDim ≤ d :=
    Finset.sup_le fun s hs => dimension s (mem_shatterer.mp hs)
  have hc := countCuts n d
  have hpos : 0 < (n + 1) ^ d - (n - 1) ^ d :=
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by omega) (by omega))
  apply ((card_le_card_shatterer _).trans card_shatterer_le_sum_vcDim).trans
  calc
    _ ≤ ∑ _k ∈ Iic (chambers n d).vcDim, ((n + 1) ^ d - (n - 1) ^ d) ^ (d ^ 2) := by
      apply sum_le_sum
      intro k hk
      apply (Nat.choose_le_pow _ _).trans
      have hk' := (mem_Iic.mp hk).trans hv
      calc
        _ ≤ (((n + 1) ^ d - (n - 1) ^ d) ^ d) ^ d := by
          apply (Nat.pow_le_pow_left hc k).trans
          exact Nat.pow_le_pow_right (by positivity) hk'
        _ = _ := by rw [← pow_mul, sq]
    _ ≤ _ := by
      rw [sum_const, Nat.card_Iic, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hv)

private lemma pointInBox (u : Fin d → Fin n) :
    ∃ x : Point d, (∀ i : Cut n d, normal i x ≠ offset i) ∧
      ∀ k, ((u k).val : ℝ) < x k ∧ x k < (u k).val + (1 : ℝ) := by
  let U (i : Cut n d) := normal i ⁻¹' ({offset i}ᶜ : Set ℝ)
  have ho (i : Cut n d) : IsOpen (U i) :=
    isClosed_singleton.isOpen_compl.preimage (normal i).continuous_of_finiteDimensional
  have hd (i : Cut n d) : Dense (U i) := by
    have h := LinearMap.surjective_iff_ne_zero.mpr (spec i).1
    have q : IsOpenQuotientMap (normal i) :=
      ⟨h, (normal i).continuous_of_finiteDimensional, (normal i).isOpenMap_of_finiteDimensional h⟩
    exact q.dense_preimage_iff.mpr (dense_compl_singleton _)
  let V (k : Fin d) := {x : Point d | x k ∈ Set.Ioo ((u k).val : ℝ) ((u k).val + (1 : ℝ))}
  have vo : IsOpen (⋂ k, V k) :=
    isOpen_iInter_of_finite fun k => isOpen_Ioo.preimage (continuous_apply k)
  have vn : (⋂ k, V k).Nonempty := by
    refine ⟨fun k => (u k).val + (1 : ℝ)/2, Set.mem_iInter.mpr fun k => ?_⟩
    simp [V]
    norm_num
  obtain ⟨x,hx,hy⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open vo vn
  exact ⟨x, Set.mem_iInter.mp hx, Set.mem_iInter.mp hy⟩

private lemma coordinateCut (hn : 1 ≤ n) (hd : 2 ≤ d) (k : Fin d) (t : Fin (n+1)) :
    ∃ i : Cut n d, ∃ a : ℝ, a ≠ 0 ∧ ∀ x : Point d,
      normal i x - offset i = (x k - t.val) * a := by
  let e (j : Fin d) : Point d := Pi.single j 1
  let p (j : Fin d) : Grid n d := fun l =>
    if l = k then t else if l = j then ⟨n, by omega⟩ else 0
  have hb (j : Fin d) : boundary (p j) := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
    obtain ⟨l,hl⟩ := exists_ne k
    refine ⟨l, ?_⟩
    simp only [p, if_neg hl]
    split <;> simp
  have diff (j : Fin d) (hj : j ≠ k) :
      location (p j) - location (p k) = (n : ℝ) • e j := by
    funext l
    by_cases h : l = k
    · subst l
      simp [p, location, e, Ne.symm hj]
    by_cases h' : l = j <;> simp [location, p, e, h, hj, h']
  have formula (M : Form d) (c : ℝ) (hm : M ≠ 0) (h : ∀ j, M (location (p j)) = c) :
      M (e k) ≠ 0 ∧ ∀ x : Point d, M x - c = (x k - t.val) * M (e k) := by
    have vanish (j : Fin d) (hj : j ≠ k) : M (e j) = 0 := by
      have hz := congrArg M (diff j hj)
      rw [map_sub, h, h, sub_self, map_smul, smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz.symm).resolve_left (by positivity)
    have ev (x : Point d) : M x = x k * M (e k) := by
      have hx : (∑ j, x j • e j) = x := by
        funext l
        simp [Finset.sum_apply, e, Pi.single_apply]
      calc
        _ = M (∑ j, x j • e j) := congrArg M hx.symm
        _ = _ := by
          rw [map_sum, sum_eq_single k]
          · simp
          · intro j _ hj
            simp [vanish j hj]
          · simp
    constructor
    · intro hz
      apply hm
      apply LinearMap.ext
      intro x
      rw [ev x, hz, mul_zero, LinearMap.zero_apply]
    · intro x
      rw [ev, ← h k, ev (location (p k)), sub_mul]
      simp [location, p]
  let L : Form d := LinearMap.proj k
  have hs : spans p L t.val := by
    refine ⟨?_, fun j => by simp [L, location, p], ?_⟩
    · intro h
      have := LinearMap.congr_fun h (e k)
      simp [L, e] at this
    · intro M c hm h x
      obtain ⟨ha,hx⟩ := formula M c hm h
      change M x = c ↔ x k = (t.val : ℝ)
      rw [← sub_eq_zero, hx, mul_eq_zero, or_iff_left ha, sub_eq_zero]
  let i : Cut n d := ⟨p, hb, L, t.val, hs⟩
  exact ⟨i, normal i (e k), formula _ _ (spec i).1 (spec i).2.1⟩

private lemma lower (hn : 1 ≤ n) (hd : 2 ≤ d) : n ^ d ≤ regionCount n d := by
  choose x hx hbox using (pointInBox (n := n) (d := d))
  let f (u : Fin d → Fin n) := univ.filter fun i : Cut n d => offset i < normal i (x u)
  have mem (u : Fin d → Fin n) : f u ∈ chambers n d := by
    refine mem_filter.mpr ⟨mem_univ _, x u, ?_, hx u, fun i => by simp [f]⟩
    intro k
    have h := hbox u k
    have hn' : ((u k).val : ℝ) + 1 ≤ n := by exact_mod_cast (u k).isLt
    exact ⟨lt_of_le_of_lt (by positivity) h.1, h.2.trans_le hn'⟩
  have sep (u v : Fin d → Fin n) (k : Fin d) (h : u k < v k) : f u ≠ f v := by
    obtain ⟨i,a,ha,he⟩ := coordinateCut hn hd k (v k).castSucc
    intro eq
    have same : offset i < normal i (x u) ↔ offset i < normal i (x v) := by
      simpa [f] using (show i ∈ f u ↔ i ∈ f v by rw [eq])
    have same1 : 0 < normal i (x u) - offset i ↔ 0 < normal i (x v) - offset i := by simpa only [sub_pos] using same
    rw [he, he] at same1
    have huv : ((u k).val : ℝ) + 1 ≤ (v k).val := by
      exact_mod_cast (show (u k).val + 1 ≤ (v k).val from h)
    have hu := sub_neg.mpr ((hbox u k).2.trans_le huv)
    have hv := sub_pos.mpr (hbox v k).1
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · exact (mul_neg_of_pos_of_neg hv hneg).not_gt (same1.mp (mul_pos_of_neg_of_neg hu hneg))
    · exact (mul_neg_of_neg_of_pos hu hpos).not_gt (same1.mpr (mul_pos hv hpos))
  have inj : Function.Injective f := by
    intro u v eq
    funext k
    exact le_antisymm (le_of_not_gt fun h => sep v u k h eq.symm)
      (le_of_not_gt fun h => sep u v k h eq)
  have le := Fintype.card_le_of_injective (fun u => (⟨f u, mem u⟩ : ↥(chambers n d)))
    (fun _ _ h => inj (congrArg Subtype.val h))
  simpa [regionCount] using le

open Filter Asymptotics

private lemma logs (hd : 2 ≤ d) (hn : d + 1 ≤ n) :
    ‖Real.log (regionCount n d : ℝ)‖ ≤ ((1 + 2 * d ^ 3 : ℕ) : ℝ) * ‖Real.log (n : ℝ)‖ ∧
    ‖Real.log (n : ℝ)‖ ≤ 1 * ‖Real.log (regionCount n d : ℝ)‖ := by
  have hn1 : 1 ≤ n := by omega
  have hlo : n ≤ regionCount n d := by
    apply le_trans _ (lower hn1 hd)
    simpa using Nat.pow_le_pow_right (n := n) hn1 (show 1 ≤ d by omega)
  have hhi : regionCount n d ≤ n ^ (1 + 2 * d ^ 3) := by
    apply (upper hn1 hd).trans
    have hsq : n + 1 ≤ n ^ 2 := by nlinarith
    calc
      _ ≤ n * ((n ^ 2) ^ d) ^ (d ^ 2) :=
        Nat.mul_le_mul hn (Nat.pow_le_pow_left
          ((Nat.sub_le _ _).trans (Nat.pow_le_pow_left hsq d)) _)
      _ = _ := by rw [← pow_mul, ← pow_mul, pow_add, pow_one]; ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlo' : (n : ℝ) ≤ regionCount n d := by exact_mod_cast hlo
  have hhi' : (regionCount n d : ℝ) ≤ (n : ℝ) ^ (1 + 2 * d ^ 3) := by exact_mod_cast hhi
  rw [Real.norm_of_nonneg (Real.log_nonneg (hn'.trans hlo')),
    Real.norm_of_nonneg (Real.log_nonneg hn'), one_mul]
  refine ⟨?_, Real.log_le_log (by linarith) hlo'⟩
  rw [← Real.log_pow]
  exact Real.log_le_log (by linarith) hhi'

/- In dimension one all cuts are endpoints. -/
private lemma intervalCount (hn : 1 ≤ n) : regionCount n 1 = 1 := by
  have sign (i : Cut n 1) (x y : Point 1)
      (hx : ∀ k, 0 < x k ∧ x k < (n : ℝ)) (hy : ∀ k, 0 < y k ∧ y k < (n : ℝ)) :
      offset i < normal i x ↔ offset i < normal i y := by
    obtain ⟨k,hk⟩ := i.property.1 0
    have ev (z : Point 1) : normal i z = z k * normal i 1 := by
      have he : z = z k • (1 : Point 1) := by
        funext l
        rw [Subsingleton.elim l k]
        simp
      exact (congrArg (normal i) he).trans (map_smul (normal i) (z k) 1)
    rw [← (spec i).2.1 0, ev (location _), ev x, ev y]
    unfold location
    rcases hk with h | h
    · rw [h, Nat.cast_zero, zero_mul, mul_pos_iff_of_pos_left (hx k).1,
        mul_pos_iff_of_pos_left (hy k).1]
    · rw [h]
      rcases lt_trichotomy (normal i 1) 0 with ha | ha | ha
      · exact iff_of_true (mul_lt_mul_of_neg_right (hx k).2 ha)
          (mul_lt_mul_of_neg_right (hy k).2 ha)
      · simp [ha]
      · exact iff_of_false (not_lt.mpr (mul_le_mul_of_nonneg_right (hx k).2.le ha.le))
          (not_lt.mpr (mul_le_mul_of_nonneg_right (hy k).2.le ha.le))
  obtain ⟨x,hx,hbox⟩ := pointInBox (n := n) (d := 1) (fun _ => ⟨0,hn⟩)
  have hcube (k : Fin 1) : 0 < x k ∧ x k < (n : ℝ) := by
    have h : 0 < x k ∧ x k < 1 := by simpa using hbox k
    exact ⟨h.1, h.2.trans_le (by exact_mod_cast hn)⟩
  let s := univ.filter fun i : Cut n 1 => offset i < normal i x
  apply Finset.card_eq_one.mpr
  refine ⟨s, ?_⟩
  ext t
  rw [mem_singleton]
  constructor
  · intro ht
    obtain ⟨y,hy,_,he⟩ := (mem_filter.mp ht).2
    ext i
    rw [he, sign i y x hy hcube]
    simp [s]
  · rintro rfl
    exact mem_filter.mpr ⟨mem_univ _, x, hcube, hx, fun i => by simp [s]⟩

end
open Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_358276_c2.main := by
  refine ⟨fun _ hn => intervalCount hn, ?_⟩
  intro d hd
  refine ⟨fun n hn => ⟨lower hn hd, upper hn hd⟩, ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound ((1 + 2 * d ^ 3 : ℕ) : ℝ)
    filter_upwards [eventually_ge_atTop (d + 1)] with n hn using (logs hd hn).1
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (d + 1)] with n hn using (logs hd hn).2
