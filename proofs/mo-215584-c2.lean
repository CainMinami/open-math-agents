import OMAStatements.S_mo_215584_c2

namespace OMA.S_mo_215584_c2

noncomputable section

variable {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Pt m} {x d : Pt n}

@[simp] private lemma tab_eq {α : Type} (f : Fin n → α) : tab f = f :=
  funext (Vector.get_ofFn f)

private lemma pick_spec (C : Fin n → Pt n) (p : Pt n → Prop) [DecidablePred p] :
    (∃ j, pick C p = C j ∧ p (C j)) ∨ (pick C p = 0 ∧ ∀ j, ¬p (C j)) := by
  unfold pick
  dsimp only
  split
  next h =>
    exact Or.inl ⟨_, rfl, (Finset.mem_filter.mp (Finset.min'_mem _ h)).2⟩
  next h =>
    exact Or.inr ⟨rfl, fun j hj => h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩

private lemma project_apply (a : Pt n →ₗ[ℝ] ℝ) (u v : Pt n) :
    project a u v = v - a v • ((a u)⁻¹ • u) := rfl

private lemma clear_row (a : Pt n →ₗ[ℝ] ℝ) (C : Fin n → Pt n) (j : Fin n) :
    a (project a (pick C (fun v => a v ≠ 0)) (C j)) = 0 := by
  rcases pick_spec C (fun v => a v ≠ 0) with ⟨i, hi, hn⟩ | ⟨hu, h⟩
  · rw [hi, project_apply, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel₀ hn, mul_one, sub_self]
  · have hj : a (C j) = 0 := not_not.mp (h j)
    simp [project_apply, hu, hj]

/- 两个同步不变量保证列空间恰为已处理紧约束的公共核。
   对核中的 d，原坐标 d j 在每次列消元后仍可重构 d。 -/
private lemma columns_spec (A : Matrix (Fin m) (Fin n) ℝ) (b : Pt m) (x : Pt n)
    (l : List (Fin m)) :
    (∀ i ∈ l, row A i x = b i → ∀ j, row A i (columns A b x l j) = 0) ∧
    (∀ d : Pt n, (∀ i ∈ l, row A i x = b i → row A i d = 0) →
      ∑ j, d j • columns A b x l j = d) := by
  induction l with
  | nil =>
    refine ⟨by simp, fun d _ => ?_⟩
    exact (pi_eq_sum_univ' d).symm
  | cons i l ih =>
    rw [columns]
    dsimp only
    split
    next hi =>
      simp only [tab_eq]
      let C := columns A b x l
      let u := pick C (fun v => row A i v ≠ 0)
      constructor
      · intro r hr ha j
        rcases List.mem_cons.mp hr with h | h
        · subst r
          exact clear_row _ C j
        · have hu : row A r u = 0 := by
            rcases pick_spec C (fun v => row A i v ≠ 0) with ⟨s, hs, _⟩ | ⟨hs, _⟩
            · exact (congrArg (row A r) hs).trans (ih.1 r h ha s)
            · change row A r (pick C (fun v => row A i v ≠ 0)) = 0
              rw [hs, map_zero]
          change row A r (project (row A i) u (C j)) = 0
          rw [project_apply, map_sub, map_smul, map_smul, hu, smul_zero, smul_zero,
            sub_zero]
          exact ih.1 r h ha j
      · intro d hd
        have hd' := ih.2 d fun r hr => hd r (List.mem_cons_of_mem _ hr)
        have he := congrArg (project (row A i) u) hd'
        rw [map_sum] at he
        simp only [map_smul] at he
        refine he.trans ?_
        rw [project_apply, hd i (by simp) hi, zero_smul, sub_zero]
    next hi =>
      constructor
      · intro r hr ha j
        rcases List.mem_cons.mp hr with h | h
        · subst r
          exact (hi ha).elim
        · exact ih.1 r h ha j
      · exact fun d hd => ih.2 d fun r hr => hd r (List.mem_cons_of_mem _ hr)

private def tangent (A : Matrix (Fin m) (Fin n) ℝ) (b : Pt m) (x : Pt n) :
    Submodule ℝ (Pt n) where
  carrier := {v | ∀ i, row A i x = b i → row A i v = 0}
  zero_mem' := by intro i _; exact map_zero _
  add_mem' := by
    intro v w hv hw i hi
    rw [map_add, hv i hi, hw i hi, add_zero]
  smul_mem' := by
    intro c v hv i hi
    rw [map_smul, hv i hi, smul_zero]

private lemma dir_spec (A : Matrix (Fin m) (Fin n) ℝ) (b : Pt m) (x : Pt n) :
    direction A b x ∈ tangent A b x ∧ (direction A b x = 0 → tangent A b x = ⊥) := by
  let C := columns A b x (List.finRange m)
  have hc := columns_spec A b x (List.finRange m)
  unfold direction
  rcases pick_spec C (fun v => v ≠ 0) with ⟨j, hj, hn⟩ | ⟨hz, hall⟩
  · change pick C (fun v => v ≠ 0) ∈ tangent A b x ∧ (pick C (fun v => v ≠ 0) = 0 → tangent A b x = ⊥)
    rw [hj]
    exact ⟨fun i hi => hc.1 i (List.mem_finRange i) hi j, fun h => (hn h).elim⟩
  · change pick C (fun v => v ≠ 0) ∈ tangent A b x ∧ (pick C (fun v => v ≠ 0) = 0 → tangent A b x = ⊥)
    rw [hz]
    refine ⟨Submodule.zero_mem _, fun _ => eq_bot_iff.mpr ?_⟩
    intro v hv
    have he : ∑ j, v j • C j = v := hc.2 v (fun i _ hi => hv i hi)
    have hC : ∀ j, C j = 0 := fun j => not_not.mp (hall j)
    rw [Submodule.mem_bot, ← he]
    simp [hC]

private lemma blocking (hb : Bornology.IsBounded (poly A b)) (hx : x ∈ poly A b)
    (hn : d ≠ 0) : ∃ i, 0 < row A i d := by
  by_contra! h
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hp := norm_pos_iff.mpr hn
  let s := (|M| + ‖x‖ + 1) / ‖d‖
  have hs : 0 < s := by unfold s; positivity
  have hy : x + s • d ∈ poly A b := by
    intro i
    rw [map_add, map_smul, smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hs.le (h i))).trans (hx i)
  have hle := (norm_sub_le (x + s • d) x).trans (add_le_add_left (hM _ hy) ‖x‖)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs,
    show s * ‖d‖ = |M| + ‖x‖ + 1 from div_mul_cancel₀ _ hp.ne'] at hle
  linarith [le_abs_self M]

private lemma move_spec (hb : Bornology.IsBounded (poly A b)) (hx : x ∈ poly A b)
    (hd : d ∈ tangent A b x) (hn : d ≠ 0) :
    let t := travel A b x d
    0 < t ∧ x + t • d ∈ poly A b ∧ tangent A b (x + t • d) < tangent A b x := by
  let s := Finset.univ.filter fun i => 0 < row A i d
  let f := fun i => (b i - row A i x) / row A i d
  obtain ⟨i, hi⟩ := blocking hb hx hn
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let t := s.inf' hs f
  have ht : travel A b x d = t := dif_pos hs
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hs f
  have hjp : 0 < row A j d := (Finset.mem_filter.mp hj).2
  have hjx : row A j x < b j :=
    lt_of_le_of_ne (hx j) (fun h => hjp.ne' (hd j h))
  have htp : 0 < t := lt_of_lt_of_eq (div_pos (sub_pos.mpr hjx) hjp) he.symm
  dsimp only
  rw [ht]
  refine ⟨htp, ?_, ?_⟩
  · intro r
    rw [map_add, map_smul, smul_eq_mul, add_comm, ← le_sub_iff_add_le]
    by_cases hr : 0 < row A r d
    · exact (le_div_iff₀ hr).mp
        (Finset.inf'_le f (show r ∈ s from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos htp.le (le_of_not_gt hr)).trans
        (sub_nonneg.mpr (hx r))
  · refine lt_of_le_not_ge ?_ ?_
    · intro v hv r hr
      apply hv r
      rw [map_add, map_smul, hd r hr, smul_zero, add_zero, hr]
    · intro h
      apply hjp.ne'
      apply h hd j
      rw [map_add, map_smul, smul_eq_mul,
        show t * row A j d = b j - row A j x from (eq_div_iff hjp.ne').mp he]
      ring

private lemma extreme_of_bot (hx : x ∈ poly A b) (hz : tangent A b x = ⊥) :
    x ∈ (poly A b).extremePoints ℝ := by
  refine ⟨hx, ?_⟩
  rintro y hy z hz' ⟨s, t, hs, ht, hst, he⟩
  have hmem : y - x ∈ tangent A b x := by
    intro i hi
    have h := congrArg (row A i) he
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hi] at h
    rw [map_sub, hi, sub_eq_zero]
    by_contra hn
    have h1 := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hy i) hn) hs
    have h2 := mul_le_mul_of_nonneg_left (hz' i) ht.le
    linarith [congrArg (fun r : ℝ => r * b i) hst]
  rw [hz, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

private lemma vertex_spec (hb : Bornology.IsBounded (poly A b)) (k : ℕ)
    (hx : x ∈ poly A b) (hk : Module.finrank ℝ (tangent A b x) ≤ k) :
    let v := vertex A b k x
    v.1 ∈ (poly A b).extremePoints ℝ ∧ x - v.1 ∈ tangent A b x ∧ v.2 ≤ 2 * k := by
  induction k generalizing x with
  | zero =>
    have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨extreme_of_bot hx hz, by simp [vertex], by simp [vertex]⟩
  | succ k ih =>
    rw [vertex]
    dsimp only
    obtain ⟨hd, hz⟩ := dir_spec A b x
    split
    next h => exact ⟨extreme_of_bot hx (hz h), by simp, by dsimp; omega⟩
    next h =>
      simp only [tab_eq]
      obtain ⟨_, hy, hlt⟩ := move_spec hb hx hd h
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨he, hdiff, hc⟩ := ih hy (by omega)
      refine ⟨he, ?_, by omega⟩
      have hm := (tangent A b x).sub_mem (hlt.le hdiff)
        ((tangent A b x).smul_mem (travel A b x (direction A b x)) hd)
      rw [add_sub_right_comm, add_sub_cancel_right] at hm
      exact hm

private lemma sums_rescale (c : ℝ) (l : Output n) :
    ((rescale c l).map Prod.fst).sum = c * (l.map Prod.fst).sum ∧
    ((rescale c l).map fun z => z.1 • z.2).sum =
      c • (l.map fun z => z.1 • z.2).sum := by
  induction l with
  | nil => simp [rescale]
  | cons z l ih =>
    rw [show rescale c (z :: l) = (c * z.1, z.2) :: rescale c l from rfl]
    simp only [List.map_cons, List.sum_cons, ih.1, ih.2, mul_add, smul_add, mul_smul,
      and_self]

private lemma singleton_rep (he : x ∈ (poly A b).extremePoints ℝ) :
    Represents A b x [(1, x)] := by
  simp [Represents, he]

private lemma join_rep {v : Pt n} {t : ℝ} {l : Output n}
    (he : v ∈ (poly A b).extremePoints ℝ) (ht : 0 < t)
    (hr : Represents A b (x + t • (x - v)) l) :
    Represents A b x ((t / (1 + t), v) :: rescale (1 / (1 + t)) l) := by
  obtain ⟨hp, hm, hw⟩ := hr
  obtain ⟨h1, h2⟩ := sums_rescale (1 / (1 + t)) l
  have hn : 0 < 1 + t := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨div_nonneg ht.le hn.le, he⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      exact ⟨mul_nonneg (by positivity) (hp u hu).1, (hp u hu).2⟩
  · rw [List.map_cons, List.sum_cons, h1, hm]
    dsimp only
    field_simp
    ring
  · rw [List.map_cons, List.sum_cons, h2, hw]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring

private lemma split_spec (hb : Bornology.IsBounded (poly A b)) (k : ℕ)
    (hx : x ∈ poly A b) (hk : Module.finrank ℝ (tangent A b x) ≤ k) :
    let r := splitPoint A b k x
    Represents A b x r.1 ∧ r.1.length ≤ k + 1 ∧ r.2 ≤ k * (k + 2) := by
  induction k generalizing x with
  | zero =>
    have hz := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨singleton_rep (extreme_of_bot hx hz), by simp [splitPoint], by simp [splitPoint]⟩
  | succ k ih =>
    rw [splitPoint]
    dsimp only
    obtain ⟨he, hd, hc⟩ := vertex_spec hb (k + 1) hx hk
    split
    next h =>
      rw [h] at he
      refine ⟨singleton_rep he, by simp, ?_⟩
      dsimp only
      nlinarith
    next h =>
      simp only [tab_eq]
      obtain ⟨ht, hy, hlt⟩ := move_spec hb hx hd (sub_ne_zero.mpr (Ne.symm h))
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨hr, hl, hcost⟩ := ih hy (by omega)
      refine ⟨join_rep he ht hr, ?_, ?_⟩
      · simp only [List.length_cons, rescale, List.length_map]
        omega
      · nlinarith

end
end OMA.S_mo_215584_c2

open OMA.S_mo_215584_c2

theorem OMA.solution : type_of% @OMA.S_mo_215584_c2.main := by
  intro m n A b x hb hx
  apply split_spec hb n hx
  simpa [Pt] using (tangent A b x).finrank_le
