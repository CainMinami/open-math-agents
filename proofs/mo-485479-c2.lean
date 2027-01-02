import OMAStatements.S_mo_485479_c2

open OMA.S_mo_485479_c2

namespace Angular
variable {V : Type} {G : SimpleGraph V} {p q r : V → ℂ}

lemma norm_dir {z : ℂ} (hz : z ≠ 0) : ‖unitDir z‖ = 1 := by
  simp [unitDir, hz]

lemma nz {z : ℂ} (hz : z ≠ 0) : unitDir z ≠ 0 := by
  exact div_ne_zero hz (by simp [hz])

lemma recover (z : ℂ) : (‖z‖ : ℂ) * unitDir z = z := by
  by_cases h : z = 0
  · simp [h]
  exact mul_div_cancel₀ _ (by simp [h] : (‖z‖ : ℂ) ≠ 0)

lemma rev (z : ℂ) : unitDir (-z) = -unitDir z := by
  simp [unitDir, neg_div]

lemma ray {z k : ℂ} {t : ℝ} (hk : ‖k‖ = 1) (ht : 0 < t) :
    unitDir (k * (t • z)) = k * unitDir z := by
  rw [Complex.real_smul, unitDir, norm_mul, hk, one_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_mul,
    mul_div_assoc, mul_div_mul_left _ _ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0)]
  rfl

lemma cell_convex (G : SimpleGraph V) (r : V → ℂ) : Convex ℝ (cell G r) := by
  intro x hx y hy a b ha hb hab v u h
  obtain ⟨t, ht, et⟩ := hx v u h
  obtain ⟨s, hs, es⟩ := hy v u h
  refine ⟨a*t+b*s, ?_, ?_⟩
  · rcases (show 0 < a ∨ 0 < b by by_contra! h; linarith) with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h ht) (mul_nonneg hb hs.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha ht.le) (mul_pos h hs)
  · simp only [Pi.add_apply, Pi.smul_apply, add_sub_add_comm, ← smul_sub, et, es,
      add_smul, mul_smul]

noncomputable def signs (G : SimpleGraph V) (q : V → ℂ) (v u w : V) : Bool := by
  classical
  exact decide (G.Adj v u ∧ G.Adj v w ∧ 0 ≤ (turn q v u w).im)

lemma same_turn (hq : q ∈ fiber G p) (hr : r ∈ fiber G p)
    (hs : signs G q = signs G r) (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w) :
    turn q v u w = turn r v u w := by
  have hn : ∀ x ∈ fiber G p, Complex.normSq (turn x v u w) = 1 := by
    intro x hx
    rw [Complex.normSq_eq_norm_sq, turn, norm_div,
      norm_dir (sub_ne_zero.mpr (hx.1 v w hw)), norm_dir (sub_ne_zero.mpr (hx.1 v u hu))]
    norm_num
  have he := (hq.2 v u w hu hw).trans (hr.2 v u w hu hw).symm
  have h := congrFun (congrFun (congrFun hs v) u) w
  simp [signs, hu, hw] at h
  have e := (hn q hq).trans (hn r hr).symm
  rw [Complex.normSq_apply, Complex.normSq_apply, he] at e
  apply Complex.ext he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (turn q v u w).im ^ 2 =
      (turn r v u w).im ^ 2 by nlinarith) with h' | h'
  · exact h'
  by_cases h0 : 0 ≤ (turn q v u w).im
  · linarith [h.mp h0]
  · linarith [mt h.mpr h0]

lemma from_branch (hr : r ∈ fiber G p) (hq : q ∈ branch G r) :
    q ∈ fiber G p ∧ signs G q = signs G r := by
  obtain ⟨k, hk, hc, hx⟩ := hq
  have kn (v : V) : k v ≠ 0 := norm_ne_zero_iff.mp (by rw [hk]; norm_num)
  have edge (v u : V) (h : G.Adj v u) :
      unitDir (q u - q v) = k v * unitDir (r u - r v) := by
    obtain ⟨t, ht, et⟩ := hx v u h
    change q u / k u - q v / k v = _ at et
    rw [← hc v u h, ← sub_div] at et
    rw [show q u - q v = k v * (t • (r u - r v)) by
          rw [← et, mul_div_cancel₀ _ (kn v)], ray (hk v) ht]
  have eq (v u w : V) (hu : G.Adj v u) (hw : G.Adj v w) :
      turn q v u w = turn r v u w := by
    rw [turn, edge v w hw, edge v u hu, mul_div_mul_left _ _ (kn v)]
    rfl
  refine ⟨⟨?_, fun v u w hu hw => by rw [eq v u w hu hw, hr.2 v u w hu hw]⟩, ?_⟩
  · intro v u h e
    have he := edge v u h
    have hn := mul_ne_zero (kn v) (nz (sub_ne_zero.mpr (hr.1 v u h)))
    exact hn (he.symm.trans (by simp [e, unitDir]))
  · funext v u w
    by_cases hu : G.Adj v u
    · by_cases hw : G.Adj v w
      · simp [signs, eq v u w hu hw]
      · simp [signs, hw]
    · simp [signs, hu]

lemma to_branch (hq : q ∈ fiber G p) (hr : r ∈ fiber G p)
    (hs : signs G q = signs G r) : q ∈ branch G r := by
  classical
  have local_rot (v : V) : ∃ k : ℂ, ‖k‖ = 1 ∧ ∀ u, G.Adj v u →
      unitDir (q u - q v) = k * unitDir (r u - r v) := by
    by_cases hv : ∃ u, G.Adj v u
    · obtain ⟨u, hu⟩ := hv
      have hq' := sub_ne_zero.mpr (hq.1 v u hu)
      have hr' := sub_ne_zero.mpr (hr.1 v u hu)
      refine ⟨unitDir (q u - q v) / unitDir (r u - r v), ?_, ?_⟩
      · rw [norm_div, norm_dir hq', norm_dir hr', div_one]
      · intro w hw
        have e := same_turn hq hr hs v u w hu hw
        unfold turn at e
        rw [(div_eq_iff (nz hq')).mp e]
        ring
    · exact ⟨1, norm_one, fun u h => (hv ⟨u,h⟩).elim⟩
  choose k hk edge using local_rot
  have hc (v u : V) (h : G.Adj v u) : k v = k u := by
    have e := edge u v h.symm
    rw [← neg_sub (q u), ← neg_sub (r u), rev, rev, mul_neg, neg_inj] at e
    exact mul_right_cancel₀ (nz (sub_ne_zero.mpr (hr.1 v u h))) ((edge v u h).symm.trans e)
  refine ⟨k, hk, hc, ?_⟩
  intro v u h
  have hq' := norm_pos_iff.mpr (sub_ne_zero.mpr (hq.1 v u h))
  have hr' := norm_pos_iff.mpr (sub_ne_zero.mpr (hr.1 v u h))
  refine ⟨‖q u - q v‖ / ‖r u - r v‖, div_pos hq' hr', ?_⟩
  change q u / k u - q v / k v = _
  rw [← hc v u h, ← sub_div, div_eq_iff (norm_ne_zero_iff.mp (by rw [hk]; norm_num)),
      Complex.real_smul, Complex.ofReal_div]
  calc
    _ = (‖q u - q v‖ : ℂ) * unitDir (q u - q v) := (recover _).symm
    _ = _ := by rw [edge v u h, unitDir]; ring

end Angular

open Angular

theorem OMA.solution : type_of% @OMA.S_mo_485479_c2.main := by
  classical
  intro V _ G p hp
  have hp' : p ∈ fiber G p := ⟨hp, fun _ _ _ _ _ => rfl⟩
  let I := ↥(signs G '' fiber G p)
  have exists_rep (i : I) : ∃ r ∈ fiber G p, signs G r = i.val := i.property
  choose rep good code using exists_rep
  have mem (q : V → ℂ) (hq : q ∈ fiber G p) : ∃ i : I, q ∈ branch G (rep i) := by
    let i : I := ⟨signs G q, q, hq, rfl⟩
    exact ⟨i, to_branch hq (good i) (code i).symm⟩
  obtain ⟨i₀, _⟩ := mem p hp'
  refine ⟨Set.range rep, Set.finite_range rep, ⟨rep i₀, i₀, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact good i
  · intro r _
    exact ⟨fun _ _ _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩, cell_convex G r⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    apply Set.disjoint_left.mpr
    intro q hi hj
    have ei := (from_branch (good i) hi).2.trans (code i)
    have ej := (from_branch (good j) hj).2.trans (code j)
    exact h (congrArg rep (Subtype.ext (ei.symm.trans ej)))
  · ext q
    simp only [Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := mem q h
      exact ⟨rep i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      exact (from_branch (good i) hi).1
