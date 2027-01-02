import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1
import Mathlib

section
variable {n : ℕ} (G : Finset (Finset (Fin n)))

private noncomputable def F (x : Fin n → ℝ) : ℝ :=
  54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3

private noncomputable def d_w (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b

private noncomputable def L_w (w v : Fin n → ℝ) : ℝ :=
  ∑ j, v j * (18 * d_w G w j + 5 * w j ^ 2)

private noncomputable def Q_w (w v : Fin n → ℝ) : ℝ :=
  18 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + 5 * ∑ i, w i * v i ^ 2

private lemma sum_edge_linear_eq (w v : Fin n → ℝ) :
    (∑ e ∈ G, ∑ a ∈ e, v a * ∏ b ∈ e.erase a, w b) = ∑ j, v j * d_w G w j := by
  simp only [d_w, Finset.mul_sum]
  exact Finset.sum_comm' (by simp)

private lemma F_expand (h3 : ∀ e ∈ G, e.card = 3) (w v : Fin n → ℝ) (t : ℝ) :
    F G (fun i => w i + t * v i) =
      F G w + 3 * t * L_w G w v + 3 * t ^ 2 * Q_w G w v + t ^ 3 * F G v := by
  have hE : ∀ e ∈ G, (∏ i ∈ e, (w i + t * v i)) =
      (∏ i ∈ e, w i) + t * (∑ a ∈ e, v a * ∏ b ∈ e.erase a, w b)
      + t ^ 2 * (∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + t ^ 3 * (∏ i ∈ e, v i) := fun e he => by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (h3 e he)
    simp [hab, hac, hbc, Finset.erase_insert_of_ne]
    ring
  have hC : ∀ i, (w i + t * v i) ^ 3 =
      w i ^ 3 + 3 * t * (v i * w i ^ 2) + 3 * t ^ 2 * (w i * v i ^ 2) + t ^ 3 * v i ^ 3 :=
    fun i => by ring
  have hL : ∀ j, v j * (18 * d_w G w j + 5 * w j ^ 2) =
      18 * (v j * d_w G w j) + 5 * (v j * w j ^ 2) := fun j => by ring
  unfold F Q_w L_w
  rw [Finset.sum_congr rfl hE]
  simp only [hC, hL, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_edge_linear_eq]
  ring

private lemma L_w_self (h3 : ∀ e ∈ G, e.card = 3) (w : Fin n → ℝ) : L_w G w w = F G w := by
  have h1 : ∑ j, w j * d_w G w j = 3 * ∑ e ∈ G, ∏ i ∈ e, w i := by
    rw [← sum_edge_linear_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_congr rfl fun a => Finset.mul_prod_erase e w]
    simp [h3 e he]
  have h2 : ∀ j, w j * (18 * d_w G w j + 5 * w j ^ 2) =
      18 * (w j * d_w G w j) + 5 * w j ^ 3 := fun j => by ring
  simp only [L_w, F, h2, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  ring

private lemma edge_quad_pair (h3 : ∀ e ∈ G, e.card = 3) (w : Fin n → ℝ) {p q : Fin n}
    (hpq : p ≠ q) :
    (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a,
        ((if b = p then (1 : ℝ) else 0) - if b = q then 1 else 0)) =
      -(∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c) := by
  rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  replace he := h3 e he
  split_ifs with h
  · obtain ⟨hp, hq⟩ := h
    replace hq : q ∈ e.erase p := Finset.mem_erase.2 ⟨hpq.symm, hq⟩
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (show ((e.erase p).erase q).card = 1 by
      simp [Finset.card_erase_of_mem, hp, hq, he])
    have h := hr ▸ Finset.mem_singleton_self r
    simp only [Finset.mem_erase] at h
    have he' : e = {p, q, r} := by rw [← hr, Finset.insert_erase hq, Finset.insert_erase hp]
    rw [hr, he']
    simp [hpq, hpq.symm, h.1, h.2.1, Ne.symm h.1, Ne.symm h.2.1, Finset.erase_insert_of_ne]
  · rw [neg_zero]
    refine Finset.sum_eq_zero fun a ha => mul_eq_zero_of_right _ (by_contra fun hc => ?_)
    have : e.erase a = {p, q} := Finset.eq_of_subset_of_card_le (fun b hb => by
      by_contra hb'
      simp at hb'
      exact Finset.prod_ne_zero_iff.1 hc b hb (by simp [hb'])) (by simp [ha, he, hpq])
    exact h (by simpa [this, Finset.insert_subset_iff] using Finset.erase_subset a e)

end

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1.H1 :=
  by
  intro n G h3 w hw hmax hstab
  have h1 : ∀ j, 18 * d_w G w j + 5 * w j ^ 2 ≤ F G w := by
    intro j
    by_contra hlt
    set v : Fin n → ℝ := fun i => (if i = j then (1 : ℝ) else 0) - w i with hv
    have hLv : 0 < L_w G w v := by
      rw [show L_w G w v = 18 * d_w G w j + 5 * w j ^ 2 - L_w G w w by simp [L_w, v, sub_mul],
        L_w_self G h3]
      exact sub_pos.2 (not_le.1 hlt)
    have hc : Filter.Tendsto (fun t => 3 * L_w G w v + 3 * t * Q_w G w v + t ^ 2 * F G v)
        (nhds 0) (nhds (3 * L_w G w v)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨t, ⟨h5, h6⟩, h7 : 0 < t⟩ := ((((hc.eventually_const_lt (mul_pos three_pos hLv)).and
      (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    have hx : (fun i => w i + t * v i) ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, v, hw.2]⟩
      dsimp only [v]
      split_ifs <;> nlinarith [hw.1 i]
    have h : F G (fun i => w i + t * v i) ≤ F G w := hmax _ hx
    rw [F_expand G h3] at h
    linarith [mul_pos h7 h5]
  have hess : ∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∀ i, w i = 0 → v i = 0) → v ≠ 0 →
      Q_w G w v < 0 := by
    intro v hv_sum hv_supp hv_ne
    have : ∀ᶠ t in nhds (0 : ℝ), ∀ i, |t * v i| ≤ w i := by
      refine Filter.eventually_all.2 fun i => ?_
      rcases (hw.1 i).eq_or_lt with h | h
      · simp [hv_supp i h.symm, ← h]
      · exact (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_le_const h
    obtain ⟨t, h5, h7 : 0 < t⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    have hm : ∀ s : ℝ, |s| = t → (fun i => w i + s * v i) ∈ stdSimplex ℝ (Fin n) := fun s hs => by
      refine ⟨fun i => ?_, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, hw.2]⟩
      have : |s * v i| ≤ w i := by simpa [abs_mul, hs, abs_of_pos h7] using h5 i
      linarith [neg_abs_le (s * v i)]
    have hlt := hstab _ (hm t (abs_of_pos h7)) _ (hm (-t) (by simp [abs_of_pos h7]))
      (fun i => by ring) fun h => hv_ne (funext fun i =>
        (mul_eq_zero.1 (show t * v i = 0 by linarith [congrFun h i])).resolve_left h7.ne')
    change F G _ + F G _ < 2 * F G w at hlt
    rw [F_expand G h3, F_expand G h3] at hlt
    nlinarith [pow_pos h7 2]
  refine ⟨h1, fun j hwj => ?_, hess, fun p q hpq hwp hwq => ?_⟩
  · have hz : ∑ i, w i * (F G w - (18 * d_w G w i + 5 * w i ^ 2)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2, one_mul]
      exact sub_eq_zero.2 (L_w_self G h3 w).symm
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw.1 i) (sub_nonneg.2 (h1 i))).1 hz j (Finset.mem_univ j)
    show 18 * d_w G w j + 5 * w j ^ 2 = F G w
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · have hQ := hess (fun i => (if i = p then (1 : ℝ) else 0) - if i = q then 1 else 0) (by simp)
      (fun i hwi => by
        simp [show i ≠ p by rintro rfl; linarith, show i ≠ q by rintro rfl; linarith])
      fun h => by simpa [hpq] using congrFun h p
    unfold Q_w at hQ
    rw [edge_quad_pair G h3 w hpq, Fintype.sum_eq_add p q hpq fun i hi => by simp [hi]] at hQ
    simp [hpq, hpq.symm] at hQ
    linarith
