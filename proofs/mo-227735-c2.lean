import OMAStatements.S_mo_227735_c2

open Filter Set OMA.S_mo_227735_c2
open scoped Topology

namespace Transport

abbrev Space := ℝ × ℝ × ℝ

noncomputable def ray (p : ℝ) : Space :=
  p • ((1, 0, 0) : Space) + (1 - p) • ((0, 1, 0) : Space) - (0, 0, 1)

lemma coords (x y t p h : ℝ) :
    (x, y, t) + h • ray p = (x + h*p, y + h*(1-p), t-h) := by
  ext <;> simp [ray, sub_eq_add_neg]

noncomputable def sample (g : ℝ × ℝ → ℝ) (z : Space) (p : ℝ) :=
  g (z.1 + z.2.2 * p, z.2.1 + z.2.2 * (1-p))

variable {g : ℝ × ℝ → ℝ}

lemma optimum (hg : Continuous g) (z : Space) :
    ∃ p ∈ Icc (0 : ℝ) 1, value g z = sample g z p ∧
      ∀ q ∈ Icc (0 : ℝ) 1, sample g z q ≤ sample g z p := by
  apply isCompact_Icc.exists_sSup_image_eq_and_ge (f := sample g z)
    (nonempty_Icc.mpr zero_le_one)
  unfold sample
  fun_prop

lemma bound (hg : Continuous g) (z : Space) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    sample g z p ≤ value g z := by
  obtain ⟨q, _, eq, h⟩ := optimum hg z
  rw [eq]
  exact h p hp

lemma backward (hg : Continuous g) (x y t p h : ℝ) (ht : 0 < t)
    (hp : p ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hlt : h < t) :
    value g ((x,y,t) + h • ray p) ≤ value g (x,y,t) := by
  rw [coords]
  obtain ⟨q, hq, eq, _⟩ := optimum hg (x+h*p, y+h*(1-p), t-h)
  rw [eq]
  let r := (h*p + (t-h)*q)/t
  have hr : r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (add_nonneg (mul_nonneg hh.le hp.1)
        (mul_nonneg (sub_nonneg.mpr hlt.le) hq.1)) ht.le
    · apply (div_le_iff₀ ht).mpr
      nlinarith [mul_le_mul_of_nonneg_left hp.2 hh.le,
        mul_le_mul_of_nonneg_left hq.2 (sub_nonneg.mpr hlt.le)]
  refine le_trans (le_of_eq ?_) (bound hg (x,y,t) hr)
  simp only [sample, r, mul_div_cancel₀ _ ht.ne']
  congr 2 <;> field_simp <;> ring

lemma approach (z v : Space) :
    Tendsto (fun h : ℝ => z + h • v) (𝓝[>] 0) (𝓝 z) := by
  have hc : Continuous (fun h : ℝ => z + h • v) := by fun_prop
  simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

lemma upper (hg : Continuous g) (z : Space) (φ : Space → ℝ) (D : Space →L[ℝ] ℝ)
    (hd : HasFDerivAt φ D z) (hm : IsLocalMax (value g - φ) z) :
    D (0,0,1) ≤ max (D (1,0,0)) (D (0,1,0)) := by
  obtain ⟨p, hp, eq, _⟩ := optimum hg z
  have hd' : HasDerivAt (fun h : ℝ => φ (z + h • ray p)) (D (ray p)) 0 :=
    hd.hasLineDerivAt _
  have hD : 0 ≤ D (ray p) := by
    apply ge_of_tendsto hd'.tendsto_slope_zero_right
    have near : ∀ᶠ w in 𝓝 z, value g w - φ w ≤ value g z - φ z := hm
    filter_upwards [(approach z (ray p)).eventually near, self_mem_nhdsWithin]
      with h hh hpos
    have he : value g z ≤ value g (z + h • ray p) := by
      rw [eq]
      refine le_trans (le_of_eq ?_) (bound hg _ hp)
      obtain ⟨x,y,t⟩ := z
      rw [coords]
      simp only [sample]
      congr 2 <;> ring
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt (show 0 < h from hpos))) (by linarith)
  simp only [ray, map_sub, map_add, map_smul, smul_eq_mul] at hD
  let M := max (D (1,0,0)) (D (0,1,0))
  have h₁ : D (1,0,0) ≤ M := le_max_left _ _
  have h₂ : D (0,1,0) ≤ M := le_max_right _ _
  change D (0,0,1) ≤ M
  linarith [mul_le_mul_of_nonneg_left h₁ hp.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp.2)]

lemma lower (hg : Continuous g) (z : Space) (ht : 0 < z.2.2)
    (φ : Space → ℝ) (D : Space →L[ℝ] ℝ)
    (hd : HasFDerivAt φ D z) (hm : IsLocalMin (value g - φ) z)
    (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : D (ray p) ≤ 0 := by
  have hd' : HasDerivAt (fun h : ℝ => φ (z + h • ray p)) (D (ray p)) 0 :=
    hd.hasLineDerivAt _
  apply le_of_tendsto hd'.tendsto_slope_zero_right
  have near : ∀ᶠ w in 𝓝 z, value g z - φ z ≤ value g w - φ w := hm
  filter_upwards [(approach z (ray p)).eventually near, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with h hh hpos hlt
  have he := backward hg z.1 z.2.1 z.2.2 p h ht hp hpos hlt
  change value g (z + h • ray p) ≤ value g z at he
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (le_of_lt (show 0 < h from hpos))) (by linarith)

end Transport

open Transport

theorem OMA.solution : type_of% @OMA.S_mo_227735_c2.main := by
  intro g hg
  refine ⟨?_, ?_, ?_⟩
  · apply isCompact_Icc.continuous_sSup (f := sample g)
    change Continuous (fun w : Space × ℝ => sample g w.1 w.2)
    unfold sample
    fun_prop
  · intro x y
    obtain ⟨p, _, eq, _⟩ := optimum hg (x,y,0)
    simpa [sample] using eq
  · intro z ht φ D hd
    refine ⟨upper hg z φ D hd, fun hm => max_le ?_ ?_⟩
    · simpa only [ray, map_sub, map_add, map_smul, smul_eq_mul, sub_self, sub_zero, zero_mul, one_mul, add_zero, zero_add, sub_nonpos] using lower hg z ht φ D hd hm 1 (by simp)
    · simpa only [ray, map_sub, map_add, map_smul, smul_eq_mul, sub_self, sub_zero, zero_mul, one_mul, add_zero, zero_add, sub_nonpos] using lower hg z ht φ D hd hm 0 (by simp)
