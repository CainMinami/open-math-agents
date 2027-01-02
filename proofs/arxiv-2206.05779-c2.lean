import OMAStatements.S_arxiv_2206_05779_c2
import Mathlib

namespace KC2_2206_05779

open OMA.S_arxiv_2206_05779_c2

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The translation `z ↦ z + s`. -/
def unip (s : ℝ) : SL2 := ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma unip_apply (s : ℝ) (i j : Fin 2) :
    unip s i j = if i = j then 1 else if i = 0 ∧ j = 1 then s else 0 := by
  fin_cases i <;> fin_cases j <;> simp [unip]

lemma unip_add (a b : ℝ) : unip a * unip b = unip (a + b) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [unip, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma unip_zero : unip 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [unip]

lemma unip_neg (a : ℝ) : unip (-a) = (unip a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, unip_add, neg_add_cancel, unip_zero]

/-- The translations by `AddSubgroup.closure {1, t}` form a subgroup. -/
def H (t : ℝ) : Subgroup SL2 where
  carrier := {g | ∃ s ∈ AddSubgroup.closure ({1, t} : Set ℝ), g = unip s}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, unip_add a b⟩
  one_mem' := ⟨0, zero_mem _, unip_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, neg_mem ha, (unip_neg a).symm⟩

lemma closure_le_H (t : ℝ) : Subgroup.closure {unip 1, unip t} ≤ H t := by
  rw [Subgroup.closure_le]
  rintro g (rfl | rfl)
  · exact ⟨1, AddSubgroup.subset_closure (by simp), rfl⟩
  · exact ⟨t, AddSubgroup.subset_closure (by simp), rfl⟩

lemma unip_mem (t s : ℝ) (hs : s ∈ AddSubgroup.closure ({1, t} : Set ℝ)) :
    unip s ∈ Subgroup.closure {unip 1, unip t} := by
  induction hs using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
  | zero => rw [unip_zero]; exact one_mem _
  | add x y _ _ hx hy => rw [← unip_add]; exact mul_mem hx hy
  | neg x _ hx => rw [unip_neg]; exact inv_mem hx

lemma int_of_mem (s : ℝ) (hs : s ∈ AddSubgroup.closure ({1, 0} : Set ℝ)) : ∃ k : ℤ, s = k := by
  induction hs using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩
  | neg x _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨-a, by push_cast; ring⟩

lemma discrete_zero : IsDiscreteSubgroup (Subgroup.closure {unip 1, unip 0}) := by
  refine ⟨1 / 2, by norm_num, fun g hg hclose => ?_⟩
  obtain ⟨s, hs, rfl⟩ := closure_le_H 0 hg
  obtain ⟨k, rfl⟩ := int_of_mem s hs
  have h01 := hclose 0 1
  rw [unip_apply] at h01
  simp only [Fin.isValue, zero_ne_one, if_false, and_self, if_true,
    Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1), sub_zero] at h01
  have hk : k = 0 := by
    have h1 : |(k : ℝ)| < 1 / 2 := h01
    rw [abs_lt] at h1
    have h2 : (k : ℝ) < 1 := by linarith
    have h3 : (-1 : ℝ) < k := by linarith
    have h4 : k < 1 := by exact_mod_cast h2
    have h5 : -1 < k := by exact_mod_cast h3
    omega
  rw [hk, Int.cast_zero, unip_zero]

lemma small_elt (t : ℝ) (ht : Irrational t) (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ AddSubgroup.closure ({1, t} : Set ℝ), 0 < s ∧ s < ε := by
  rcases (AddSubgroup.closure ({1, t} : Set ℝ)).dense_or_cyclic with hd | ⟨a, ha⟩
  · obtain ⟨s, hs1, hs2⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hε)
    exact ⟨s, hs1, hs2.1, hs2.2⟩
  · exfalso
    have h1 : (1 : ℝ) ∈ AddSubgroup.closure ({1, t} : Set ℝ) :=
      AddSubgroup.subset_closure (by simp)
    have h2 : t ∈ AddSubgroup.closure ({1, t} : Set ℝ) := AddSubgroup.subset_closure (by simp)
    rw [ha, AddSubgroup.mem_closure_singleton] at h1 h2
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    rw [zsmul_eq_mul] at hk hl
    have hk0 : (k : ℝ) ≠ 0 := by intro h; rw [h, zero_mul] at hk; exact zero_ne_one hk
    apply ht
    refine ⟨(l : ℚ) / k, ?_⟩
    push_cast
    rw [← hl, div_eq_iff hk0]
    linear_combination (-(l : ℝ)) * hk

lemma not_discrete (t : ℝ) (ht : Irrational t) :
    ¬ IsDiscreteSubgroup (Subgroup.closure {unip 1, unip t}) := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨s, hs, hs0, hsε⟩ := small_elt t ht ε hε
  have := h (unip s) (unip_mem t s hs) (fun i j => by
    rw [unip_apply]
    fin_cases i <;> fin_cases j <;> simp [abs_of_pos hs0, hsε, hε])
  have h01 := congrArg (fun g : SL2 => g 0 1) this
  simp [unip_apply] at h01
  exact hs0.ne' h01

/-- Exact dyadic names of `unip 1` (generator 0) and `unip 0 = 1` (generator 1). -/
def o0 : ℕ → Fin 2 → Fin 2 → Fin 2 → Dyad :=
  fun _ g i j => (if i = j then 1 else if g = 0 ∧ i = 0 ∧ j = 1 then 1 else 0, 0)

lemma err_pos (n : ℕ) : 0 < error n := by unfold error; positivity

lemma names_o0 : Names (unip 1) (unip 0) o0 := by
  intro n i j
  constructor <;> fin_cases i <;> fin_cases j <;> simp [o0, dyadValue, unip, err_pos]

end KC2_2206_05779

open KC2_2206_05779 OMA.S_arxiv_2206_05779_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779_c2.main := by
  intro run hfin hcorr
  obtain ⟨b, hb, hbd⟩ := hcorr (unip 1) (unip 0) o0 names_o0
  have hbt : b = true := hbd.mpr discrete_zero
  subst hbt
  obtain ⟨N, hN⟩ := hfin o0 true hb
  set t : ℝ := Real.sqrt 2 / 2 ^ (N + 1) with ht
  have htirr : Irrational t := by
    rw [ht]
    have : (2 : ℝ) ^ (N + 1) = ((2 ^ (N + 1) : ℕ) : ℚ) := by push_cast; ring
    rw [this]
    exact irrational_sqrt_two.div_ratCast (by positivity)
  have htpos : 0 < t := by positivity
  have htsmall : t < 1 / 2 ^ N := by
    rw [ht, div_lt_div_iff₀ (by positivity) (by positivity), pow_succ]
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) N]
  let o' : ℕ → Fin 2 → Fin 2 → Fin 2 → Dyad := fun n g i j =>
    if n < N then o0 n g i j else if g = 1 ∧ i = 0 ∧ j = 1 then (⌊t * 2 ^ n⌋, n) else o0 n g i j
  have hagree : ∀ n < N, o' n = o0 n := by
    intro n hn; funext g i j; simp [o', hn]
  have hnames : Names (unip 1) (unip t) o' := by
    intro n i j
    have h0 := names_o0 n i j
    by_cases hn : n < N
    · simp only [o', if_pos hn]
      refine ⟨h0.1, ?_⟩
      have := h0.2
      fin_cases i <;> fin_cases j <;> simp [o0, dyadValue, unip, err_pos] at this ⊢
      rw [abs_of_pos htpos]
      calc t < 1 / 2 ^ N := htsmall
        _ ≤ 1 / 2 ^ n := by
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hn.le
        _ = error n := rfl
    · simp only [o', if_neg hn]
      refine ⟨by simpa using h0.1, ?_⟩
      fin_cases i <;> fin_cases j <;> simp [o0, dyadValue, unip, err_pos]
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hf1 := Int.floor_le (t * 2 ^ n)
      have hf2 := Int.lt_floor_add_one (t * 2 ^ n)
      have e1 : (⌊t * 2 ^ n⌋ : ℝ) / 2 ^ n ≤ t := by rw [div_le_iff₀ h2]; linarith
      have e2 : (t * 2 ^ n - 1) / 2 ^ n < (⌊t * 2 ^ n⌋ : ℝ) / 2 ^ n :=
        div_lt_div_of_pos_right (by linarith) h2
      have e3 : (t * 2 ^ n - 1) / 2 ^ n = t - 1 / 2 ^ n := by field_simp
      rw [abs_lt]
      unfold error
      constructor <;> linarith [one_div_pos.mpr h2]
  have hrun : run o' = some true := hN o' hagree
  obtain ⟨b', hb', hb'd⟩ := hcorr (unip 1) (unip t) o' hnames
  rw [hrun] at hb'
  cases hb'
  exact not_discrete t htirr (hb'd.mp rfl)
