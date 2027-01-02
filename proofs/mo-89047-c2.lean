import OMAStatements.S_mo_89047_c2

open OMA.S_mo_89047_c2 Filter Topology
open scoped ContDiff
noncomputable section
namespace GeometricExample

def p (k : ℕ) : ℝ := (1 / 2) * (1 / 2) ^ k
def Z (k : ℕ) : ℝ × ℝ := ((k : ℝ)^2, if k = 0 then 0 else 1)
def g (z : ℝ × ℝ) : ℝ :=
  z.1 * Real.exp (3 * z.1) * Real.smoothTransition (2 - z.1 * z.2)

lemma prob (k : ℕ) : 0 ≤ p k := by unfold p; positivity

lemma total : HasSum p 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (1/2)
  norm_num at h
  exact h

lemma smooth : ContDiff ℝ ∞ g := by
  unfold g
  apply ContDiff.mul
  · fun_prop
  · apply Real.smoothTransition.contDiff.comp
    fun_prop

lemma moments (r : ℕ) :
    Summable (fun k => p k * |(Z k).1| ^ r) ∧
    Summable (fun k => p k * |(Z k).2| ^ r) := by
  constructor
  · have h := summable_pow_mul_geometric_of_norm_lt_one (2*r)
      (by norm_num : ‖(1:ℝ)/2‖ < 1)
    refine (h.mul_left (1/2)).congr ?_
    intro k
    simp only [Z, p, abs_of_nonneg (sq_nonneg (k : ℝ)), pow_mul]
    ring
  · refine Summable.of_nonneg_of_le (fun k => mul_nonneg (prob k) (by positivity))
      ?_ total.summable
    intro k
    apply mul_le_of_le_one_right (prob k)
    apply pow_le_one₀ (abs_nonneg _)
    by_cases h : k = 0 <;> simp [Z, h]

lemma xpos {n : ℕ} (s : Fin n → ℕ) : 0 ≤ (avg Z s).1 := by
  simp only [avg, Z]
  positivity

lemma gpos {n : ℕ} (s : Fin n → ℕ) : 0 ≤ g (avg Z s) :=
  mul_nonneg (mul_nonneg (xpos s) (Real.exp_pos _).le) (Real.smoothTransition.nonneg _)

/- For fixed n the cutoff kills every tuple with an entry larger than 2n. -/
lemma finiteMoments (n : ℕ) (hn : 0 < n) (r : ℕ) (hr : 0 < r) :
    Summable (fun s : Fin n → ℕ => mass p s * |g (avg Z s)| ^ r) := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.image
    (fun t : Fin n → Fin (2*n+1) => fun i => (t i).val)) ?_
  intro s hs
  have hex : ∃ i, 2*n < s i := by
    by_contra! h
    exact hs (Finset.mem_image.mpr ⟨fun i => ⟨s i, by have := h i; omega⟩,
      Finset.mem_univ _, rfl⟩)
  obtain ⟨i, hi⟩ := hex
  have hreal : 2 * (n : ℝ) < s i := by exact_mod_cast hi
  have h0 : s i ≠ 0 := by omega
  have hx : (s i : ℝ)^2 ≤ ∑ j, (Z (s j)).1 :=
    Finset.single_le_sum (f := fun j => (Z (s j)).1)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hy : 1 ≤ ∑ j, (Z (s j)).2 := by
    have he : (Z (s i)).2 = 1 := by simp [Z, h0]
    rw [← he]
    exact Finset.single_le_sum (f := fun j => (Z (s j)).2)
      (fun j _ => by by_cases h : s j = 0 <;> simp [Z, h]) (Finset.mem_univ i)
  have cut : 2 - (avg Z s).1 * (avg Z s).2 ≤ 0 := by
    apply sub_nonpos.mpr
    simp only [avg, div_mul_div_comm]
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n * (n:ℝ))]
    calc
      _ ≤ (s i : ℝ)^2 * 1 := by nlinarith [pow_le_pow_left₀ (by positivity) hreal.le 2]
      _ ≤ _ := mul_le_mul hx hy zero_le_one (le_trans (sq_nonneg _) hx)
  simp [g, Real.smoothTransition.zero_of_nonpos cut, zero_pow hr.ne']

/- One observation n and n-1 zeros give means (n, 1/n). -/
lemma lower (n : ℕ) (hn : 0 < n) : (n : ℝ) ≤ expectation p Z g n := by
  let a : Fin n := ⟨0, hn⟩
  let s : Fin n → ℕ := fun i => if i = a then n else 0
  have hsum : ∑ i, s i = n := by simp [s]
  have hmass : mass p s = (1/2:ℝ)^n * (1/2:ℝ)^n := by
    simp only [mass, p, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hsum]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have havg : avg Z s = ((n : ℝ), 1 / (n:ℝ)) := by
    have hX : ∀ i, (Z (s i)).1 = if i = a then (n : ℝ)^2 else 0 := by
      intro i
      by_cases h : i = a <;> simp [s, Z, h]
    have hY : ∀ i, (Z (s i)).2 = if i = a then 1 else 0 := by
      intro i
      by_cases h : i = a <;> simp [s, Z, h, hn.ne']
    simp [avg, hX, hY, sq, hn']
  have hint : Summable (fun t : Fin n → ℕ => mass p t * g (avg Z t)) := by
    simpa only [pow_one, abs_of_nonneg (gpos _)] using finiteMoments n hn 1 one_pos
  refine le_trans ?_ (hint.le_tsum s (fun t _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => prob _) (gpos t)))
  rw [hmass, havg]
  have he : 2 - (n : ℝ) * (1 / n) = 1 := by field_simp; ring
  simp only [g, he, Real.smoothTransition.one, mul_one]
  rw [mul_comm (3:ℝ), Real.exp_nat_mul]
  have h4 : (4:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  calc
    (n : ℝ) = (1/2:ℝ)^n * (1/2:ℝ)^n * (n * (4:ℝ)^n) := by
      rw [← mul_pow, ← mul_assoc, mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h4 n) (by positivity)

end GeometricExample

open GeometricExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89047_c2.main) := by
  intro h
  have ht := h p Z g prob total (by
    refine ⟨0, 0, ?_⟩
    simp [Z, p, apply_ite]) moments smooth finiteMoments
  obtain ⟨n, hn, hlarge, hsmall⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (g (mean p Z) + |correction p Z g| + 2))).and
      (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))))).exists
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : correction p Z g / (2 * n) ≤ |correction p Z g| :=
    le_trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
      (div_le_self (abs_nonneg _) (by linarith))
  have hl := lower n hn
  have hd : 1 ≤ expectation p Z g n - g (mean p Z) - correction p Z g / (2*n) := by
    linarith
  exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le hn' hd)) hsmall

