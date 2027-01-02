import OMAStatements.S_arxiv_2307_01356_c2
import Mathlib

namespace Y1_2307_01356
open OMA.S_arxiv_2307_01356_c2

variable {n : ℕ} {Ω : Fin n → Type} [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}

lemma W_nonneg (hw : IsProb w) (x : ∀ i, Ω i) : 0 ≤ ∏ i, w i (x i) := Finset.prod_nonneg fun i _ => hw.1 i _

lemma E_prod (φ : ∀ i, Ω i → ℝ) : E w (fun x => ∏ i, φ i (x i)) = ∏ i, ∑ a, w i a * φ i a := by
  unfold E
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]

lemma E_one (hw : IsProb w) : E w (fun _ => 1) = 1 := by
  have := E_prod (w := w) (fun _ _ => 1)
  simpa [hw.2] using this

lemma E_add (f g : (∀ i, Ω i) → ℝ) : E w (fun x => f x + g x) = E w f + E w g := by
  simp [E, mul_add, Finset.sum_add_distrib]

lemma E_mul (c : ℝ) (f : (∀ i, Ω i) → ℝ) : E w (fun x => c * f x) = c * E w f := by
  unfold E
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma E_sum {ι : Type} (s : Finset ι) (f : ι → (∀ i, Ω i) → ℝ) : E w (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, E w (f k) := by
  unfold E
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

lemma E_const (hw : IsProb w) (c : ℝ) : E w (fun _ => c) = c := by
  have := E_mul (w := w) c (fun _ => 1)
  simpa [E_one hw] using this

lemma E_mono (hw : IsProb w) {f g : (∀ i, Ω i) → ℝ} (h : ∀ x, f x ≤ g x) : E w f ≤ E w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (W_nonneg hw x)

/-- swapping the `i`-th coordinate with an independent copy -/
lemma tower (hw : IsProb w) (i : Fin n) (h : Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) :
    ∑ a, w i a * (h a * cond w f i a) = E w (fun x => h (x i) * f x) := by
  classical
  have h1 : ∑ a, w i a * (h a * cond w f i a) =
      ∑ z : Ω i × (∀ j, Ω j), w i z.1 * (∏ j, w j (z.2 j)) * (h z.1 * f (Function.update z.2 i z.1)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold OMA.S_arxiv_2307_01356_c2.cond E
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : E w (fun x => h (x i) * f x) =
      ∑ z : Ω i × (∀ j, Ω j), w i z.1 * (∏ j, w j (z.2 j)) * (h (z.2 i) * f z.2) := by
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [← Finset.sum_mul, hw.2, one_mul]
    rfl
  rw [h1, h2]
  refine Finset.sum_nbij' (fun z => (z.2 i, Function.update z.2 i z.1)) (fun z => (z.2 i, Function.update z.2 i z.1))
    (by simp) (by simp) (by simp) (by simp) ?_
  rintro ⟨a, x⟩ -
  have h3 : w i a * ∏ j, w j (x j) = w i (x i) * ∏ j, w j (Function.update x i a j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase (a := i) _ _ (Finset.mem_univ i)]
    rw [Function.update_self]
    have : ∏ j ∈ Finset.univ.erase i, w j (Function.update x i a j) = ∏ j ∈ Finset.univ.erase i, w j (x j) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this]; ring
  simp only [Function.update_self]
  rw [h3]

lemma cond_mean (hw : IsProb w) (i : Fin n) (f : (∀ i, Ω i) → ℝ) : ∑ a, w i a * cond w f i a = E w f := by
  simpa using tower hw i (fun _ => 1) f

lemma E_coord (hw : IsProb w) (i : Fin n) (h : Ω i → ℝ) : E w (fun x => h (x i)) = ∑ a, w i a * h a := by
  have := tower hw i h (fun _ => 1)
  simpa [OMA.S_arxiv_2307_01356_c2.cond, E_one hw] using this.symm

/-- the centred conditional expectation -/
noncomputable def g (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (i : Fin n) (a : Ω i) : ℝ := cond w f i a - E w f

lemma g_mean (hw : IsProb w) (i : Fin n) (f : (∀ i, Ω i) → ℝ) : ∑ a, w i a * g w f i a = 0 := by
  simp only [g, mul_sub, Finset.sum_sub_distrib, cond_mean hw, ← Finset.sum_mul, hw.2]
  ring

noncomputable def V (w : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (i : Fin n) : ℝ := ∑ a, w i a * g w f i a ^ 2

lemma corr (hw : IsProb w) (f : (∀ i, Ω i) → ℝ) : E w (fun x => f x * level1 w f x) = ∑ i, V w f i := by
  have h1 : (fun x => f x * level1 w f x) = fun x => ∑ i, g w f i (x i) * f x := by
    funext x
    unfold level1 g
    rw [mul_comm, Finset.sum_mul]
  rw [h1, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tower hw i (g w f i) f]
  have h2 : ∀ a, w i a * (g w f i a * cond w f i a) = w i a * g w f i a ^ 2 + E w f * (w i a * g w f i a) := by
    intro a; unfold g; ring
  simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, g_mean hw]
  simp [V]

lemma cond_level1 (hw : IsProb w) (f : (∀ i, Ω i) → ℝ) (i : Fin n) (a : Ω i) :
    cond w (level1 w f) i a = g w f i a := by
  have h1 : (fun x => level1 w f (Function.update x i a)) =
      fun x => ∑ j, g w f j (Function.update x i a j) := rfl
  unfold OMA.S_arxiv_2307_01356_c2.cond
  rw [h1, E_sum, Finset.sum_eq_single i]
  · simp only [Function.update_self, E_const hw]
  · intro j _ hj
    simp only [Function.update_of_ne hj]
    rw [E_coord hw j, g_mean hw]
  · simp

lemma norm_level1 (hw : IsProb w) (f : (∀ i, Ω i) → ℝ) : E w (fun x => level1 w f x ^ 2) = ∑ i, V w f i := by
  have h1 : (fun x => level1 w f x ^ 2) = fun x => ∑ i, g w f i (x i) * level1 w f x := by
    funext x
    rw [← Finset.sum_mul, sq]; rfl
  rw [h1, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tower hw i (g w f i) (level1 w f)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cond_level1 hw]; ring

lemma mgf (hw : IsProb w) (f : (∀ i, Ω i) → ℝ) (t : ℝ) (ht : ∀ i a, 0 < w i a → |t * g w f i a| ≤ 1) :
    E w (fun x => Real.exp (t * level1 w f x)) ≤ Real.exp (t ^ 2 * ∑ i, V w f i) := by
  have h1 : (fun x => Real.exp (t * level1 w f x)) = fun x => ∏ i, Real.exp (t * g w f i (x i)) := by
    funext x
    rw [← Real.exp_sum, ← Finset.mul_sum]; rfl
  rw [h1, E_prod (fun i a => Real.exp (t * g w f i a)), Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw.1 i a) (Real.exp_pos _).le) ?_
  intro i _
  have h2 : ∀ a, w i a * Real.exp (t * g w f i a) ≤
      w i a + t * (w i a * g w f i a) + t ^ 2 * (w i a * g w f i a ^ 2) := by
    intro a
    rcases (hw.1 i a).eq_or_lt with h0 | h0
    · simp [← h0]
    · have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (ht i a h0))).2
      nlinarith
  calc _ ≤ ∑ a, (w i a + t * (w i a * g w f i a) + t ^ 2 * (w i a * g w f i a ^ 2)) :=
        Finset.sum_le_sum fun a _ => h2 a
    _ = t ^ 2 * V w f i + 1 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, g_mean hw, hw.2, V]; ring
    _ ≤ _ := Real.add_one_le_exp _

lemma level_one (hw : IsProb w) {f : (∀ i, Ω i) → ℝ} {r : ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) (hm : 0 < E w f)
    (hr : 2 ≤ r) (hg : ∀ i a, 0 < w i a → cond w f i a ≤ r * E w f) :
    E w (fun x => level1 w f x ^ 2) ≤ 2 * r * E w f ^ 2 * Real.log (1 / E w f) := by
  rw [norm_level1 hw]
  have hcorr := corr hw f
  set m := E w f with hmdef
  set W := ∑ i, V w f i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => mul_nonneg (hw.1 i a) (sq_nonneg _)
  have hrm : 0 < r * m := by positivity
  have hfn : ∀ x, 0 ≤ f x := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
  have hf1 : ∀ x, f x ≤ 1 := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
  let t := (r * m)⁻¹
  have ht : 0 < t := inv_pos.2 hrm
  have h1 := mgf hw f t (by
    intro i a h0
    have h2 : 0 ≤ cond w f i a := by
      have := E_mono hw (f := fun _ => 0) (g := fun x => f (Function.update x i a)) (fun x => hfn _)
      rwa [E_const hw] at this
    have h3 := hg i a h0
    have h4 : |g w f i a| ≤ r * m := by
      unfold g
      rw [abs_le]
      constructor <;> nlinarith
    rw [abs_mul, abs_of_pos ht]
    calc t * |g w f i a| ≤ t * (r * m) := mul_le_mul_of_nonneg_left h4 ht.le
      _ = 1 := inv_mul_cancel₀ hrm.ne')
  let s := t * W / m
  have h2 : m * Real.exp s ≤ E w (fun x => Real.exp (t * level1 w f x)) := by
    have h3 : ∀ x, Real.exp s * ((1 - s) * f x + t * (f x * level1 w f x)) ≤ Real.exp (t * level1 w f x) := by
      intro x
      rcases hf x with h | h
      · rw [h]; simpa using (Real.exp_pos _).le
      · rw [h]
        have h5 := Real.add_one_le_exp (t * level1 w f x - s)
        have h6 : Real.exp (t * level1 w f x) = Real.exp s * Real.exp (t * level1 w f x - s) := by
          rw [← Real.exp_add]; ring_nf
        rw [h6]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have h4 := E_mono hw h3
    rw [E_mul, E_add, E_mul, E_mul, hcorr, ← hmdef] at h4
    have h5 : (1 - s) * m + t * W = m := by
      have : s * m = t * W := div_mul_cancel₀ _ hm.ne'
      linear_combination -this
    rw [h5] at h4
    linarith
  have h3 := Real.log_le_log (by positivity) (h2.trans h1)
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h3
  rw [one_div, Real.log_inv]
  have h4 : s = W / (r * m ^ 2) := by
    simp only [s, t]; field_simp
  have h5 : t ^ 2 * W = W / (r * m ^ 2) / r := by
    simp only [t]; field_simp
  rw [h4, h5] at h3
  set z := W / (r * m ^ 2) with hz
  have hz0 : 0 ≤ z := by positivity
  have h6 : z / r ≤ z / 2 := div_le_div_of_nonneg_left hz0 (by norm_num) hr
  have h7 : W = z * (r * m ^ 2) := by rw [hz]; field_simp
  have h8 : z ≤ 2 * -Real.log m := by linarith
  rw [h7]
  have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ r * m ^ 2 by positivity)
  linarith

lemma fail (C : ℝ) : ∃ (w : Fin 1 → Bool → ℝ) (f : (Fin 1 → Bool) → ℝ), IsProb w ∧
      (∀ x, f x = if x 0 then 1 else 0) ∧
      0 < E w f ∧ C * E w f ^ 2 * Real.log (1 / E w f) < E w (fun x => level1 w f x ^ 2) := by
  obtain ⟨p, hp0, hp1, hp⟩ : ∃ p : ℝ, 0 < p ∧ p < 1 ∧ C * Real.negMulLog p + p < 1 := by
    have hc : Continuous fun p : ℝ => C * Real.negMulLog p + p :=
      (continuous_const.mul Real.continuous_negMulLog).add continuous_id
    have h1 : ∀ᶠ p in nhds (0 : ℝ), C * Real.negMulLog p + p < 1 :=
      hc.continuousAt.eventually_lt continuousAt_const (by simp)
    have h2 : ∀ᶠ p in nhds (0 : ℝ), p < 1 := eventually_lt_nhds one_pos
    have h3 := ((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))
    obtain ⟨p, ⟨h, h'⟩, h''⟩ := h3.exists
    exact ⟨p, h'', h', h⟩
  let w : Fin 1 → Bool → ℝ := fun _ b => if b then p else 1 - p
  let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else 0
  have hw : IsProb w := by
    refine ⟨fun i b => ?_, fun i => ?_⟩
    · cases b <;> simp [w] <;> linarith
    · simp [w]
  have hE : E w f = p := by
    have := E_coord hw 0 (fun b => if b then 1 else 0)
    simpa [w] using this
  refine ⟨w, f, hw, fun x => rfl, by rw [hE]; exact hp0, ?_⟩
  have hcond : ∀ a, cond w f 0 a = if a then 1 else 0 := by
    intro a
    unfold OMA.S_arxiv_2307_01356_c2.cond
    simp only [f, Function.update_self]
    exact E_const hw _
  rw [norm_level1 hw, hE]
  have hV : ∑ i, V w f i = p * (1 - p) := by
    simp [V, g, hcond, hE, w]; ring
  rw [hV, one_div, Real.log_inv]
  unfold Real.negMulLog at hp
  nlinarith

end Y1_2307_01356

open OMA.S_arxiv_2307_01356_c2 Y1_2307_01356 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356_c2.main :=
  ⟨fun _ _ _ _ _ _ hw hf hm hr hg => level_one hw hf hm hr hg, fail⟩
