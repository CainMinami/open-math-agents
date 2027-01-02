import OMAStatements.S_mo_381266_c2

open OMA.S_mo_381266_c2

namespace Gap381266

private theorem quadratic (c : ℝ) :
    StrongConvexOn Set.univ c (fun x : ℝ => c / 2 * x^2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ h
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

private theorem midpoint {f : ℝ → ℝ} {c : ℝ}
    (h : StrongConvexOn Set.univ c f) (x : ℝ) :
    2 * f 0 + c * x^2 ≤ f x + f (-x) := by
  have H := h.2 (Set.mem_univ x) (Set.mem_univ (-x))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at H
  rw [show (1:ℝ)/2*x + 1/2*(-x) = 0 by ring] at H
  linarith

private theorem pop (c a b : ℝ) (hc : 1 ≤ c) :
    IsLeast (population c a b) (c * (a^2 + b^2) / 2) := by
  constructor
  · refine ⟨_, _, quadratic c, quadratic c, ?_, by ring⟩
    intro x y
    nlinarith [sq_nonneg (x-y), mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg x),
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y)]
  · rintro z ⟨f,g,hf,hg,h,rfl⟩
    linarith [midpoint hf a, midpoint hg b, h 0 0]

variable {n : ℕ}

private theorem jets (a c d k : ℝ) (ha : 0 < a) (u : Fin n → ℝ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (i j : Fin n) :
    k + d * u j + (d / a + c * (a * u j)) * (a * u i - a * u j) +
      c / 2 * (a * u j - a * u i)^2 ≤ k + d * u i := by
  apply le_of_eq
  rcases hu i with hi|hi <;> rcases hu j with hj|hj <;>
    rw [hi, hj] <;> field_simp <;> ring

private theorem total (u v : Fin n → ℝ) (k d p : ℝ) :
    (∑ i, (k + d * u i)) + (∑ i, (p-k + (-d) * v i)) =
      n * p + d * ((∑ i, u i) - ∑ i, v i) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/- Two supporting levels obtained by maximizing against the second sample. -/
private theorem lower (hn : 0 < n) (p : ℝ) (hp : 0 < p) (u v f g : Fin n → ℝ)
    (hu : ∀ i, u i = 1 ∨ u i = -1) (hv : ∀ i, v i = 1 ∨ v i = -1)
    (h : ∀ i j, p * u i * v j ≤ f i + g j) :
    n * p - p * |(∑ i, u i) - ∑ i, v i| ≤ (∑ i, f i) + ∑ i, g i := by
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun j => p * v j - g j) ne
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image Finset.univ (fun j => -p * v j - g j) ne
  let A := p * v r - g r
  let B := -p * v s - g s
  let k := (A+B)/2
  let d := (A-B)/2
  have hd : |d| ≤ p := by
    apply abs_le.mpr
    constructor
    · have H := hr s (Finset.mem_univ _)
      unfold d A B
      rcases hv s with e|e <;> rw [e] at H ⊢ <;> linarith
    · have H := hs r (Finset.mem_univ _)
      unfold d A B
      rcases hv r with e|e <;> rw [e] at H ⊢ <;> linarith
  have hf : ∀ i, k + d * u i ≤ f i := by
    intro i
    unfold k d A B
    rcases hu i with e|e
    · have H := h i r
      rw [e] at H ⊢
      linarith
    · have H := h i s
      rw [e] at H ⊢
      linarith
  have hg : ∀ j, p-k + (-d) * v j ≤ g j := by
    intro j
    unfold k d A B
    rcases hv j with e|e
    · have H := hr j (Finset.mem_univ _)
      rw [e] at H ⊢
      linarith
    · have H := hs j (Finset.mem_univ _)
      rw [e] at H ⊢
      linarith
  refine le_trans ?_ (add_le_add (Finset.sum_le_sum fun i _ => hf i)
    (Finset.sum_le_sum fun j _ => hg j))
  rw [total]
  let D := (∑ i, u i) - ∑ i, v i
  have H := mul_le_mul_of_nonneg_right hd (abs_nonneg D)
  rw [← abs_mul] at H
  change ↑n * p - p * |D| ≤ ↑n * p + d * D
  linarith [(abs_le.mp H).1]

private theorem emp (c a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (u v : Fin n → ℝ) (hu : ∀ i, u i = 1 ∨ u i = -1)
    (hv : ∀ i, v i = 1 ∨ v i = -1) :
    IsLeast (empirical c (fun i => a * u i) (fun i => b * v i))
      ((n * (a*b) - a*b * |(∑ i, u i) - ∑ i, v i|) / n) := by
  have hp := mul_pos ha hb
  let D := (∑ i, u i) - ∑ i, v i
  obtain ⟨d, hd, he⟩ : ∃ d : ℝ, |d| ≤ a*b ∧ d * D = -(a*b) * |D| := by
    rcases le_total 0 D with h|h
    · exact ⟨-(a*b), by rw [abs_neg, abs_of_pos hp], by rw [abs_of_nonneg h]⟩
    · exact ⟨a*b, by rw [abs_of_pos hp], by rw [abs_of_nonpos h]; ring⟩
  constructor
  · refine ⟨fun i => 0 + d * u i, fun i => a*b-0 + (-d) * v i,
      fun j => d/a + c*(a*u j), fun j => (-d)/b + c*(b*v j),
      ?_, jets a c d 0 ha u hu, jets b c (-d) (a*b-0) hb v hv, ?_⟩
    · intro i j
      obtain ⟨hl,hr⟩ := abs_le.mp hd
      rcases hu i with hi|hi <;> rcases hv j with hj|hj <;>
        simp only [hi,hj] <;> linarith
    · rw [total]
      unfold D at he
      rw [he]
      ring
  · rintro z ⟨f,g,df,dg,h,_,_,rfl⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply lower hn (a*b) hp u v f g hu hv
    intro i j
    rw [show a*b*u i*v j = a*u i*(b*v j) by ring]
    exact h i j

end Gap381266

open Gap381266

theorem OMA.solution : type_of% @OMA.S_mo_381266_c2.main := by
  intro c a b hc ha hb n hn u v hu hv
  refine ⟨_, _, pop c a b hc, emp c a b ha hb hn u v hu hv, ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [sub_div, mul_div_cancel_left₀ _ hn'.ne']
  constructor
  · ring
  · have H : 0 ≤ a*b * |(∑ i, u i) - ∑ i, v i| / n := by positivity
    linarith [mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (sq_nonneg a) (sq_nonneg b))]
