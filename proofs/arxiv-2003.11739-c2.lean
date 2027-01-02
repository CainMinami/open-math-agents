import OMAStatements.S_arxiv_2003_11739_c2
import Mathlib

namespace W03d

lemma setConvex {m : ℕ} (a : Fin m → ℝ) (c : ℝ) :
    Convex ℝ {s : Fin m → ℝ | ∀ J : Finset (Fin m), -c ≤ ∑ i ∈ J, (s i - a i)} := by
  intro x hx y hy θ η hθ hη hθη J
  have e : ∑ i ∈ J, ((θ • x + η • y) i - a i) =
      θ * ∑ i ∈ J, (x i - a i) + η * ∑ i ∈ J, (y i - a i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (a i) * hθη
  rw [e]
  have h1 : -c ≤ ∑ i ∈ J, (x i - a i) := hx J
  have h2 : -c ≤ ∑ i ∈ J, (y i - a i) := hy J
  have k : θ * c + η * c = c := by rw [← add_mul, hθη, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 hθ, mul_le_mul_of_nonneg_left h2 hη]

lemma gen_mem {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) (s : Fin m → ℝ) (u : Fin m)
    (hu : a u - c ≤ s u) (hi : ∀ i, i ≠ u → a i ≤ s i) (J : Finset (Fin m)) :
    -c ≤ ∑ i ∈ J, (s i - a i) := by
  have hrest : 0 ≤ ∑ i ∈ J.erase u, (s i - a i) :=
    Finset.sum_nonneg fun i hiJ => by
      have := hi i (Finset.ne_of_mem_erase hiJ); linarith
  by_cases huJ : u ∈ J
  · rw [← Finset.add_sum_erase J _ huJ]; linarith
  · have : 0 ≤ ∑ i ∈ J, (s i - a i) := Finset.sum_nonneg fun i hiJ => by
      have := hi i (fun h => huJ (h ▸ hiJ)); linarith
    linarith

lemma key {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    {s : Fin m → ℝ | ∀ J : Finset (Fin m), -c ≤ ∑ i ∈ J, (s i - a i)} =
      convexHull ℝ {s : Fin m → ℝ | ∃ u : Fin m, a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i} := by
  apply Set.Subset.antisymm
  · intro s hs
    let d : Fin m → ℝ := fun i => if s i - a i < 0 then -(s i - a i) else 0
    let D : ℝ := ∑ i, d i
    have hd0 : ∀ i, 0 ≤ d i := fun i => by
      simp only [d]; split_ifs with h <;> linarith
    have hdt : ∀ i, a i ≤ s i + d i := fun i => by
      simp only [d]; split_ifs with h <;> linarith
    have hDc : D ≤ c := by
      have h := hs (Finset.univ.filter fun i => s i - a i < 0)
      have h' : -c ≤ ∑ i ∈ Finset.univ.filter (fun i => s i - a i < 0), (s i - a i) := h
      have e : D = -∑ i ∈ Finset.univ.filter (fun i => s i - a i < 0), (s i - a i) := by
        simp only [D, d]
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      linarith
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => hd0 i
    rcases hD0.lt_or_eq with hDp | hDz
    · let x : Fin m → Fin m → ℝ := fun u i => s i + d i - if i = u then D else 0
      have hx : ∀ u, x u ∈ {s : Fin m → ℝ | ∃ u : Fin m, a u - c ≤ s u ∧ ∀ i, i ≠ u → a i ≤ s i} :=
        fun u => ⟨u, by dsimp only [x]; rw [if_pos rfl]; linarith [hdt u],
          fun i hi => by simp only [x, if_neg hi]; linarith [hdt i]⟩
      have hsum : ∑ u, (d u / D) • x u = s := by
        funext i
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, x]
        have : ∀ u, d u / D * (s i + d i - if i = u then D else 0) =
            d u / D * (s i + d i) - (if i = u then d u else 0) := fun u => by
          split_ifs with h
          · field_simp
          · ring
        rw [Finset.sum_congr rfl fun u _ => this u, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, if_true]
        rw [div_self hDp.ne']
        ring
      rw [← hsum]
      exact (convex_convexHull ℝ _).sum_mem (fun u _ => div_nonneg (hd0 u) hDp.le)
        (by rw [← Finset.sum_div]; exact div_self hDp.ne')
        (fun u _ => subset_convexHull ℝ _ (hx u))
    · apply subset_convexHull
      refine ⟨⟨0, hm⟩, ?_, fun i _ => ?_⟩
      · have := hdt ⟨0, hm⟩
        have h0 : d ⟨0, hm⟩ = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd0 i).1 hDz.symm
          exact this _ (Finset.mem_univ _)
        linarith
      · have := hdt i
        have h0 : d i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd0 i).1 hDz.symm _ (Finset.mem_univ _)
        linarith
  · apply convexHull_min _ (setConvex a c)
    rintro s ⟨u, hu, hi⟩ J
    exact gen_mem a c hc s u hu hi J

end W03d

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_11739_c2.main := by
  intro n m hm r hr p
  have hc : 0 ≤ (n : ℝ) * (1 - r⁻¹) := by
    apply mul_nonneg (Nat.cast_nonneg n)
    have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
    linarith
  exact W03d.key hm (fun i => n * ((p i)⁻¹).toReal) _ hc
