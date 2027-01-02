import OMAStatements.S_mo_476278

-- Source: https://mathoverflow.net/questions/476278
-- Credit: @koolkao (statement), @sashaMSU (pairwise argument).
open Finset

-- Translate both lists by their upper endpoints. The mean shifts
-- cancel, leaving a comparison of the two second moments.
private lemma moment {ι : Type} [Fintype ι] (p x : ι → ℝ) (r : ∑ i, p i = 1)
    (c m : ℝ) (hm : ∑ i, p i * x i = m) :
    c - m = ∑ i, p i * (c - x i) ∧
    ∑ i, p i * (x i - m)^2 = ∑ i, p i * (c - x i)^2 - (c-m)^2 := by
  have h : c - m = ∑ i, p i * (c - x i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, r, one_mul, hm]
  refine ⟨h, ?_⟩
  have e (i : ι) : p i * (x i - m)^2 =
      p i * (c-x i)^2 - 2*(c-m)*(p i*(c-x i)) + (c-m)^2*p i := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, r, ← h]
  ring

private lemma compareMoments {ι : Type} [Fintype ι] (p a b g : ι → ℝ) (A B : ℝ)
    (hA : A = ∑ i, p i * a i) (hB : B = ∑ i, p i * b i)
    (hg : ∀ i, g i = B*a i + A*b i)
    (hc : ∀ i j, 0 ≤ (a i*b j - b i*a j)*(g i-g j)) (hp : ∀ i, 0 ≤ p i) :
    A^2 * ∑ i, p i * b i^2 ≤ B^2 * ∑ i, p i * a i^2 := by
  let K (i j : ι) := p i * g i * (a i*(p j*b j) - b i*(p j*a j))
  have row (i : ι) : ∑ j, K i j = B^2*(p i*a i^2) - A^2*(p i*b i^2) := by
    unfold K
    rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hA, ← hB, hg]
    ring
  have H : 0 ≤ ∑ i, ∑ j, (K i j + K j i) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold K
    convert mul_nonneg (mul_nonneg (hp i) (hp j)) (hc i j) using 1
    ring
  simp only [sum_add_distrib] at H
  rw [sum_comm (f := fun i j => K j i), ← two_mul] at H
  simp_rw [row, sum_sub_distrib, ← mul_sum] at H
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_476278.main := by
  intro n x l M p hp r f w D _ m k
  have q : ∀ i, x i ≤ x (Fin.last n) := fun i => M (Fin.le_last i)
  generalize hc : x (Fin.last n) = c at q ⊢
  have N : 0 ≤ c := hc ▸ l _
  generalize hmx : ∑ j, p j * x j = mx at m ⊢
  generalize hmf : ∑ j, p j * f (x j) = mf at k ⊢
  obtain ⟨hB,vB⟩ := moment p x r c mx hmx
  obtain ⟨hA,vA⟩ := moment p (fun i => f (x i)) r (f c) mf hmf
  let a i := f c - f (x i)
  let b i := c - x i
  let A := f c - mf
  let B := c - mx
  have y : 0 ≤ B := by
    unfold B; rw [hB]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (q i))
  have z : 0 ≤ A := by
    unfold A; rw [hA]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (D (l i) N (q i)))
  let g i := B*a i + A*b i
  have pair (i j) (h : x i ≤ x j) : 0 ≤ (a i*b j - b i*a j)*(g i-g j) := by
    apply mul_nonneg
    · unfold a b
      rcases h.eq_or_lt with e|e
      · rw [e]; nlinarith
      rcases (q j).eq_or_lt with t|t
      · simp [t]
      have ht := w.slope_anti_adjacent (l i) N e t
      nlinarith [(div_le_div_iff₀ (sub_pos.mpr t) (sub_pos.mpr e)).mp ht]
    · apply sub_nonneg.mpr
      exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left (D (l i) (l j) h) _) y)
        (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) z)
  have core := compareMoments p a b g A B hA hB (fun _ => rfl) (by
    intro i j
    rcases le_total (x i) (x j) with h|h
    · exact pair i j h
    · convert pair j i h using 1
      ring) hp
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr k) (Real.sqrt_pos.mpr m)]
  apply le_of_sq_le_sq _ (mul_nonneg y (Real.sqrt_nonneg _))
  rw [mul_pow, mul_pow, Real.sq_sqrt m.le, Real.sq_sqrt k.le, vA, vB]
  unfold a b A B at core
  linarith only [core]
