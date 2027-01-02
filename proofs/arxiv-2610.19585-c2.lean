import OMAStatements.S_arxiv_2610_19585_c2
import Mathlib
namespace L3KB19585

open scoped RealInnerProductSpace

lemma abs_sub_le_sum (f : ℕ → ℝ) : ∀ N p q : ℕ, p ≤ N → q ≤ N →
    |f q - f p| ≤ ∑ i ∈ Finset.range N, |f (i + 1) - f i| := by
  intro N
  induction N with
  | zero => intro p q hp hq; interval_cases p; interval_cases q; simp
  | succ N ih =>
    intro p q hp hq
    rw [Finset.sum_range_succ]
    have h0 : 0 ≤ |f (N + 1) - f N| := abs_nonneg _
    rcases Nat.lt_or_ge p (N + 1) with hp' | hp'
    · rcases Nat.lt_or_ge q (N + 1) with hq' | hq'
      · linarith [ih p q (by omega) (by omega)]
      · have hq2 : q = N + 1 := by omega
        subst hq2
        have := ih p N (by omega) le_rfl
        have := abs_sub_le (f (N + 1)) (f N) (f p)
        linarith
    · have hp2 : p = N + 1 := by omega
      subst hp2
      rcases Nat.lt_or_ge q (N + 1) with hq' | hq'
      · have := ih q N (by omega) le_rfl
        have := abs_sub_le (f (N + 1)) (f N) (f q)
        rw [abs_sub_comm (f q)]
        linarith
      · have hq2 : q = N + 1 := by omega
        subst hq2
        simp only [sub_self, abs_zero]
        positivity

lemma norm_ge (v : EuclideanSpace ℝ (Fin 3)) :
    |v 0| + |v 1| + |v 2| ≤ Real.sqrt 3 * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_mul (by norm_num), Fin.sum_univ_three]
  apply Real.le_sqrt_of_sq_le
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 0| - |v 2|),
    sq_abs (v 0), sq_abs (v 1), sq_abs (v 2)]

lemma coord (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (hw : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 →
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ⟪γ s, u⟫ - ⟪γ t, u⟫) (c : Fin 3) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ γ s c - γ t c := by
  obtain ⟨s, hs, t, ht, h⟩ := hw (EuclideanSpace.single c 1) (by simp)
  refine ⟨s, hs, t, ht, ?_⟩
  simpa [EuclideanSpace.inner_single_right] using h

end L3KB19585

open scoped RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585_c2.main := by
  intro γ _ hw
  obtain ⟨s0, hs0, t0, ht0, h0⟩ := L3KB19585.coord γ hw 0
  obtain ⟨s1, hs1, t1, ht1, h1⟩ := L3KB19585.coord γ hw 1
  obtain ⟨s2, hs2, t2, ht2, h2⟩ := L3KB19585.coord γ hw 2
  set T : Finset ℝ := {s0, t0, s1, t1, s2, t2} with hT
  have hTsub : ∀ x ∈ T, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hk : 0 < T.card := Finset.card_pos.mpr ⟨s0, by simp [hT]⟩
  set k := T.card with hkdef
  let e := T.orderEmbOfFin (rfl : T.card = k)
  let u : ℕ → ℝ := fun i => e ⟨min i (k - 1), by omega⟩
  have hu : Monotone u := by
    intro i j hij
    apply e.monotone
    show min i (k - 1) ≤ min j (k - 1)
    omega
  have huT : ∀ i, u i ∈ T := fun i => Finset.orderEmbOfFin_mem T rfl _
  have hus : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := fun i => hTsub _ (huT i)
  have hsurj : ∀ x ∈ T, ∃ p, p ≤ k - 1 ∧ u p = x := by
    intro x hx
    have : x ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨j, hj⟩ := this
    refine ⟨j.val, by omega, ?_⟩
    have : (⟨min j.val (k - 1), by omega⟩ : Fin k) = j := by
      ext; simp only; omega
    simp only [u, this, hj]
  set N := k - 1
  have hcoord : ∀ c : Fin 3, ∀ s t, s ∈ T → t ∈ T → 1 ≤ γ s c - γ t c →
      1 ≤ ∑ i ∈ Finset.range N, |γ (u (i + 1)) c - γ (u i) c| := by
    intro c s t hs ht h
    obtain ⟨p, hp, rfl⟩ := hsurj s hs
    obtain ⟨q, hq, rfl⟩ := hsurj t ht
    have := L3KB19585.abs_sub_le_sum (fun i => γ (u i) c) N q p hq hp
    have := le_abs_self (γ (u p) c - γ (u q) c)
    linarith
  have c0 := hcoord 0 s0 t0 (by simp [hT]) (by simp [hT]) h0
  have c1 := hcoord 1 s1 t1 (by simp [hT]) (by simp [hT]) h1
  have c2 := hcoord 2 s2 t2 (by simp [hT]) (by simp [hT]) h2
  have hS : 3 ≤ Real.sqrt 3 * ∑ i ∈ Finset.range N, ‖γ (u (i + 1)) - γ (u i)‖ := by
    rw [Finset.mul_sum]
    have : ∀ i ∈ Finset.range N, |γ (u (i + 1)) 0 - γ (u i) 0| + |γ (u (i + 1)) 1 - γ (u i) 1|
        + |γ (u (i + 1)) 2 - γ (u i) 2| ≤ Real.sqrt 3 * ‖γ (u (i + 1)) - γ (u i)‖ := by
      intro i _
      have := L3KB19585.norm_ge (γ (u (i + 1)) - γ (u i))
      simpa using this
    have := Finset.sum_le_sum this
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at this
    linarith
  have h3 : Real.sqrt 3 ≤ ∑ i ∈ Finset.range N, ‖γ (u (i + 1)) - γ (u i)‖ := by
    have hpos : 0 < Real.sqrt 3 := by positivity
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  calc ENNReal.ofReal (Real.sqrt 3)
      ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, ‖γ (u (i + 1)) - γ (u i)‖) :=
        ENNReal.ofReal_le_ofReal h3
    _ = ∑ i ∈ Finset.range N, edist (γ (u (i + 1))) (γ (u i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [edist_dist, dist_eq_norm]
    _ ≤ eVariationOn γ (Set.Icc 0 1) := eVariationOn.sum_le hu hus
