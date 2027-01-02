import OMAStatements.S_oeis_a078703_c2
open PowerSeries Finset
open scoped PowerSeries.WithPiTopology
open OMA.S_oeis_a078703_c2
open scoped Classical

private def occurs (n i : ℕ) : Prop :=
  ∃ k : ℕ, n = (i+1)^2 + k * (2*i+1)

private lemma row (i n : ℕ) :
    coeff n ((X : PowerSeries ℚ)^((i+1)^2) * (1-X^(2*i+1))⁻¹) =
      if occurs n i then 1 else 0 := by
  let f := (X : PowerSeries ℚ)^((i+1)^2) * (1-X^(2*i+1))⁻¹
  have hf : f - f * X^(2*i+1) = X^((i+1)^2) := by
    calc
      _ = f * (1-X^(2*i+1)) := by ring
      _ = _ := by
        unfold f
        rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
  change coeff n f = _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) hf
    rw [map_sub, coeff_mul_X_pow', coeff_X_pow] at e
    by_cases h : 2*i+1 ≤ n
    · rw [if_pos h, ih (n-(2*i+1)) (by omega)] at e
      have recu : occurs n i ↔ n = (i+1)^2 ∨ occurs (n-(2*i+1)) i := by
        constructor
        · rintro ⟨_|k,hk⟩
          · left; simpa using hk
          · right; refine ⟨k, ?_⟩; rw [Nat.succ_mul] at hk; omega
        · rintro (he|⟨k,hk⟩)
          · exact ⟨0, by simpa using he⟩
          · exact ⟨k+1, by rw [Nat.succ_mul]; omega⟩
      rw [recu]
      by_cases he : n = (i+1)^2
      · have hn : ¬ occurs (n-(2*i+1)) i := by rintro ⟨k,hk⟩; omega
        rw [if_neg hn, if_pos he, sub_zero] at e
        rw [if_pos (Or.inl he)]
        exact e
      · simpa [he] using (sub_eq_zero.mp (by simpa [he] using e :
          coeff n f - (if occurs (n-(2*i+1)) i then 1 else 0) = 0))
    · have ho : occurs n i ↔ n = (i+1)^2 := by
        constructor
        · rintro ⟨_|k,hk⟩
          · simpa using hk
          · rw [Nat.succ_mul] at hk; omega
        · exact fun he => ⟨0, by simpa using he⟩
      simpa [h, ho] using e


private lemma squareTranslate (i k n : ℕ) :
    (k+i+1)^2 = n + k*(k+1) ↔ n = (i+1)^2 + k*(2*i+1) := by
  constructor <;> intro h <;> nlinarith

private lemma bounds {n i : ℕ} (h : occurs n i) : i < n := by
  obtain ⟨k,hk⟩ := h
  nlinarith [Nat.zero_le (k*(2*i+1))]

private lemma param {n x k : ℕ} (h : (x,k) ∈ squareWays n) :
    x = k + (x-k-1) + 1 ∧ n = (x-k-1+1)^2 + k*(2*(x-k-1)+1) := by
  simp [squareWays] at h
  have hx : k < x := by
    by_contra! hh
    nlinarith [Nat.mul_self_le_mul_self hh]
  refine ⟨by omega, (squareTranslate _ _ _).mp ?_⟩
  rw [show k + (x-k-1) + 1 = x by omega]
  exact h.2

private lemma countWays (n : ℕ) :
    (squareWays n).card = ((range n).filter (occurs n)).card := by
  apply card_bij (fun p _ => p.1-p.2-1)
  · rintro ⟨x,k⟩ h
    have ho : occurs n (x-k-1) := ⟨k, (param h).2⟩
    exact mem_filter.mpr ⟨mem_range.mpr (bounds ho), ho⟩
  · rintro ⟨x,k⟩ hx ⟨y,l⟩ hy he
    change x-k-1 = y-l-1 at he
    obtain ⟨h1,h2⟩ := param hx
    obtain ⟨h3,h4⟩ := param hy
    rw [he] at h2
    have hk : k = l := Nat.eq_of_mul_eq_mul_right (by omega)
      (Nat.add_left_cancel (h2.symm.trans h4))
    exact Prod.ext (by dsimp; omega) hk
  · intro i hi
    obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
    refine ⟨(k+i+1,k), ?_, by dsimp; omega⟩
    have hb : k+i+1 ≤ n := by nlinarith
    simp only [squareWays, mem_filter, mem_product, mem_Icc, mem_range]
    exact ⟨⟨⟨by omega, hb⟩, by omega⟩, (squareTranslate i k n).mpr hk⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a078703_c2.main := by
  apply (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mpr
  intro n
  simp only [row, coeff_mk, countWays]
  have hc : (∑ i ∈ range n, if occurs n i then (1 : ℚ) else 0) =
      (((range n).filter (occurs n)).card : ℚ) := by
    rw [← Finset.sum_filter]
    simp
  rw [← hc]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  exact if_neg (fun h => hi (mem_range.mpr (bounds h)))
