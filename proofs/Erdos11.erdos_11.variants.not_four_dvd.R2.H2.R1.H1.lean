import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H2_R1

/-!
# Proof of Erdos11.erdos_11.variants.not_four_dvd.R2.H2.R1.H1

For every odd `n` with `999 < n ≤ 1249`, there is `l < 10` such that `k = n - 2^l > 0`
has no square factor `d^2` with `2 ≤ d ≤ 35`, hence is squarefree since `k < 36^2 = 1296`.
-/

private lemma squarefree_of_no_sq_dvd {k : ℕ} (hk0 : 0 < k) (hk : k < 36 * 36)
    (h : ∀ d : Fin 34, ¬ (d.val + 2) * (d.val + 2) ∣ k) : Squarefree k := by
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · simp at hx; omega
  rcases eq_or_ne x 1 with rfl | hx1
  · exact isUnit_one
  have hx2 : 2 ≤ x := by omega
  have hle : x * x ≤ k := Nat.le_of_dvd hk0 hx
  have hx36 : x < 36 := by nlinarith
  have hd := h ⟨x - 2, by omega⟩
  have hsub : x - 2 + 2 = x := Nat.sub_add_cancel hx2
  simp only [hsub] at hd
  exact absurd hx hd

private def hasGoodShift (n : ℕ) : Bool :=
  (List.range 10).any fun l =>
    decide (2 ^ l < n) &&
    (List.range 34).all fun d => decide (¬ (d + 2) * (d + 2) ∣ (n - 2 ^ l))

private lemma check_all_odd :
    (List.range 250).all (fun i =>
      let n := i + 1000
      if n % 2 = 1 then hasGoodShift n else true) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H2_R1.H1 := by
  intro n hlo hhi hodd
  have hall := List.all_eq_true.mp check_all_odd (n - 1000) (List.mem_range.mpr (by omega))
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hsub : n - 1000 + 1000 = n := by omega
  simp only [hsub, hmod, ↓reduceIte, hasGoodShift, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at hall
  obtain ⟨l, _, hlt, hnodvd⟩ := hall
  refine ⟨n - 2 ^ l, l, squarefree_of_no_sq_dvd (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le n (2 ^ l)) (by omega)) ?_, by omega⟩
  intro d
  exact hnodvd d.val d.isLt
