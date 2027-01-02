import OMAStatements.S_two_ququint_maximal_stabilizer_entropy

-- Reduction two-ququint-maximal-stabilizer-entropy.R4 of Exact maximum stabilizer Rényi entropy of two ququints
-- Credit: @ashishkore93-cloud
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R4

open OMA.S_two_ququint_maximal_stabilizer_entropy

/-- H1: Exact ω-free Weyl-to-Gram Parseval L⁴ identity for stabilizer purity on F₂ = (ℤ/5ℤ)². -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ,
    purity ψ =
      ∑ y : F2, ∑ z : F2,
        ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2

/-- H2: Open-band Gram remainder lower bound for 1/25 < ∑ m, ‖ψ m‖⁴ < 37/325. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let t : ℝ := ∑ m : F2, ‖ψ m‖ ^ 4
    (1 / 25 : ℝ) < t → t < 37 / 325 →
    (13 / 12 : ℝ) * (t - 1 / 25) * (37 / 325 - t) ≤
      2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0,
            ((∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) - (1 - t) / 24) ^ 2 +
      2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0,
            ‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 +
      ∑ y ∈ (Finset.univ : Finset F2).erase 0,
        ∑ z ∈ (((Finset.univ : Finset F2).erase 0).erase y).erase (-y),
          ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2

lemma f2_card : Fintype.card F2 = 25 := by
  simp [F2]

lemma erase_zero_card : ((Finset.univ : Finset F2).erase 0).card = 24 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2_card]

lemma ne_neg_of_ne_zero (y : F2) (hy : y ≠ 0) : y ≠ -y := by
  intro h
  apply hy
  funext i
  have hi : y i = -y i := congr_fun h i
  have h2 : y i + y i = 0 := by
    calc y i + y i = y i + -y i := by rw [← hi]
    _ = 0 := add_neg_cancel _
  have h3 : (3 : ZMod 5) + 3 = 1 := by decide
  calc y i = ((3 : ZMod 5) + 3) * y i := by rw [h3, one_mul]
  _ = 3 * (y i + y i) := by ring
  _ = 0 := by rw [h2, mul_zero]

lemma l4_ge_one_div_25 (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    (1 / 25 : ℝ) ≤ ∑ m : F2, ‖ψ m‖ ^ 4 := by
  have hnn : 0 ≤ ∑ m : F2, (‖ψ m‖ ^ 2 - (1 / 25 : ℝ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ m : F2, (‖ψ m‖ ^ 2 - (1 / 25 : ℝ)) ^ 2 =
        (∑ m : F2, ‖ψ m‖ ^ 4) - 1 / 25 := by
    have h1 :
        ∑ m : F2, (‖ψ m‖ ^ 2 - (1 / 25 : ℝ)) ^ 2 =
          ∑ m : F2, (‖ψ m‖ ^ 4 - (2 / 25 : ℝ) * ‖ψ m‖ ^ 2 + (1 / 625 : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, f2_card]
    have hnorm : ∑ m : F2, ‖ψ m‖ ^ 2 = 1 := hψ
    rw [hnorm]
    norm_num
    ring
  linarith

lemma trace_bijection (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    ∑ y : F2, ∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2 = 1 := by
  have h3 : (3 : ZMod 5) + 3 = 1 := by decide
  let e : F2 × F2 ≃ F2 × F2 :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => (fun i => 3 * (p.1 i + p.2 i), fun i => 3 * (p.1 i - p.2 i))
      left_inv := fun p => by
        ext i
        · change 3 * ((p.1 i + p.2 i) + (p.1 i - p.2 i)) = p.1 i
          calc 3 * ((p.1 i + p.2 i) + (p.1 i - p.2 i))
              = ((3 : ZMod 5) + 3) * p.1 i := by ring
          _ = p.1 i := by rw [h3, one_mul]
        · change 3 * ((p.1 i + p.2 i) - (p.1 i - p.2 i)) = p.2 i
          calc 3 * ((p.1 i + p.2 i) - (p.1 i - p.2 i))
              = ((3 : ZMod 5) + 3) * p.2 i := by ring
          _ = p.2 i := by rw [h3, one_mul]
      right_inv := fun p => by
        ext i
        · change 3 * (p.1 i + p.2 i) + 3 * (p.1 i - p.2 i) = p.1 i
          calc 3 * (p.1 i + p.2 i) + 3 * (p.1 i - p.2 i)
              = ((3 : ZMod 5) + 3) * p.1 i := by ring
          _ = p.1 i := by rw [h3, one_mul]
        · change 3 * (p.1 i + p.2 i) - 3 * (p.1 i - p.2 i) = p.2 i
          calc 3 * (p.1 i + p.2 i) - 3 * (p.1 i - p.2 i)
              = ((3 : ZMod 5) + 3) * p.2 i := by ring
          _ = p.2 i := by rw [h3, one_mul] }
  have hswap :
      ∑ y : F2, ∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2 =
        ∑ p : F2 × F2, ‖ψ (e p).1‖ ^ 2 * ‖ψ (e p).2‖ ^ 2 := by
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    rfl
  rw [hswap, Fintype.sum_equiv e _ (fun q : F2 × F2 => ‖ψ q.1‖ ^ 2 * ‖ψ q.2‖ ^ 2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hfac :
      ∑ a : F2, ∑ b : F2, ‖ψ a‖ ^ 2 * ‖ψ b‖ ^ 2 =
        (∑ a : F2, ‖ψ a‖ ^ 2) * (∑ b : F2, ‖ψ b‖ ^ 2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac, hψ, one_mul]

lemma diag_sum_erase (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    ∑ y ∈ (Finset.univ : Finset F2).erase 0,
      (∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) =
      1 - ∑ m : F2, ‖ψ m‖ ^ 4 := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset F2)
    (fun y => ∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) (Finset.mem_univ (0 : F2))
  have h0 :
      (∑ m : F2, ‖ψ (m + 0)‖ ^ 2 * ‖ψ (m - 0)‖ ^ 2) = ∑ m : F2, ‖ψ m‖ ^ 4 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [add_zero, sub_zero]
    ring
  have htot := trace_bijection ψ hψ
  linarith

lemma mul_star_self_eq_ofReal (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma norm_sq_diag (ψ : F2 → ℂ) (y : F2) :
    ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + y) * ψ (m - y))‖ ^ 2 =
      (∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) ^ 2 := by
  have hsum :
      (∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + y) * ψ (m - y))) =
        ((∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_star_self_eq_ofReal, norm_mul, mul_pow]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma norm_sq_antipodal (ψ : F2 → ℂ) (y : F2) :
    ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + -y) * ψ (m - -y))‖ ^ 2 =
      (∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) ^ 2 := by
  have hcongr :
      (∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + -y) * ψ (m - -y))) =
        ∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + y) * ψ (m - y)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm (ψ (m - y)) (ψ (m + y))]
  rw [hcongr, norm_sq_diag]

lemma norm_sq_border_symm (ψ : F2 → ℂ) (y : F2) :
    ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + 0) * ψ (m - 0))‖ ^ 2 =
      ‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 := by
  have hstar :
      star (∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + 0) * ψ (m - 0))) =
        ∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [add_zero, sub_zero, star_mul, star_star]
  rw [← norm_star, hstar]

lemma variance_sum_erase (f : F2 → ℝ) (s : ℝ)
    (hs : ∑ y ∈ (Finset.univ : Finset F2).erase 0, f y = s) :
    2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0, (f y) ^ 2 =
      s ^ 2 / 12 +
        2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0, (f y - s / 24) ^ 2 := by
  have hexp :
      ∑ y ∈ (Finset.univ : Finset F2).erase 0, (f y - s / 24) ^ 2 =
        ∑ y ∈ (Finset.univ : Finset F2).erase 0,
          ((f y) ^ 2 - (s / 12) * f y + s ^ 2 / 576) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, erase_zero_card, hs]
  norm_num
  ring

lemma gram_block_decomp (ψ : F2 → ℂ) (hψ : IsNormalized ψ) :
    let t : ℝ := ∑ m : F2, ‖ψ m‖ ^ 4
    (∑ y : F2, ∑ z : F2,
        ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2) =
      t ^ 2 + (1 - t) ^ 2 / 12 +
        2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0,
              ((∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) - (1 - t) / 24) ^ 2 +
        2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0,
              ‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 +
        ∑ y ∈ (Finset.univ : Finset F2).erase 0,
          ∑ z ∈ (((Finset.univ : Finset F2).erase 0).erase y).erase (-y),
            ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2 := by
  intro t
  let S : Finset F2 := (Finset.univ : Finset F2).erase 0
  let B : F2 → F2 → ℝ := fun y z =>
    ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2
  let D : F2 → ℝ := fun y => ∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2
  have houter :
      (∑ y : F2, ∑ z : F2, B y z) =
        (∑ z : F2, B 0 z) + ∑ y ∈ S, ∑ z : F2, B y z := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset F2) (fun y => ∑ z : F2, B y z)
      (Finset.mem_univ (0 : F2))]
  have hy0 :
      (∑ z : F2, B 0 z) =
        t ^ 2 + ∑ z ∈ S, ‖∑ m : F2, ψ m * ψ m * star (ψ (m + z) * ψ (m - z))‖ ^ 2 := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset F2) (fun z => B 0 z)
      (Finset.mem_univ (0 : F2))]
    congr 1
    · have hB00 : B 0 0 = (∑ m : F2, ‖ψ (m + 0)‖ ^ 2 * ‖ψ (m - 0)‖ ^ 2) ^ 2 :=
        norm_sq_diag ψ 0
      rw [hB00]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [add_zero, sub_zero]
      ring
    · refine Finset.sum_congr rfl fun z _ => ?_
      change ‖∑ m : F2, ψ (m + 0) * ψ (m - 0) * star (ψ (m + z) * ψ (m - z))‖ ^ 2 = _
      simp only [add_zero, sub_zero]
  have hy_ne :
      ∑ y ∈ S, ∑ z : F2, B y z =
        ∑ y ∈ S,
          (‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 +
            (D y ^ 2 + (D y ^ 2 + ∑ z ∈ (S.erase y).erase (-y), B y z))) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy0' : y ≠ 0 := (Finset.mem_erase.mp hy).1
    have hny_mem : -y ∈ S.erase y := by
      rw [Finset.mem_erase]
      refine ⟨(ne_neg_of_ne_zero y hy0').symm, ?_⟩
      rw [Finset.mem_erase]
      exact ⟨neg_ne_zero.mpr hy0', Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ : Finset F2) (fun z => B y z)
      (Finset.mem_univ (0 : F2))]
    rw [← Finset.add_sum_erase S (fun z => B y z) hy]
    rw [← Finset.add_sum_erase (S.erase y) (fun z => B y z) hny_mem]
    have h1 : B y 0 = ‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 :=
      norm_sq_border_symm ψ y
    have h2 : B y y = D y ^ 2 := norm_sq_diag ψ y
    have h3 : B y (-y) = D y ^ 2 := norm_sq_antipodal ψ y
    rw [h1, h2, h3]
  have hvar :
      2 * ∑ y ∈ S, (D y) ^ 2 =
        (1 - t) ^ 2 / 12 + 2 * ∑ y ∈ S, (D y - (1 - t) / 24) ^ 2 :=
    variance_sum_erase D (1 - t) (diag_sum_erase ψ hψ)
  change (∑ y : F2, ∑ z : F2, B y z) = _
  rw [houter, hy0, hy_ne]
  simp only [Finset.sum_add_distrib]
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_two_ququint_maximal_stabilizer_entropy.main := by
  intro h1 h2 ψ hψ
  let t : ℝ := ∑ m : F2, ‖ψ m‖ ^ 4
  have hpur :
      purity ψ =
        t ^ 2 + (1 - t) ^ 2 / 12 +
          2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0,
                ((∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) - (1 - t) / 24) ^ 2 +
          2 * ∑ y ∈ (Finset.univ : Finset F2).erase 0,
                ‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 +
          ∑ y ∈ (Finset.univ : Finset F2).erase 0,
            ∑ z ∈ (((Finset.univ : Finset F2).erase 0).erase y).erase (-y),
              ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2 := by
    rw [h1 ψ]
    exact gram_block_decomp ψ hψ
  have hpoly :
      t ^ 2 + (1 - t) ^ 2 / 12 +
        (13 / 12 : ℝ) * (t - 1 / 25) * (37 / 325 - t) = 49 / 625 := by
    ring
  have ht_ge : (1 / 25 : ℝ) ≤ t := l4_ge_one_div_25 ψ hψ
  by_cases hband : (1 / 25 : ℝ) < t ∧ t < 37 / 325
  · have hrem := h2 ψ hψ hband.1 hband.2
    linarith
  · have hdiag_nn :
        0 ≤ ∑ y ∈ (Finset.univ : Finset F2).erase 0,
              ((∑ m : F2, ‖ψ (m + y)‖ ^ 2 * ‖ψ (m - y)‖ ^ 2) - (1 - t) / 24) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hbord_nn :
        0 ≤ ∑ y ∈ (Finset.univ : Finset F2).erase 0,
              ‖∑ m : F2, ψ m * ψ m * star (ψ (m + y) * ψ (m - y))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hoff_nn :
        0 ≤ ∑ y ∈ (Finset.univ : Finset F2).erase 0,
              ∑ z ∈ (((Finset.univ : Finset F2).erase 0).erase y).erase (-y),
                ‖∑ m : F2, ψ (m + y) * ψ (m - y) * star (ψ (m + z) * ψ (m - z))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod_le : (t - 1 / 25) * (37 / 325 - t) ≤ 0 := by
      rcases eq_or_lt_of_le ht_ge with hEq | hGt
      · rw [← hEq]
        norm_num
      · have hGe : (37 / 325 : ℝ) ≤ t := by
          by_contra hlt
          push Not at hlt
          exact hband ⟨hGt, hlt⟩
        nlinarith
    nlinarith

end OMA.R_two_ququint_maximal_stabilizer_entropy_R4
