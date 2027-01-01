import OMAStatements.S_arxiv_2211_15110_c2

/-!
# Proof of `arxiv-2211.15110-c2`

Self-contained proof of inequality (1.7) with its equality clause, the explicit
rectangular-box PDE solution and boundary-integral limit (eqs. (1.2), (recsolution),
(jisuan1), (left1)), the perimeter corollary (recin0) with its equality clause,
and the equilateral-triangle fundamental modes, explicit solution (equisolution),
and strict bound (stt).
Credit: @yhay81
-/

open MeasureTheory Set Filter

namespace OMA.P_arxiv_2211_15110_c2

open OMA.S_arxiv_2211_15110_c2

-- Elementary symmetric polynomial identities
private lemma sigma_self {n : ℕ} (a : Fin n → ℝ) :
    sigma a n = ∏ i : Fin n, a i := by
  unfold sigma
  have h : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext s; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hs; exact Finset.eq_univ_of_card s (by simpa using hs)
    · rintro rfl; simp
  rw [h, Finset.sum_singleton]

private lemma sigma_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    0 < sigma a n := by
  rw [sigma_self]
  exact Finset.prod_pos fun i _ => ha i

private lemma sigma_n_sub_one {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    sigma a (n - 1) = ∑ i : Fin n, sigma a n / a i := by
  rw [sigma_self]
  unfold sigma
  symm
  refine Finset.sum_bij (fun i _ => Finset.univ.erase i) ?_ ?_ ?_ ?_
  · intro i _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · intro i₁ _ i₂ _ h
    by_contra hne
    have hmem : i₁ ∈ Finset.univ.erase i₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
    rw [← h] at hmem
    exact (Finset.notMem_erase i₁ Finset.univ) hmem
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hc : (Finset.univ \ s).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hs.1
      rw [Finset.card_univ, Fintype.card_fin, hs.2] at hadd; omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    refine ⟨i, Finset.mem_univ i, ?_⟩
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hne
      by_contra hnot
      have hj : j ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩
      rw [hi, Finset.mem_singleton] at hj
      exact hne hj
    · intro hjs heq
      subst heq
      have hj : j ∈ Finset.univ \ s := by rw [hi]; simp
      exact (Finset.mem_sdiff.mp hj).2 hjs
  · intro i _
    have hmul : (∏ j ∈ Finset.univ.erase i, a j) * a i = ∏ j : Fin n, a j :=
      Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
    have hne : a i ≠ 0 := (ha i).ne'
    exact ((eq_div_iff hne).mpr hmul).symm

private lemma sigma_n_sub_two_two_mul {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    2 * sigma a (n - 2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, sigma a n / (a i * a j) := by
  have hrew : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, sigma a n / (a i * a j) =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        sigma a n / (a p.1 * a p.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ fun _ _ => rfl
    ext j; simp [ne_comm]
  rw [hrew, sigma_self]
  unfold sigma
  have hfib : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - 2),
      ∑ p ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).filter
          (fun p => (Finset.univ.erase p.1).erase p.2 = s),
        (∏ k : Fin n, a k) / (a p.1 * a p.2) =
      2 * ∏ k ∈ s, a k := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    have hc : (Finset.univ \ s).card = 2 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hs.1
      rw [Finset.card_univ, Fintype.card_fin, hs.2] at hadd; omega
    obtain ⟨u, v, huv, hcomp⟩ := Finset.card_eq_two.mp hc
    have hset : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).filter
        (fun p => (Finset.univ.erase p.1).erase p.2 = s) = {(u, v), (v, u)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy, heq⟩
        have hx : x ∈ Finset.univ \ s := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ x, ?_⟩
          rw [← heq]; simp
        have hy : y ∈ Finset.univ \ s := by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ y, ?_⟩
          rw [← heq]; simp
        rw [hcomp, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨huv, ?_⟩
          ext k
          have := Finset.ext_iff.mp hcomp k
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at this
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
        · refine ⟨huv.symm, ?_⟩
          ext k
          have := Finset.ext_iff.mp hcomp k
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton] at this
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
    rw [hset, Finset.sum_pair (by intro h; exact huv (congrArg Prod.fst h))]
    have hs_eq : (Finset.univ.erase u).erase v = s := by
      ext k
      have := Finset.ext_iff.mp hcomp k
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at this
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    have hprod_eq : (∏ k ∈ s, a k) * (a u * a v) = ∏ k : Fin n, a k := by
      rw [← hs_eq, ← mul_assoc]
      have h1 := Finset.prod_erase_mul (Finset.univ.erase u) a (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
      have h2 := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ u)
      calc (∏ k ∈ (Finset.univ.erase u).erase v, a k) * a u * a v
          = ((∏ k ∈ (Finset.univ.erase u).erase v, a k) * a v) * a u := by ring
        _ = (∏ k ∈ Finset.univ.erase u, a k) * a u := by rw [h1]
        _ = ∏ k : Fin n, a k := h2
    have hne : a u * a v ≠ 0 := mul_ne_zero (ha u).ne' (ha v).ne'
    have hdiv : (∏ k : Fin n, a k) / (a u * a v) = ∏ k ∈ s, a k :=
      (div_eq_iff hne).mpr hprod_eq.symm
    have hdiv' : (∏ k : Fin n, a k) / (a v * a u) = ∏ k ∈ s, a k := by
      rw [mul_comm]; exact hdiv
    rw [hdiv, hdiv']; ring
  rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Fin n × Fin n => (Finset.univ.erase p.1).erase p.2)
    (t := (Finset.univ : Finset (Fin n)).powersetCard (n - 2))]
  · apply Finset.sum_congr rfl; intro s hs; exact hfib s hs
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.2.symm, Finset.mem_univ p.2⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
    omega

-- Jordan-type cotangent lower bound with strictness for θ ∈ (0, π / 2)
private lemma one_div_tan_ge_jordan {θ : ℝ} (h0 : 0 < θ) (hhi : θ ≤ Real.pi / 2) :
    (2 / Real.pi) * (Real.pi / 2 - θ) / θ ≤ 1 / Real.tan θ := by
  have hcos_eq : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
  have hsin_lo : (2 / Real.pi) * (Real.pi / 2 - θ) ≤ Real.sin (Real.pi / 2 - θ) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hsin_hi : Real.sin θ ≤ θ := (Real.sin_lt h0).le
  have htan : 1 / Real.tan θ = Real.cos θ / Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, one_div_div]
  rw [htan, hcos_eq]
  have hnum_nn : 0 ≤ (2 / Real.pi) * (Real.pi / 2 - θ) := by positivity
  calc (2 / Real.pi) * (Real.pi / 2 - θ) / θ
      ≤ (2 / Real.pi) * (Real.pi / 2 - θ) / Real.sin θ :=
        div_le_div_of_nonneg_left hnum_nn hsin_pos hsin_hi
    _ ≤ Real.sin (Real.pi / 2 - θ) / Real.sin θ :=
        div_le_div_of_nonneg_right hsin_lo hsin_pos.le

private lemma one_div_tan_gt_jordan {θ : ℝ} (h0 : 0 < θ) (hhi : θ < Real.pi / 2) :
    (2 / Real.pi) * (Real.pi / 2 - θ) / θ < 1 / Real.tan θ := by
  have hcos_eq : Real.cos θ = Real.sin (Real.pi / 2 - θ) := (Real.sin_pi_div_two_sub θ).symm
  have hsin_lo : (2 / Real.pi) * (Real.pi / 2 - θ) ≤ Real.sin (Real.pi / 2 - θ) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hsin_hi : Real.sin θ < θ := Real.sin_lt h0
  have htan : 1 / Real.tan θ = Real.cos θ / Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, one_div_div]
  rw [htan, hcos_eq]
  have hnum_pos : 0 < (2 / Real.pi) * (Real.pi / 2 - θ) := by
    have : 0 < Real.pi / 2 - θ := by linarith
    positivity
  calc (2 / Real.pi) * (Real.pi / 2 - θ) / θ
      < (2 / Real.pi) * (Real.pi / 2 - θ) / Real.sin θ :=
        div_lt_div_of_pos_left hnum_pos hsin_pos hsin_hi
    _ ≤ Real.sin (Real.pi / 2 - θ) / Real.sin θ :=
        div_le_div_of_nonneg_right hsin_lo hsin_pos.le

-- Algebraic lower bound after applying Jordan's inequality
private lemma box_jordan_ge_rhs {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ}
    (hanti : Antitone a) (ha : ∀ i, 0 < a i) :
    let a₀ := a ⟨0, by omega⟩
    let S := (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
      2 ^ n * (sigma a n / a i ^ 2) * (1 - a i / a₀)) + 2 ^ (n + 1) * sigma a (n - 2)
    boxRHS a ≤ S ∧ (S = boxRHS a ↔ ∀ i : Fin n, a i = a₀) := by
  intro a₀ S
  let idx0 : Fin n := ⟨0, by omega⟩
  let rest : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < i.val)
  have hrest_eq : rest = Finset.univ.erase idx0 := by
    ext i; simp only [rest, idx0, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, ne_eq, Fin.ext_iff]
    omega
  have hσ_pos : 0 < sigma a n := sigma_pos ha
  have ha0_pos : 0 < a₀ := ha idx0
  let d1 : ℝ := sigma a n / a₀
  let d2 : ℝ := ∑ i ∈ rest, d1 / a i
  have hd1_pos : 0 < d1 := div_pos hσ_pos ha0_pos
  have hσ1_split : sigma a (n - 1) = d1 + a₀ * d2 := by
    rw [sigma_n_sub_one (by omega) ha, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0),
      ← hrest_eq]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [d1]; field_simp [ha0_pos.ne', (ha i).ne']
  have hσ2_split : 2 * sigma a (n - 2) =
      2 * (∑ i ∈ rest, sigma a n / (a₀ * a i)) +
      ∑ i ∈ rest, ∑ j ∈ rest.erase i, sigma a n / (a i * a j) := by
    rw [sigma_n_sub_two_two_mul hn ha,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0), ← hrest_eq]
    have hsplit : ∑ i ∈ rest, ∑ j ∈ Finset.univ.erase i, sigma a n / (a i * a j) =
        (∑ i ∈ rest, sigma a n / (a i * a₀)) +
        ∑ i ∈ rest, ∑ j ∈ rest.erase i, sigma a n / (a i * a j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have h0_mem : idx0 ∈ Finset.univ.erase i := by
        rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ idx0⟩
        intro heq; rw [hrest_eq, Finset.mem_erase] at hi; exact hi.1 heq.symm
      rw [← Finset.add_sum_erase (Finset.univ.erase i) _ h0_mem]
      congr 1
      apply Finset.sum_congr _ fun _ _ => rfl
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, hrest_eq]
      tauto
    rw [hsplit]
    have hsym : ∑ i ∈ rest, sigma a n / (a i * a₀) = ∑ i ∈ rest, sigma a n / (a₀ * a i) := by
      apply Finset.sum_congr rfl; intro i _; rw [mul_comm]
    rw [hsym]; ring
  have hsum_sq : (∑ i ∈ rest, sigma a n / a i ^ 2) +
      ∑ i ∈ rest, ∑ j ∈ rest.erase i, sigma a n / (a i * a j) =
      a₀ * (d2 ^ 2 / d1) := by
    have hLHS : (∑ i ∈ rest, sigma a n / a i ^ 2) +
        ∑ i ∈ rest, ∑ j ∈ rest.erase i, sigma a n / (a i * a j) =
        ∑ i ∈ rest, ∑ j ∈ rest, sigma a n / (a i * a j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      rw [← Finset.add_sum_erase rest _ hi]; ring
    rw [hLHS]
    have hfact : ∑ i ∈ rest, ∑ j ∈ rest, sigma a n / (a i * a j) =
        sigma a n * (∑ i ∈ rest, 1 / a i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      field_simp [(ha i).ne', (ha j).ne']
    have hd2_eq : d2 = d1 * ∑ i ∈ rest, 1 / a i := by
      dsimp only [d2]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hfact, hd2_eq]
    dsimp only [d1]; field_simp [ha0_pos.ne', hσ_pos.ne']
  have hS_eq : S = 2 ^ n * (a₀ * d2 / sigma a n) * sigma a (n - 1) := by
    have hlin : ∑ i ∈ rest, (sigma a n / a i ^ 2) * (1 - a i / a₀) =
        (∑ i ∈ rest, sigma a n / a i ^ 2) - ∑ i ∈ rest, sigma a n / (a₀ * a i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      field_simp [ha0_pos.ne', (ha i).ne']
    have hd2_alt : ∑ i ∈ rest, sigma a n / (a₀ * a i) = d2 := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only [d1]; field_simp [ha0_pos.ne', (ha i).ne']
    have hS1 : S = 2 ^ n * ((∑ i ∈ rest, (sigma a n / a i ^ 2) * (1 - a i / a₀)) +
        2 * sigma a (n - 2)) := by
      dsimp only [S]
      have hs_pull : ∑ i ∈ rest, 2 ^ n * (sigma a n / a i ^ 2) * (1 - a i / a₀) =
          2 ^ n * ∑ i ∈ rest, (sigma a n / a i ^ 2) * (1 - a i / a₀) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [show (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 by ring]
      change (∑ i ∈ rest, 2 ^ n * (sigma a n / a i ^ 2) * (1 - a i / a₀)) +
        2 ^ n * 2 * sigma a (n - 2) = _
      rw [hs_pull]; ring
    rw [hS1, hlin, hσ2_split]
    have hmid : (∑ i ∈ rest, sigma a n / a i ^ 2) - (∑ i ∈ rest, sigma a n / (a₀ * a i)) +
        (2 * (∑ i ∈ rest, sigma a n / (a₀ * a i)) +
          ∑ i ∈ rest, ∑ j ∈ rest.erase i, sigma a n / (a i * a j)) =
        a₀ * (d2 ^ 2 / d1) + d2 := by
      linarith [hsum_sq, hd2_alt]
    rw [hmid, hσ1_split]
    dsimp only [d1]
    field_simp [ha0_pos.ne', hσ_pos.ne']; ring
  have hdiff : S - boxRHS a =
      2 ^ n * sigma a (n - 1) / ((n : ℝ) * sigma a n) * (a₀ * d2 - ((n : ℝ) - 1) * d1) := by
    rw [hS_eq]; unfold boxRHS
    rw [hσ1_split]
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp [hn_ne, hσ_pos.ne']; ring
  have hcard_rest : rest.card = n - 1 := by
    rw [hrest_eq, Finset.card_erase_of_mem (Finset.mem_univ idx0), Finset.card_univ, Fintype.card_fin]
  have hcore_eq : a₀ * d2 - ((n : ℝ) - 1) * d1 = d1 * ∑ i ∈ rest, (a₀ / a i - 1) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have h1 : a₀ * d2 = ∑ i ∈ rest, d1 * (a₀ / a i) := by
      dsimp only [d2]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, Finset.mul_sum, show ∑ x ∈ rest, d1 * (a₀ / a x - 1) =
        ∑ x ∈ rest, (d1 * (a₀ / a x) - d1) by apply Finset.sum_congr rfl; intro x _; ring,
      Finset.sum_sub_distrib, Finset.sum_const, hcard_rest, nsmul_eq_mul, hcast]
  have hterm_nn : ∀ i ∈ rest, 0 ≤ a₀ / a i - 1 := by
    intro i _
    have hle : a i ≤ a₀ := hanti (Nat.zero_le i.val)
    have h1 : 1 ≤ a₀ / a i := (one_le_div (ha i)).mpr hle
    linarith
  have hpref_pos : 0 < 2 ^ n * sigma a (n - 1) / ((n : ℝ) * sigma a n) := by
    have hrest_ne : rest.Nonempty := ⟨⟨1, by omega⟩, by simp [rest]⟩
    have hd2_pos : 0 < d2 := Finset.sum_pos (fun i _ => div_pos hd1_pos (ha i)) hrest_ne
    have hσ1_pos : 0 < sigma a (n - 1) := by rw [hσ1_split]; positivity
    positivity
  have hcore_nn : 0 ≤ a₀ * d2 - ((n : ℝ) - 1) * d1 := by
    rw [hcore_eq]
    exact mul_nonneg hd1_pos.le (Finset.sum_nonneg hterm_nn)
  refine ⟨by linarith [mul_nonneg hpref_pos.le hcore_nn], ?_⟩
  constructor
  · intro heq
    have h0 : a₀ * d2 - ((n : ℝ) - 1) * d1 = 0 := by
      have : 2 ^ n * sigma a (n - 1) / ((n : ℝ) * sigma a n) * (a₀ * d2 - ((n : ℝ) - 1) * d1) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left hpref_pos.ne'
    rw [hcore_eq] at h0
    have hsum0 : ∑ i ∈ rest, (a₀ / a i - 1) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hd1_pos.ne'
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0
    intro i
    by_cases hi : i.val = 0
    · congr 1; exact Fin.ext hi
    · have him : i ∈ rest := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩
      have hsub := hall0 i him
      have hdiv : a₀ / a i = 1 := by linarith
      have hm := (div_eq_iff (ha i).ne').mp hdiv
      linarith
  · intro hall
    have hsum0 : ∑ i ∈ rest, (a₀ / a i - 1) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [hall i, div_self ha0_pos.ne', sub_self]
    rw [hcore_eq, hsum0, mul_zero, mul_zero] at hdiff
    linarith

-- Inequality (1.7) and its equality clause
private lemma ineq_1_7_and_eq {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (hanti : Antitone a) (ha : ∀ i, 0 < a i) :
    boxRHS a ≤ boxLHS hn a ∧ (boxLHS hn a = boxRHS a ↔ ∀ i : Fin n, a i = a ⟨0, by omega⟩) := by
  let a₀ := a ⟨0, by omega⟩
  let rest : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < i.val)
  let S := (∑ i ∈ rest, 2 ^ n * (sigma a n / a i ^ 2) * (1 - a i / a₀)) +
    2 ^ (n + 1) * sigma a (n - 2)
  have hσ_pos : 0 < sigma a n := sigma_pos ha
  have ha0_pos : 0 < a₀ := ha ⟨0, by omega⟩
  have hterm_le : ∀ i ∈ rest,
      2 ^ n * (sigma a n / a i ^ 2) * (1 - a i / a₀) ≤
      2 ^ (n - 1) * Real.pi * (sigma a n / (a₀ * a i)) *
        (1 / Real.tan (Real.pi / 2 * (a i / a₀))) := by
    intro i _
    have hle : a i ≤ a₀ := hanti (Nat.zero_le i.val)
    have hθ0 : 0 < Real.pi / 2 * (a i / a₀) := by have := ha i; positivity
    have hθ1 : Real.pi / 2 * (a i / a₀) ≤ Real.pi / 2 := by
      have : a i / a₀ ≤ 1 := (div_le_one ha0_pos).mpr hle
      nlinarith [Real.pi_pos]
    have hj := one_div_tan_ge_jordan hθ0 hθ1
    have hc_pos : 0 < 2 ^ (n - 1) * Real.pi * (sigma a n / (a₀ * a i)) := by
      have := ha i; positivity
    have hL : 2 ^ n * (sigma a n / a i ^ 2) * (1 - a i / a₀) =
        2 ^ (n - 1) * Real.pi * (sigma a n / (a₀ * a i)) *
          ((2 / Real.pi) * (Real.pi / 2 - Real.pi / 2 * (a i / a₀)) /
            (Real.pi / 2 * (a i / a₀))) := by
      have h2 : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h2]; field_simp [Real.pi_ne_zero, ha0_pos.ne', (ha i).ne']
    rw [hL]
    exact mul_le_mul_of_nonneg_left hj hc_pos.le
  have hLHS_ge_S : S ≤ boxLHS hn a := by
    dsimp only [S, boxLHS]
    linarith [Finset.sum_le_sum hterm_le]
  obtain ⟨hS_ge, hS_eq⟩ := box_jordan_ge_rhs hn hanti ha
  refine ⟨le_trans hS_ge hLHS_ge_S, ?_⟩
  constructor
  · intro heq
    have hLHS_eq_S : boxLHS hn a = S := by linarith
    exact hS_eq.mp (by linarith)
  · intro hall
    have hLHS_eq_S : boxLHS hn a = S := by
      dsimp only [boxLHS, S]
      congr 1; apply Finset.sum_congr rfl; intro i _
      rw [hall i, div_self ha0_pos.ne', mul_one, Real.tan_pi_div_two]
      simp
    rw [hLHS_eq_S]
    exact hS_eq.mpr hall

-- Maclaurin bound for the perimeter corollary (recin0)
private lemma pow_div_self_eq (x : ℝ) (k : ℕ) (hx : x ≠ 0) (hk : 1 ≤ k) :
    x ^ k / x = x ^ (k - 1) := by
  have h1 : x ^ k = x ^ (k - 1) * x := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [h1]; field_simp [hx]

private lemma maclaurin_sigma {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    sigma a n ≤ (sigma a (n - 1) / (n : ℝ)) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  have hσ_pos : 0 < sigma a n := sigma_pos ha
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (1 : ℝ) / (n : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) / (n : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp [this]
  have hz_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ sigma a n / a i :=
    fun i _ => div_nonneg hσ_pos.le (ha i).le
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => (1 : ℝ) / (n : ℝ)) (fun i => sigma a n / a i) hw_nn hw_sum hz_nn
  have hprod : ∏ i : Fin n, (sigma a n / a i) ^ ((1 : ℝ) / (n : ℝ)) =
      sigma a n ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    rw [Real.finsetProd_rpow (Finset.univ : Finset (Fin n)) (fun i => sigma a n / a i) hz_nn]
    have hp : ∏ i : Fin n, sigma a n / a i = sigma a n ^ (n - 1) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← sigma_self]
      exact pow_div_self_eq (sigma a n) n hσ_pos.ne' (by omega)
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hσ_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hsum : ∑ i : Fin n, (1 : ℝ) / (n : ℝ) * (sigma a n / a i) = sigma a (n - 1) / (n : ℝ) := by
    rw [← Finset.mul_sum, ← sigma_n_sub_one (by omega) ha]; ring
  rw [hprod, hsum] at hamgm
  have hpos_r : 0 < (n : ℝ) / ((n : ℝ) - 1) := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    positivity
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hσ_pos.le _) hamgm hpos_r.le
  rw [← Real.rpow_mul hσ_pos.le] at hpow
  have hexp : ((n : ℝ) - 1) / (n : ℝ) * ((n : ℝ) / ((n : ℝ) - 1)) = 1 := by
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    field_simp [h1, h2]
  rwa [hexp, Real.rpow_one] at hpow

-- Box PDE solution, Neumann BCs, face integral, and limit
private lemma box_pde_and_limit {n : ℕ} (hn : 2 ≤ n) (a : Fin n → ℝ)
    (hanti : Antitone a) (ha : ∀ i, 0 < a i) :
    let a₀ := a ⟨0, by omega⟩
    let μ₂ := (Real.pi / (2 * a₀)) ^ 2
    (∀ c ∈ Set.Ioo 0 μ₂,
      (∀ i : Fin n, 0 < Real.sin (Real.sqrt c * a i)) ∧
      (∀ x : Fin n → ℝ,
        (∑ i : Fin n, iteratedDeriv 2 (fun t => boxU c a (Function.update x i t)) (x i)) +
          c * boxU c a x = 0) ∧
      (∀ (i : Fin n) (x : Fin n → ℝ),
        deriv (fun t => boxU c a (Function.update x i t)) (a i) = -1 ∧
        -deriv (fun t => boxU c a (Function.update x i t)) (-a i) = -1) ∧
      boxBoundaryInt c a =
        ∑ i : Fin n,
          ((1 / Real.sqrt c) * (2 ^ n * sigma a n / a i) *
              (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) +
            (1 / c) * (2 ^ n * sigma a n / a i) *
              ∑ j ∈ Finset.univ.erase i, (1 / a j))) ∧
    Filter.Tendsto (fun c => c * boxBoundaryInt c a) (nhdsWithin μ₂ (Set.Iio μ₂))
      (nhds (boxLHS hn a)) := by
  intro a₀ μ₂
  have ha0_pos : 0 < a₀ := ha ⟨0, by omega⟩
  have hμ2_pos : 0 < μ₂ := by positivity
  have hsqrt_μ2 : Real.sqrt μ₂ = Real.pi / (2 * a₀) :=
    Real.sqrt_sq (by positivity)
  have hbox_d1 : ∀ (c : ℝ) (hc : 0 < c) (i : Fin n) (x : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s => boxU c a (Function.update x i s))
        (-Real.sin (Real.sqrt c * t) / Real.sin (Real.sqrt c * a i)) t := by
    intro c hc i x t
    let K : ℝ := (1 / Real.sqrt c) *
      ∑ j ∈ Finset.univ.erase i, Real.cos (Real.sqrt c * x j) / Real.sin (Real.sqrt c * a j)
    have hfun : (fun s => boxU c a (Function.update x i s)) =
        fun s => K + (1 / Real.sqrt c) * (Real.cos (Real.sqrt c * s) / Real.sin (Real.sqrt c * a i)) := by
      ext s; dsimp only [boxU, K]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self]
      have hrest : ∑ j ∈ Finset.univ.erase i,
          Real.cos (Real.sqrt c * Function.update x i s j) / Real.sin (Real.sqrt c * a j) =
          ∑ j ∈ Finset.univ.erase i,
            Real.cos (Real.sqrt c * x j) / Real.sin (Real.sqrt c * a j) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hrest]; ring
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => Real.sqrt c * s) (Real.sqrt c) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.sqrt c)
    have hcos : HasDerivAt (fun s : ℝ => Real.cos (Real.sqrt c * s))
        (-Real.sin (Real.sqrt c * t) * Real.sqrt c) t :=
      ((Real.hasDerivAt_cos (Real.sqrt c * t)).comp t hlin).congr_deriv (by ring)
    refine ((hasDerivAt_const t K).add ((hcos.div_const _).const_mul (1 / Real.sqrt c))).congr_deriv ?_
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [hsc]; ring
  have hmain_c : ∀ c ∈ Set.Ioo 0 μ₂,
      (∀ i : Fin n, 0 < Real.sin (Real.sqrt c * a i)) ∧
      (∀ x : Fin n → ℝ,
        (∑ i : Fin n, iteratedDeriv 2 (fun t => boxU c a (Function.update x i t)) (x i)) +
          c * boxU c a x = 0) ∧
      (∀ (i : Fin n) (x : Fin n → ℝ),
        deriv (fun t => boxU c a (Function.update x i t)) (a i) = -1 ∧
        -deriv (fun t => boxU c a (Function.update x i t)) (-a i) = -1) ∧
      boxBoundaryInt c a =
        ∑ i : Fin n,
          ((1 / Real.sqrt c) * (2 ^ n * sigma a n / a i) *
              (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) +
            (1 / c) * (2 ^ n * sigma a n / a i) *
              ∑ j ∈ Finset.univ.erase i, (1 / a j)) := by
    intro c ⟨hc0, hc1⟩
    have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
    have hsin_pos : ∀ i : Fin n, 0 < Real.sin (Real.sqrt c * a i) := by
      intro i
      apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hsc_pos (ha i))
      have hlt_sc : Real.sqrt c < Real.pi / (2 * a₀) := by
        rw [← hsqrt_μ2]; exact Real.sqrt_lt_sqrt hc0.le hc1
      have hle_a : a i ≤ a₀ := hanti (Nat.zero_le i.val)
      have h1 : Real.sqrt c * a i ≤ Real.sqrt c * a₀ := mul_le_mul_of_nonneg_left hle_a hsc_pos.le
      have h2 : Real.sqrt c * a₀ < Real.pi / 2 := by
        calc Real.sqrt c * a₀ < (Real.pi / (2 * a₀)) * a₀ := mul_lt_mul_of_pos_right hlt_sc ha0_pos
          _ = Real.pi / 2 := by field_simp [ha0_pos.ne']
      linarith [Real.pi_pos]
    refine ⟨hsin_pos, ?_, ?_, ?_⟩
    · intro x
      have hd2 : ∀ i : Fin n,
          iteratedDeriv 2 (fun t => boxU c a (Function.update x i t)) (x i) =
          -Real.sqrt c * (Real.cos (Real.sqrt c * x i) / Real.sin (Real.sqrt c * a i)) := by
        intro i
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        have hd_eq : deriv (fun t => boxU c a (Function.update x i t)) =
            fun t => -Real.sin (Real.sqrt c * t) / Real.sin (Real.sqrt c * a i) := by
          ext t; exact (hbox_d1 c hc0 i x t).deriv
        rw [hd_eq]
        have hlin : HasDerivAt (fun s : ℝ => Real.sqrt c * s) (Real.sqrt c) (x i) := by
          simpa using (hasDerivAt_id (x i)).const_mul (Real.sqrt c)
        have hsin : HasDerivAt (fun s : ℝ => -Real.sin (Real.sqrt c * s))
            (-Real.cos (Real.sqrt c * x i) * Real.sqrt c) (x i) :=
          (((Real.hasDerivAt_sin (Real.sqrt c * x i)).comp (x i) hlin).neg).congr_deriv (by ring)
        rw [(hsin.div_const _).deriv]; ring
      simp_rw [hd2]
      dsimp only [boxU]
      have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
      rw [← Finset.mul_sum]
      have : c * (1 / Real.sqrt c) = Real.sqrt c := by
        calc c * (1 / Real.sqrt c) = (Real.sqrt c * Real.sqrt c) * (1 / Real.sqrt c) := by rw [hsq]
          _ = Real.sqrt c := by field_simp [hsc_pos.ne']
      rw [← mul_assoc, this]; ring
    · intro i x
      have hsn : Real.sin (Real.sqrt c * a i) ≠ 0 := (hsin_pos i).ne'
      constructor
      · rw [(hbox_d1 c hc0 i x (a i)).deriv]
        field_simp [hsn]
      · rw [(hbox_d1 c hc0 i x (-a i)).deriv, mul_neg, Real.sin_neg]
        field_simp [hsn]
    · unfold boxBoundaryInt
      have hint : ∀ j : Fin n,
          ∫ t in (-a j)..(a j), Real.cos (Real.sqrt c * t) / (Real.sqrt c * Real.sin (Real.sqrt c * a j)) =
          2 / c := by
        intro j
        let F : ℝ → ℝ := fun t => Real.sin (Real.sqrt c * t) / (c * Real.sin (Real.sqrt c * a j))
        have hF : ∀ t : ℝ, HasDerivAt F
            (Real.cos (Real.sqrt c * t) / (Real.sqrt c * Real.sin (Real.sqrt c * a j))) t := by
          intro t
          have hlin : HasDerivAt (fun s : ℝ => Real.sqrt c * s) (Real.sqrt c) t := by
            simpa using (hasDerivAt_id t).const_mul (Real.sqrt c)
          have hsin : HasDerivAt (fun s : ℝ => Real.sin (Real.sqrt c * s))
              (Real.cos (Real.sqrt c * t) * Real.sqrt c) t :=
            ((Real.hasDerivAt_sin (Real.sqrt c * t)).comp t hlin).congr_deriv (by ring)
          refine (hsin.div_const _).congr_deriv ?_
          have hsn : Real.sin (Real.sqrt c * a j) ≠ 0 := (hsin_pos j).ne'
          field_simp [hsc_pos.ne', hc0.ne', hsn]
          rw [Real.sq_sqrt hc0.le, mul_comm]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)]
        dsimp only [F]
        have hsn : Real.sin (Real.sqrt c * a j) ≠ 0 := (hsin_pos j).ne'
        rw [mul_neg, Real.sin_neg]
        field_simp [hc0.ne', hsn]; ring
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have hprod1 : ∏ j ∈ Finset.univ.erase i, (2 * a j) = 2 ^ (n - 1) * sigma a n / a i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          sigma_self]
        have hm := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
        have hne : a i ≠ 0 := (ha i).ne'
        field_simp [hne]; rw [← hm]
      have hprod2 : ∀ j ∈ Finset.univ.erase i,
          ∏ k ∈ (Finset.univ.erase i).erase j, (2 * a k) =
          2 ^ (n - 2) * sigma a n / (a i * a j) := by
        intro j hj
        have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, sigma_self]
        have h1 := Finset.prod_erase_mul (Finset.univ.erase i) a hj
        have h2 := Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)
        have hsub : n - 1 - 1 = n - 2 := by omega
        rw [hsub]
        field_simp [(ha i).ne', (ha j).ne']
        calc (∏ k ∈ (Finset.univ.erase i).erase j, a k) * a i * a j
            = ((∏ k ∈ (Finset.univ.erase i).erase j, a k) * a j) * a i := by ring
          _ = (∏ k ∈ Finset.univ.erase i, a k) * a i := by rw [h1]
          _ = ∏ k : Fin n, a k := h2
      have h2_1 : (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      have h2_2 : (2 : ℝ) * 2 ^ (n - 2) * 2 = 2 ^ n := by
        conv_rhs => rw [show n = (n - 2) + 2 by omega, pow_add]
        ring
      rw [hprod1]
      have hsum_j : ∑ j ∈ Finset.univ.erase i,
          (∏ k ∈ (Finset.univ.erase i).erase j, (2 * a k)) *
            ∫ t in (-a j)..(a j), Real.cos (Real.sqrt c * t) / (Real.sqrt c * Real.sin (Real.sqrt c * a j)) =
          ∑ j ∈ Finset.univ.erase i, (2 ^ (n - 2) * sigma a n / (a i * a j)) * (2 / c) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [hprod2 j hj, hint j]
      rw [hsum_j, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · calc 2 * (2 ^ (n - 1) * sigma a n / a i *
              (Real.cos (Real.sqrt c * a i) / (Real.sqrt c * Real.sin (Real.sqrt c * a i))))
            = (2 * 2 ^ (n - 1)) * sigma a n / a i * (1 / Real.sqrt c) *
                (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) := by ring
          _ = 1 / Real.sqrt c * (2 ^ n * sigma a n / a i) *
                (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) := by
                rw [h2_1]; ring
      · apply Finset.sum_congr rfl; intro j _
        calc 2 * (2 ^ (n - 2) * sigma a n / (a i * a j) * (2 / c))
            = (2 * 2 ^ (n - 2) * 2) * sigma a n / (a i * a j) / c := by ring
          _ = 1 / c * (2 ^ n * sigma a n / a i) * (1 / a j) := by
                rw [h2_2]; ring
  refine ⟨hmain_c, ?_⟩
  -- Limit as c → μ₂⁻
  let targetFn : ℝ → ℝ := fun c =>
    (∑ i : Fin n, Real.sqrt c * (2 ^ n * sigma a n / a i) *
      (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i))) +
    2 ^ (n + 1) * sigma a (n - 2)
  have hev : (fun c => c * boxBoundaryInt c a) =ᶠ[nhdsWithin μ₂ (Set.Iio μ₂)] targetFn := by
    have hmem : Set.Ioo 0 μ₂ ∈ nhdsWithin μ₂ (Set.Iio μ₂) := by
      exact Ioo_mem_nhdsLT hμ2_pos
    filter_upwards [hmem] with c hc
    rw [(hmain_c c hc).2.2.2]
    dsimp only [targetFn]
    rw [Finset.mul_sum]
    have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (2 ^ n * sigma a n / (a i * a j)) =
        2 ^ (n + 1) * sigma a (n - 2) := by
      have hfactor : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (2 ^ n * sigma a n / (a i * a j)) =
          2 ^ n * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (sigma a n / (a i * a j)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hfactor, ← sigma_n_sub_two_two_mul hn ha]; ring
    have hsq : c * (1 / Real.sqrt c) = Real.sqrt c := by
      have hc0 : 0 < c := hc.1
      have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc0).ne'
      calc c * (1 / Real.sqrt c)
          = (Real.sqrt c * Real.sqrt c) * (1 / Real.sqrt c) := by rw [Real.mul_self_sqrt hc0.le]
        _ = Real.sqrt c := by field_simp [hsc]
    have hsum_split : ∑ i : Fin n, c * (1 / Real.sqrt c * (2 ^ n * sigma a n / a i) *
          (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) +
        1 / c * (2 ^ n * sigma a n / a i) * ∑ j ∈ Finset.univ.erase i, 1 / a j) =
        (∑ i : Fin n, Real.sqrt c * (2 ^ n * sigma a n / a i) *
          (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i))) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (2 ^ n * sigma a n / (a i * a j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hc_ne : c ≠ 0 := hc.1.ne'
      rw [mul_add, ← mul_assoc, ← mul_assoc, hsq, ← mul_assoc, ← mul_assoc,
        show c * (1 / c) = 1 by field_simp [hc_ne], one_mul, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum_split, h2]
  have hlim_sin_ne : ∀ i : Fin n, Real.sin (Real.sqrt μ₂ * a i) ≠ 0 := by
    intro i
    apply (Real.sin_pos_of_pos_of_lt_pi (by rw [hsqrt_μ2]; have := ha i; positivity) ?_).ne'
    rw [hsqrt_μ2]
    have hle : a i ≤ a₀ := hanti (Nat.zero_le i.val)
    have : Real.pi / (2 * a₀) * a i ≤ Real.pi / 2 := by
      calc Real.pi / (2 * a₀) * a i ≤ Real.pi / (2 * a₀) * a₀ :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = Real.pi / 2 := by field_simp [ha0_pos.ne']
    linarith [Real.pi_pos]
  have hcont : ContinuousAt targetFn μ₂ := by
    dsimp only [targetFn]
    apply ContinuousAt.add _ continuousAt_const
    have hcs : ∀ s : Finset (Fin n), ContinuousAt (fun c => ∑ i ∈ s,
        Real.sqrt c * (2 ^ n * sigma a n / a i) *
          (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i))) μ₂ := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using continuousAt_const
      | insert i s hi ih =>
        have heq : (fun c => ∑ j ∈ insert i s, Real.sqrt c * (2 ^ n * sigma a n / a j) *
            (Real.cos (Real.sqrt c * a j) / Real.sin (Real.sqrt c * a j))) =
            fun c => Real.sqrt c * (2 ^ n * sigma a n / a i) *
              (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) +
              ∑ j ∈ s, Real.sqrt c * (2 ^ n * sigma a n / a j) *
                (Real.cos (Real.sqrt c * a j) / Real.sin (Real.sqrt c * a j)) := by
          ext c; exact Finset.sum_insert hi
        rw [heq]
        have hc_sc : ContinuousAt Real.sqrt μ₂ := Real.continuous_sqrt.continuousAt
        have hc_num : ContinuousAt (fun c => Real.cos (Real.sqrt c * a i)) μ₂ :=
          Real.continuous_cos.continuousAt.comp (hc_sc.mul continuousAt_const)
        have hc_den : ContinuousAt (fun c => Real.sin (Real.sqrt c * a i)) μ₂ :=
          Real.continuous_sin.continuousAt.comp (hc_sc.mul continuousAt_const)
        exact ((hc_sc.mul continuousAt_const).mul (hc_num.div hc_den (hlim_sin_ne i))).add ih
    exact hcs Finset.univ
  have hval : targetFn μ₂ = boxLHS hn a := by
    dsimp only [targetFn, boxLHS]
    congr 1
    let idx0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
    have h0 : Real.sqrt μ₂ * (2 ^ n * sigma a n / a idx0) *
        (Real.cos (Real.sqrt μ₂ * a idx0) / Real.sin (Real.sqrt μ₂ * a idx0)) = 0 := by
      rw [hsqrt_μ2]
      have : Real.pi / (2 * a₀) * a idx0 = Real.pi / 2 := by
        show Real.pi / (2 * a₀) * a₀ = Real.pi / 2
        field_simp [ha0_pos.ne']
      rw [this, Real.cos_pi_div_two]; simp
    rw [h0, zero_add]
    apply Finset.sum_congr
    · ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_filter, true_and, ne_eq, Fin.ext_iff, idx0]; omega
    · intro i _
      rw [hsqrt_μ2]
      have harg : Real.pi / (2 * a₀) * a i = Real.pi / 2 * (a i / a₀) := by ring
      rw [harg, Real.tan_eq_sin_div_cos, one_div_div]
      have h2 : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [h2]; ring
  have hlim : Filter.Tendsto targetFn (nhdsWithin μ₂ (Set.Iio μ₂)) (nhds (boxLHS hn a)) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' hev.symm

-- Helper for trig directional derivatives
private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) (t : ℝ) :
    iteratedDeriv 2 f t = deriv (deriv f) t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma sin_mul_cos_eq (a b : ℝ) :
    Real.sin a * Real.cos b = (Real.sin (a + b) + Real.sin (a - b)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma cos_mul_sin_eq (a b : ℝ) :
    Real.cos a * Real.sin b = (Real.sin (a + b) - Real.sin (a - b)) / 2 := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma hasDerivAt_cos_lin (a b t : ℝ) :
    HasDerivAt (fun s => Real.cos (a * s + b)) (-a * Real.sin (a * t + b)) t := by
  have hlin : HasDerivAt (fun s => a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  exact hlin.cos.congr_deriv (by ring)

private lemma hasDerivAt_sin_lin (a b t : ℝ) :
    HasDerivAt (fun s => Real.sin (a * s + b)) (a * Real.cos (a * t + b)) t := by
  have hlin : HasDerivAt (fun s => a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  exact hlin.sin.congr_deriv (by ring)

private lemma iteratedDeriv2_cos_lin (a b t : ℝ) :
    iteratedDeriv 2 (fun s => Real.cos (a * s + b)) t = -a ^ 2 * Real.cos (a * t + b) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun s => Real.cos (a * s + b)) = fun s => -a * Real.sin (a * s + b) := by
    ext s; exact (hasDerivAt_cos_lin a b s).deriv
  rw [hd, ((hasDerivAt_sin_lin a b t).const_mul (-a)).deriv]; ring

private lemma iteratedDeriv2_sin_lin (a b t : ℝ) :
    iteratedDeriv 2 (fun s => Real.sin (a * s + b)) t = -a ^ 2 * Real.sin (a * t + b) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (fun s => Real.sin (a * s + b)) = fun s => a * Real.cos (a * s + b) := by
    ext s; exact (hasDerivAt_sin_lin a b s).deriv
  rw [hd, ((hasDerivAt_cos_lin a b t).const_mul a).deriv]; ring

private lemma int_cos_lin (a b p q : ℝ) (ha : a ≠ 0) :
    ∫ s in p..q, Real.cos (a * s + b) = (Real.sin (a * q + b) - Real.sin (a * p + b)) / a := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u => Real.sin (a * u + b) / a) (Real.cos (a * s + b)) s := by
    intro s; exact ((hasDerivAt_sin_lin a b s).div_const a).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) p q)]
  ring

private lemma int_sin_lin (a b p q : ℝ) (ha : a ≠ 0) :
    ∫ s in p..q, Real.sin (a * s + b) = (-Real.cos (a * q + b) + Real.cos (a * p + b)) / a := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u => -Real.cos (a * u + b) / a) (Real.sin (a * s + b)) s := by
    intro s; exact (((hasDerivAt_cos_lin a b s).neg).div_const a).congr_deriv (by field_simp [ha])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) p q)]
  ring

private lemma tri_Ts_eq (x y : ℝ) :
    triTs01 x y = -2 * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * x) +
      Real.cos (2 * Real.pi / 3 * x) := by
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold triTs01
  have h1 : -(Real.pi / Real.sqrt 3) * (Real.sqrt 3 - y) =
      -(Real.pi - Real.pi / Real.sqrt 3 * y) := by field_simp [hsq3_ne]
  have h2 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 - y) =
      Real.pi - Real.pi / Real.sqrt 3 * y := by field_simp [hsq3_ne]
  rw [h1, h2, Real.cos_neg, Real.cos_pi_sub,
    show -(Real.pi / 3) * x = -(Real.pi / 3 * x) by ring, Real.cos_neg]
  ring

private lemma tri_Ta_eq (x y : ℝ) :
    triTa01 x y = 2 * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.sin (Real.pi / 3 * x) +
      Real.sin (2 * Real.pi / 3 * x) := by
  have hsq3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold triTa01
  have h1 : -(Real.pi / Real.sqrt 3) * (Real.sqrt 3 - y) =
      -(Real.pi - Real.pi / Real.sqrt 3 * y) := by field_simp [hsq3_ne]
  have h2 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 - y) =
      Real.pi - Real.pi / Real.sqrt 3 * y := by field_simp [hsq3_ne]
  rw [h1, h2, Real.cos_neg, Real.cos_pi_sub,
    show -(Real.pi / 3) * x = -(Real.pi / 3 * x) by ring, Real.sin_neg]
  ring

private lemma tri_Ts_ok :
    let μ₂ : ℝ := 4 * Real.pi ^ 2 / 9;
    (∀ x y : ℝ,
      iteratedDeriv 2 (fun s => triTs01 s y) x + iteratedDeriv 2 (fun s => triTs01 x s) y +
        μ₂ * triTs01 x y = 0) ∧
    (∀ x : ℝ, dirDeriv2 triTs01 x 0 0 (-1) = 0) ∧
    (∀ s : ℝ, dirDeriv2 triTs01 (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
    (∀ s : ℝ, dirDeriv2 triTs01 (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
    triBoundaryInt triTs01 = 0 := by
  intro μ₂
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hTs_eq := tri_Ts_eq
  -- Check triTs01
  have hTs_dx : ∀ x y : ℝ, deriv (fun s => triTs01 s y) x =
      (2 * Real.pi / 3) * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.sin (Real.pi / 3 * x) -
      (2 * Real.pi / 3) * Real.sin (2 * Real.pi / 3 * x) := by
    intro x y
    have hf : (fun s => triTs01 s y) = fun s =>
        -2 * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * s + 0) +
        Real.cos (2 * Real.pi / 3 * s + 0) := by
      ext s; rw [hTs_eq]; simp
    have hd : HasDerivAt (fun s => -2 * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * s + 0) +
        Real.cos (2 * Real.pi / 3 * s + 0))
        (-2 * Real.cos (Real.pi / Real.sqrt 3 * y) * (-(Real.pi / 3) * Real.sin (Real.pi / 3 * x + 0)) +
          -(2 * Real.pi / 3) * Real.sin (2 * Real.pi / 3 * x + 0)) x :=
      ((hasDerivAt_cos_lin (Real.pi / 3) 0 x).const_mul _).add
        (hasDerivAt_cos_lin (2 * Real.pi / 3) 0 x)
    rw [hf, hd.deriv]; simp only [add_zero]; ring
  have hTs_dy : ∀ x y : ℝ, deriv (fun s => triTs01 x s) y =
      (2 * Real.pi / Real.sqrt 3) * Real.sin (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * x) := by
    intro x y
    have hf : (fun s => triTs01 x s) = fun s =>
        (-2 * Real.cos (Real.pi / 3 * x)) * Real.cos (Real.pi / Real.sqrt 3 * s + 0) +
        Real.cos (2 * Real.pi / 3 * x) := by
      ext s; rw [hTs_eq]; simp; ring
    rw [hf]
    have hd := ((hasDerivAt_cos_lin (Real.pi / Real.sqrt 3) 0 y).const_mul
      (-2 * Real.cos (Real.pi / 3 * x))).add_const (Real.cos (2 * Real.pi / 3 * x))
    rw [hd.deriv]; simp only [add_zero]; ring
  have hTs_ok :
      (∀ x y : ℝ,
        iteratedDeriv 2 (fun s => triTs01 s y) x + iteratedDeriv 2 (fun s => triTs01 x s) y +
          μ₂ * triTs01 x y = 0) ∧
      (∀ x : ℝ, dirDeriv2 triTs01 x 0 0 (-1) = 0) ∧
      (∀ s : ℝ, dirDeriv2 triTs01 (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
      (∀ s : ℝ, dirDeriv2 triTs01 (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
      triBoundaryInt triTs01 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      have hdxx : iteratedDeriv 2 (fun s => triTs01 s y) x =
          (2 * Real.pi ^ 2 / 9) * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * x) -
          (4 * Real.pi ^ 2 / 9) * Real.cos (2 * Real.pi / 3 * x) := by
        have hf : (fun s => triTs01 s y) = fun s =>
            (-2 * Real.cos (Real.pi / Real.sqrt 3 * y)) * Real.cos (Real.pi / 3 * s + 0) +
            Real.cos (2 * Real.pi / 3 * s + 0) := by ext s; rw [hTs_eq]; simp
        have hd1 : deriv (fun s => triTs01 s y) =
            fun s => (2 * Real.pi / 3 * Real.cos (Real.pi / Real.sqrt 3 * y)) *
              Real.sin (Real.pi / 3 * s + 0) + (-2 * Real.pi / 3) * Real.sin (2 * Real.pi / 3 * s + 0) := by
          ext s; rw [hTs_dx]; simp only [add_zero]; ring
        rw [iteratedDeriv_two_eq, hd1]
        have hd2 : HasDerivAt (fun s => (2 * Real.pi / 3 * Real.cos (Real.pi / Real.sqrt 3 * y)) *
            Real.sin (Real.pi / 3 * s + 0) + (-2 * Real.pi / 3) * Real.sin (2 * Real.pi / 3 * s + 0))
            ((2 * Real.pi / 3 * Real.cos (Real.pi / Real.sqrt 3 * y)) * (Real.pi / 3 * Real.cos (Real.pi / 3 * x + 0)) +
              (-2 * Real.pi / 3) * (2 * Real.pi / 3 * Real.cos (2 * Real.pi / 3 * x + 0))) x :=
          ((hasDerivAt_sin_lin _ _ x).const_mul _).add ((hasDerivAt_sin_lin _ _ x).const_mul _)
        rw [hd2.deriv]; simp only [add_zero]; ring
      have hdyy : iteratedDeriv 2 (fun s => triTs01 x s) y =
          (2 * Real.pi ^ 2 / 3) * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * x) := by
        have hd1 : deriv (fun s => triTs01 x s) =
            fun s => (2 * Real.pi / Real.sqrt 3 * Real.cos (Real.pi / 3 * x)) *
              Real.sin (Real.pi / Real.sqrt 3 * s + 0) := by
          ext s; rw [hTs_dy]; simp only [add_zero]; ring
        rw [iteratedDeriv_two_eq, hd1,
          ((hasDerivAt_sin_lin _ _ y).const_mul _).deriv]
        simp only [add_zero]
        field_simp [hsq3_ne]; rw [hsq3_sq]
      rw [hdxx, hdyy, hTs_eq]; dsimp only [μ₂]; ring
    · intro x; unfold dirDeriv2; rw [hTs_dy]; simp
    · intro s; unfold dirDeriv2; rw [hTs_dx, hTs_dy]
      have ha1 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 * s) = Real.pi * s := by field_simp [hsq3_ne]
      have ha2 : Real.pi / 3 * (1 - s) = Real.pi / 3 - Real.pi / 3 * s := by ring
      have ha3 : 2 * Real.pi / 3 * (1 - s) = 2 * Real.pi / 3 - 2 * Real.pi / 3 * s := by ring
      rw [ha1]
      have hsc : Real.sqrt 3 / 2 * (2 * Real.pi / 3) = Real.pi / Real.sqrt 3 := by
        field_simp [hsq3_ne]; rw [hsq3_sq]
      have hlin : Real.sqrt 3 / 2 * (2 * Real.pi / 3 * Real.cos (Real.pi * s) * Real.sin (Real.pi / 3 * (1 - s)) -
          2 * Real.pi / 3 * Real.sin (2 * Real.pi / 3 * (1 - s))) +
          1 / 2 * (2 * Real.pi / Real.sqrt 3 * Real.sin (Real.pi * s) * Real.cos (Real.pi / 3 * (1 - s))) =
          (Real.pi / Real.sqrt 3) * (Real.sin (Real.pi * s + Real.pi / 3 * (1 - s)) -
            Real.sin (2 * Real.pi / 3 * (1 - s))) := by
        rw [Real.sin_add]; field_simp [hsq3_ne]; rw [hsq3_sq]; ring
      rw [hlin]
      have harg : Real.pi * s + Real.pi / 3 * (1 - s) = Real.pi - 2 * Real.pi / 3 * (1 - s) := by ring
      rw [harg, Real.sin_pi_sub, sub_self, mul_zero]
    · intro s; unfold dirDeriv2; rw [hTs_dx, hTs_dy]
      have ha1 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 * s) = Real.pi * s := by field_simp [hsq3_ne]
      rw [ha1]
      have hlin : -(Real.sqrt 3 / 2) * (2 * Real.pi / 3 * Real.cos (Real.pi * s) * Real.sin (Real.pi / 3 * (-1 + s)) -
          2 * Real.pi / 3 * Real.sin (2 * Real.pi / 3 * (-1 + s))) +
          1 / 2 * (2 * Real.pi / Real.sqrt 3 * Real.sin (Real.pi * s) * Real.cos (Real.pi / 3 * (-1 + s))) =
          (Real.pi / Real.sqrt 3) * (Real.sin (Real.pi * s - Real.pi / 3 * (-1 + s)) +
            Real.sin (2 * Real.pi / 3 * (-1 + s))) := by
        rw [Real.sin_sub]; field_simp [hsq3_ne]; rw [hsq3_sq]; ring
      rw [hlin]
      have harg : Real.pi * s - Real.pi / 3 * (-1 + s) = Real.pi + 2 * Real.pi / 3 * (-1 + s) := by ring
      rw [harg, Real.sin_add, Real.sin_pi, Real.cos_pi]; ring
    · unfold triBoundaryInt
      have hbot : ∫ x in (-1 : ℝ)..1, triTs01 x 0 = -9 * Real.sqrt 3 / (2 * Real.pi) := by
        have hf : (fun x => triTs01 x 0) = fun x =>
            -2 * Real.cos (Real.pi / 3 * x + 0) + Real.cos (2 * Real.pi / 3 * x + 0) := by
          ext x; rw [hTs_eq]; simp
        rw [hf, intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
          intervalIntegral.integral_const_mul,
          int_cos_lin (Real.pi / 3) 0 (-1) 1 (by positivity),
          int_cos_lin (2 * Real.pi / 3) 0 (-1) 1 (by positivity)]
        simp only [add_zero, mul_one, mul_neg, Real.sin_neg]
        have hs1 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
        have hs2 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
        rw [hs1, hs2]; field_simp [hpi_ne]; ring
      have hright_eq : ∀ s : ℝ, triTs01 (1 - s) (Real.sqrt 3 * s) =
          -Real.cos (4 * Real.pi / 3 * s + -(Real.pi / 3)) -
            Real.cos (2 * Real.pi / 3 * s + Real.pi / 3) +
            Real.cos (-2 * Real.pi / 3 * s + 2 * Real.pi / 3) := by
        intro s; rw [hTs_eq]
        have ha1 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 * s) = Real.pi * s := by field_simp [hsq3_ne]
        rw [ha1]
        have hp : 2 * Real.cos (Real.pi * s) * Real.cos (Real.pi / 3 * (1 - s)) =
            Real.cos (4 * Real.pi / 3 * s + -(Real.pi / 3)) +
              Real.cos (2 * Real.pi / 3 * s + Real.pi / 3) := by
          rw [show 4 * Real.pi / 3 * s + -(Real.pi / 3) = Real.pi * s - Real.pi / 3 * (1 - s) by ring,
            show 2 * Real.pi / 3 * s + Real.pi / 3 = Real.pi * s + Real.pi / 3 * (1 - s) by ring,
            Real.cos_sub, Real.cos_add]
          ring
        rw [show 2 * Real.pi / 3 * (1 - s) = -2 * Real.pi / 3 * s + 2 * Real.pi / 3 by ring]
        linarith
      have hleft_eq : ∀ s : ℝ, triTs01 (-1 + s) (Real.sqrt 3 * s) =
          triTs01 (1 - s) (Real.sqrt 3 * s) := by
        intro s; rw [hTs_eq, hTs_eq,
          show Real.pi / 3 * (-1 + s) = -(Real.pi / 3 * (1 - s)) by ring, Real.cos_neg,
          show 2 * Real.pi / 3 * (-1 + s) = -(2 * Real.pi / 3 * (1 - s)) by ring, Real.cos_neg]
      have hright : ∫ s in (0 : ℝ)..1, triTs01 (1 - s) (Real.sqrt 3 * s) =
          9 * Real.sqrt 3 / (8 * Real.pi) := by
        simp_rw [hright_eq]
        rw [intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
          intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
          intervalIntegral.integral_neg,
          int_cos_lin (4 * Real.pi / 3) (-(Real.pi / 3)) 0 1 (by positivity),
          int_cos_lin (2 * Real.pi / 3) (Real.pi / 3) 0 1 (by positivity),
          int_cos_lin (-2 * Real.pi / 3) (2 * Real.pi / 3) 0 1 (by intro h0; linarith [hpi_pos])]
        have h1 : Real.sin (2 * Real.pi / 3 * 1 + Real.pi / 3) = 0 := by
          rw [show 2 * Real.pi / 3 * 1 + Real.pi / 3 = Real.pi by ring, Real.sin_pi]
        have h2 : Real.sin (2 * Real.pi / 3 * 0 + Real.pi / 3) = Real.sqrt 3 / 2 := by
          simp [Real.sin_pi_div_three]
        have h3' : Real.sin (4 * Real.pi / 3 * 1 + -(Real.pi / 3)) = 0 := by
          rw [show 4 * Real.pi / 3 * 1 + -(Real.pi / 3) = Real.pi by ring, Real.sin_pi]
        have h4' : Real.sin (4 * Real.pi / 3 * 0 + -(Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
          simp [Real.sin_neg, Real.sin_pi_div_three]
        have h5 : Real.sin (-2 * Real.pi / 3 * 1 + 2 * Real.pi / 3) = 0 := by
          have : -2 * Real.pi / 3 * 1 + 2 * Real.pi / 3 = 0 := by ring
          rw [this, Real.sin_zero]
        have h6 : Real.sin (-2 * Real.pi / 3 * 0 + 2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
          simp [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
            Real.sin_pi_div_three]
        rw [h1, h2, h3', h4', h5, h6]; field_simp [hpi_ne]; ring
      have hleft : ∫ s in (0 : ℝ)..1, triTs01 (-1 + s) (Real.sqrt 3 * s) =
          9 * Real.sqrt 3 / (8 * Real.pi) := by
        simp_rw [hleft_eq]; exact hright
      rw [hbot, hright, hleft]; field_simp [hpi_ne]; ring
  exact hTs_ok

private lemma tri_Ta_ok :
    let μ₂ : ℝ := 4 * Real.pi ^ 2 / 9;
    (∀ x y : ℝ,
      iteratedDeriv 2 (fun s => triTa01 s y) x + iteratedDeriv 2 (fun s => triTa01 x s) y +
        μ₂ * triTa01 x y = 0) ∧
    (∀ x : ℝ, dirDeriv2 triTa01 x 0 0 (-1) = 0) ∧
    (∀ s : ℝ, dirDeriv2 triTa01 (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
    (∀ s : ℝ, dirDeriv2 triTa01 (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
    triBoundaryInt triTa01 = 0 := by
  intro μ₂
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hTa_eq := tri_Ta_eq
  have hTa_dx : ∀ x y : ℝ, deriv (fun s => triTa01 s y) x =
      (2 * Real.pi / 3) * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.cos (Real.pi / 3 * x) +
      (2 * Real.pi / 3) * Real.cos (2 * Real.pi / 3 * x) := by
    intro x y
    have hf : (fun s => triTa01 s y) = fun s =>
        (2 * Real.cos (Real.pi / Real.sqrt 3 * y)) * Real.sin (Real.pi / 3 * s + 0) +
        Real.sin (2 * Real.pi / 3 * s + 0) := by
      ext s; rw [hTa_eq]; simp
    have hd : HasDerivAt (fun s => (2 * Real.cos (Real.pi / Real.sqrt 3 * y)) * Real.sin (Real.pi / 3 * s + 0) +
        Real.sin (2 * Real.pi / 3 * s + 0))
        ((2 * Real.cos (Real.pi / Real.sqrt 3 * y)) * (Real.pi / 3 * Real.cos (Real.pi / 3 * x + 0)) +
          2 * Real.pi / 3 * Real.cos (2 * Real.pi / 3 * x + 0)) x :=
      ((hasDerivAt_sin_lin _ _ x).const_mul _).add (hasDerivAt_sin_lin _ _ x)
    rw [hf, hd.deriv]; simp only [add_zero]; ring
  have hTa_dy : ∀ x y : ℝ, deriv (fun s => triTa01 x s) y =
      -(2 * Real.pi / Real.sqrt 3) * Real.sin (Real.pi / Real.sqrt 3 * y) * Real.sin (Real.pi / 3 * x) := by
    intro x y
    have hf : (fun s => triTa01 x s) = fun s =>
        (2 * Real.sin (Real.pi / 3 * x)) * Real.cos (Real.pi / Real.sqrt 3 * s + 0) +
        Real.sin (2 * Real.pi / 3 * x) := by
      ext s; rw [hTa_eq]; simp; ring
    rw [hf, (((hasDerivAt_cos_lin _ _ y).const_mul _).add_const _).deriv]
    simp only [add_zero]; ring
  have hTa_ok :
      (∀ x y : ℝ,
        iteratedDeriv 2 (fun s => triTa01 s y) x + iteratedDeriv 2 (fun s => triTa01 x s) y +
          μ₂ * triTa01 x y = 0) ∧
      (∀ x : ℝ, dirDeriv2 triTa01 x 0 0 (-1) = 0) ∧
      (∀ s : ℝ, dirDeriv2 triTa01 (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
      (∀ s : ℝ, dirDeriv2 triTa01 (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
      triBoundaryInt triTa01 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      have hdxx : iteratedDeriv 2 (fun s => triTa01 s y) x =
          -(2 * Real.pi ^ 2 / 9) * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.sin (Real.pi / 3 * x) -
          (4 * Real.pi ^ 2 / 9) * Real.sin (2 * Real.pi / 3 * x) := by
        have hd1 : deriv (fun s => triTa01 s y) =
            fun s => (2 * Real.pi / 3 * Real.cos (Real.pi / Real.sqrt 3 * y)) *
              Real.cos (Real.pi / 3 * s + 0) + (2 * Real.pi / 3) * Real.cos (2 * Real.pi / 3 * s + 0) := by
          ext s; rw [hTa_dx]; simp only [add_zero]
        rw [iteratedDeriv_two_eq, hd1]
        have hd2 : HasDerivAt (fun s => (2 * Real.pi / 3 * Real.cos (Real.pi / Real.sqrt 3 * y)) *
            Real.cos (Real.pi / 3 * s + 0) + (2 * Real.pi / 3) * Real.cos (2 * Real.pi / 3 * s + 0))
            ((2 * Real.pi / 3 * Real.cos (Real.pi / Real.sqrt 3 * y)) * (-(Real.pi / 3) * Real.sin (Real.pi / 3 * x + 0)) +
              (2 * Real.pi / 3) * (-(2 * Real.pi / 3) * Real.sin (2 * Real.pi / 3 * x + 0))) x :=
          ((hasDerivAt_cos_lin _ _ x).const_mul _).add ((hasDerivAt_cos_lin _ _ x).const_mul _)
        rw [hd2.deriv]; simp only [add_zero]; ring
      have hdyy : iteratedDeriv 2 (fun s => triTa01 x s) y =
          -(2 * Real.pi ^ 2 / 3) * Real.cos (Real.pi / Real.sqrt 3 * y) * Real.sin (Real.pi / 3 * x) := by
        have hd1 : deriv (fun s => triTa01 x s) =
            fun s => -(2 * Real.pi / Real.sqrt 3 * Real.sin (Real.pi / 3 * x)) *
              Real.sin (Real.pi / Real.sqrt 3 * s + 0) := by
          ext s; rw [hTa_dy]; simp only [add_zero]; ring
        rw [iteratedDeriv_two_eq, hd1,
          ((hasDerivAt_sin_lin _ _ y).const_mul _).deriv]
        simp only [add_zero]
        field_simp [hsq3_ne]; rw [hsq3_sq]
      rw [hdxx, hdyy, hTa_eq]; dsimp only [μ₂]; ring
    · intro x; unfold dirDeriv2; rw [hTa_dy]; simp
    · intro s; unfold dirDeriv2; rw [hTa_dx, hTa_dy]
      have ha1 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 * s) = Real.pi * s := by field_simp [hsq3_ne]
      rw [ha1]
      have hlin : Real.sqrt 3 / 2 * (2 * Real.pi / 3 * Real.cos (Real.pi * s) * Real.cos (Real.pi / 3 * (1 - s)) +
          2 * Real.pi / 3 * Real.cos (2 * Real.pi / 3 * (1 - s))) +
          1 / 2 * (-(2 * Real.pi / Real.sqrt 3) * Real.sin (Real.pi * s) * Real.sin (Real.pi / 3 * (1 - s))) =
          (Real.pi / Real.sqrt 3) * (Real.cos (Real.pi * s + Real.pi / 3 * (1 - s)) +
            Real.cos (2 * Real.pi / 3 * (1 - s))) := by
        rw [Real.cos_add]; field_simp [hsq3_ne]; rw [hsq3_sq]; ring
      rw [hlin]
      have harg : Real.pi * s + Real.pi / 3 * (1 - s) = Real.pi - 2 * Real.pi / 3 * (1 - s) := by ring
      rw [harg, Real.cos_pi_sub, neg_add_cancel, mul_zero]
    · intro s; unfold dirDeriv2; rw [hTa_dx, hTa_dy]
      have ha1 : Real.pi / Real.sqrt 3 * (Real.sqrt 3 * s) = Real.pi * s := by field_simp [hsq3_ne]
      rw [ha1]
      have hlin : -(Real.sqrt 3 / 2) * (2 * Real.pi / 3 * Real.cos (Real.pi * s) * Real.cos (Real.pi / 3 * (-1 + s)) +
          2 * Real.pi / 3 * Real.cos (2 * Real.pi / 3 * (-1 + s))) +
          1 / 2 * (-(2 * Real.pi / Real.sqrt 3) * Real.sin (Real.pi * s) * Real.sin (Real.pi / 3 * (-1 + s))) =
          -(Real.pi / Real.sqrt 3) * (Real.cos (Real.pi * s - Real.pi / 3 * (-1 + s)) +
            Real.cos (2 * Real.pi / 3 * (-1 + s))) := by
        rw [Real.cos_sub]; field_simp [hsq3_ne]; rw [hsq3_sq]; ring
      rw [hlin]
      have harg : Real.pi * s - Real.pi / 3 * (-1 + s) = Real.pi + 2 * Real.pi / 3 * (-1 + s) := by ring
      rw [harg, Real.cos_add, Real.sin_pi, Real.cos_pi]; ring
    · unfold triBoundaryInt
      have hbot : ∫ x in (-1 : ℝ)..1, triTa01 x 0 = 0 := by
        have hf : (fun x => triTa01 x 0) = fun x =>
            2 * Real.sin (Real.pi / 3 * x + 0) + Real.sin (2 * Real.pi / 3 * x + 0) := by
          ext x; rw [hTa_eq]; simp
        rw [hf, intervalIntegral.integral_add
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _),
          intervalIntegral.integral_const_mul,
          int_sin_lin (Real.pi / 3) 0 (-1) 1 (by positivity),
          int_sin_lin (2 * Real.pi / 3) 0 (-1) 1 (by positivity)]
        simp [Real.cos_neg]
      have hodd : ∀ s : ℝ, triTa01 (-1 + s) (Real.sqrt 3 * s) =
          -triTa01 (1 - s) (Real.sqrt 3 * s) := by
        intro s; rw [hTa_eq, hTa_eq,
          show Real.pi / 3 * (-1 + s) = -(Real.pi / 3 * (1 - s)) by ring, Real.sin_neg,
          show 2 * Real.pi / 3 * (-1 + s) = -(2 * Real.pi / 3 * (1 - s)) by ring, Real.sin_neg]
        ring
      simp_rw [hodd, intervalIntegral.integral_neg]
      rw [hbot]; ring
  exact hTa_ok

private lemma tri_U_ok :
    let μ₂ : ℝ := 4 * Real.pi ^ 2 / 9;
    (∀ x y : ℝ,
      iteratedDeriv 2 (fun s => triU s y) x +
        iteratedDeriv 2 (fun s => triU x s) y + μ₂ * triU x y = 0) ∧
    (∀ x : ℝ, dirDeriv2 triU x 0 0 (-1) = -1) ∧
    (∀ s : ℝ, dirDeriv2 triU (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = -1) ∧
    (∀ s : ℝ, dirDeriv2 triU (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = -1) ∧
    μ₂ * triBoundaryInt triU =
      8 * Real.sqrt 3 + 4 * Real.pi * (Real.cos (Real.pi / Real.sqrt 3) / Real.sin (Real.pi / Real.sqrt 3)) ∧
    μ₂ * triBoundaryInt triU > (1 / 2) * (6 ^ 2 / Real.sqrt 3) := by
  intro μ₂
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := hsq3_pos.ne'
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  let Ctri : ℝ := 2 * Real.pi / 3 * Real.sin (Real.pi / Real.sqrt 3)
  have harg_lo : Real.pi / 2 < Real.pi / Real.sqrt 3 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_lt_div_of_pos_left hpi_pos hsq3_pos this
  have harg_hi : Real.pi / Real.sqrt 3 < Real.pi := by
    have : 1 < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_self hpi_pos this)
  have hsin_tri_pos : 0 < Real.sin (Real.pi / Real.sqrt 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hpi_pos, harg_lo]) harg_hi
  have hCtri_ne : Ctri ≠ 0 := by positivity
  have hU_dx : ∀ x y : ℝ, deriv (fun s => triU s y) x =
      (-2 * Real.pi / Real.sqrt 3) * Real.sin (Real.pi * x / Real.sqrt 3) *
        Real.cos (Real.pi * y / 3) / Ctri := by
    intro x y
    have hf : (fun s => triU s y) = fun s =>
        (2 * Real.cos (Real.pi * y / 3) / Ctri) * Real.cos (Real.pi / Real.sqrt 3 * s + 0) +
        Real.cos (Real.pi / Real.sqrt 3 - 2 * Real.pi * y / 3) / Ctri := by
      ext s; dsimp only [triU, Ctri]; ring_nf
    rw [hf, (((hasDerivAt_cos_lin _ _ x).const_mul _).add_const _).deriv]
    simp only [add_zero, show Real.pi / Real.sqrt 3 * x = Real.pi * x / Real.sqrt 3 by ring]
    ring
  have hU_dy : ∀ x y : ℝ, deriv (fun s => triU x s) y =
      ((-2 * Real.pi / 3) * Real.cos (Real.pi * x / Real.sqrt 3) * Real.sin (Real.pi * y / 3) +
        (2 * Real.pi / 3) * Real.sin (Real.pi / Real.sqrt 3 - 2 * Real.pi * y / 3)) / Ctri := by
    intro x y
    have hf : (fun s => triU x s) = fun s =>
        (2 * Real.cos (Real.pi * x / Real.sqrt 3) / Ctri) * Real.cos (Real.pi / 3 * s + 0) +
        (1 / Ctri) * Real.cos ((-2 * Real.pi / 3) * s + Real.pi / Real.sqrt 3) := by
      ext s; dsimp only [triU, Ctri]; ring_nf
    have hd : HasDerivAt (fun s => (2 * Real.cos (Real.pi * x / Real.sqrt 3) / Ctri) * Real.cos (Real.pi / 3 * s + 0) +
        (1 / Ctri) * Real.cos ((-2 * Real.pi / 3) * s + Real.pi / Real.sqrt 3))
        ((2 * Real.cos (Real.pi * x / Real.sqrt 3) / Ctri) * (-(Real.pi / 3) * Real.sin (Real.pi / 3 * y + 0)) +
          (1 / Ctri) * (-(-2 * Real.pi / 3) * Real.sin ((-2 * Real.pi / 3) * y + Real.pi / Real.sqrt 3))) y :=
      ((hasDerivAt_cos_lin _ _ y).const_mul _).add ((hasDerivAt_cos_lin _ _ y).const_mul _)
    rw [hf, hd.deriv]
    simp only [add_zero, show Real.pi / 3 * y = Real.pi * y / 3 by ring]
    rw [show (-2 * Real.pi / 3) * y + Real.pi / Real.sqrt 3 =
      Real.pi / Real.sqrt 3 - 2 * Real.pi * y / 3 by ring]
    ring
  have hU_right_eq : ∀ s : ℝ, triU (1 - s) (Real.sqrt 3 * s) = triU (-1 + 2 * s) 0 := by
    intro s; dsimp only [triU]; congr 1
    have h1 : 2 * Real.cos (Real.pi * (1 - s) / Real.sqrt 3) * Real.cos (Real.pi * (Real.sqrt 3 * s) / 3) =
        Real.cos (Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3) +
        Real.cos (Real.pi / Real.sqrt 3) := by
      have hm1 : Real.pi * (1 - s) / Real.sqrt 3 - Real.pi * (Real.sqrt 3 * s) / 3 =
          Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3 := by
        field_simp [hsq3_ne]; rw [hsq3_sq]; ring
      have hm2 : Real.pi * (1 - s) / Real.sqrt 3 + Real.pi * (Real.sqrt 3 * s) / 3 =
          Real.pi / Real.sqrt 3 := by
        field_simp [hsq3_ne]; rw [hsq3_sq]; ring
      rw [← hm1, ← hm2, Real.cos_sub, Real.cos_add]; ring
    have h2 : 2 * Real.cos (Real.pi * (-1 + 2 * s) / Real.sqrt 3) * Real.cos (Real.pi * 0 / 3) =
        2 * Real.cos (Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3) := by
      simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
      rw [show Real.pi * (-1 + 2 * s) / Real.sqrt 3 =
        -(Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3) by ring, Real.cos_neg]
    have h3 : Real.pi / Real.sqrt 3 - 2 * Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    rw [h1, h2, h3]; ring
  have hU_left_eq : ∀ s : ℝ, triU (-1 + s) (Real.sqrt 3 * s) = triU (1 - s) (Real.sqrt 3 * s) := by
    intro s; dsimp only [triU]
    rw [show Real.pi * (-1 + s) / Real.sqrt 3 = -(Real.pi * (1 - s) / Real.sqrt 3) by ring,
      Real.cos_neg]
  have hU_bot_int : ∫ x in (-1 : ℝ)..1, triU x 0 =
      (6 * Real.sqrt 3 / Real.pi ^ 2) +
        3 / Real.pi * (Real.cos (Real.pi / Real.sqrt 3) / Real.sin (Real.pi / Real.sqrt 3)) := by
    have hf : (fun x => triU x 0) = fun x =>
        (2 / Ctri) * Real.cos (Real.pi / Real.sqrt 3 * x + 0) +
          Real.cos (Real.pi / Real.sqrt 3) / Ctri := by
      ext x; dsimp only [triU, Ctri]; simp; ring
    rw [hf, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)
      (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul,
      int_cos_lin (Real.pi / Real.sqrt 3) 0 (-1) 1 (by positivity),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [add_zero, mul_one, mul_neg, Real.sin_neg]
    dsimp only [Ctri]
    field_simp [hpi_ne, hsq3_ne, hsin_tri_pos.ne']
    ring
  have hU_right_int : 2 * ∫ s in (0 : ℝ)..1, triU (1 - s) (Real.sqrt 3 * s) =
      ∫ x in (-1 : ℝ)..1, triU x 0 := by
    simp_rw [hU_right_eq]
    have hsub := intervalIntegral.integral_comp_mul_add (f := fun x => triU x 0) (a := 0) (b := 1)
      (c := (2 : ℝ)) (d := (-1 : ℝ)) (by norm_num)
    simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hsub
    have hsub' : ∫ s in (0 : ℝ)..1, triU (2 * s + -1) 0 = (2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, triU x 0 := by
      simpa [show (2 : ℝ) + -1 = 1 by norm_num] using hsub
    have hrew : (fun s => triU (-1 + 2 * s) 0) = fun s => triU (2 * s + -1) 0 := by
      ext s; congr 1; ring
    rw [hrew, hsub']; ring
  have hU_bint : μ₂ * triBoundaryInt triU =
      8 * Real.sqrt 3 + 4 * Real.pi * (Real.cos (Real.pi / Real.sqrt 3) / Real.sin (Real.pi / Real.sqrt 3)) := by
    unfold triBoundaryInt
    have hL : 2 * ∫ s in (0 : ℝ)..1, triU (-1 + s) (Real.sqrt 3 * s) =
        ∫ x in (-1 : ℝ)..1, triU x 0 := by
      simp_rw [hU_left_eq]; exact hU_right_int
    rw [add_assoc, hU_right_int, hL, hU_bot_int]
    dsimp only [μ₂]
    field_simp [hpi_ne, hsin_tri_pos.ne']; ring
  have hU_strict : μ₂ * triBoundaryInt triU > (1 / 2) * (6 ^ 2 / Real.sqrt 3) := by
    rw [hU_bint]
    have hrhs : (1 / 2 : ℝ) * (6 ^ 2 / Real.sqrt 3) = 6 * Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    rw [hrhs]
    -- Show -cot(π/√3) = tan(t) < √3/(2π), where t = π/√3 - π/2 ∈ (0, 0.252)
    set t : ℝ := Real.pi / Real.sqrt 3 - Real.pi / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith [harg_lo]
    have hsq3_lo : (1.73 : ℝ) < Real.sqrt 3 := by
      have : (1.73 : ℝ) ^ 2 < 3 := by norm_num
      nlinarith [hsq3_sq, hsq3_pos]
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have ht_hi : t < 0.252 := by
      dsimp only [t]
      have h1 : 1 / Real.sqrt 3 < 0.58 := by
        rw [div_lt_iff₀ hsq3_pos]; linarith
      have h2 : Real.pi / Real.sqrt 3 = Real.pi * (1 / Real.sqrt 3) := by ring
      rw [h2]; nlinarith [hpi_pos, hpi_hi]
    have hcos_t_lo : 1 - t ^ 2 / 2 ≤ Real.cos t := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
      exact h1
    have hcos_t_pos : 0 < Real.cos t := by
      have : 0 < 1 - t ^ 2 / 2 := by nlinarith [ht_pos, ht_hi]
      linarith
    have hsin_t_hi : Real.sin t < t := Real.sin_lt ht_pos
    have hcot : Real.cos (Real.pi / Real.sqrt 3) = -Real.sin t := by
      rw [show Real.pi / Real.sqrt 3 = t + Real.pi / 2 by dsimp only [t]; ring,
        Real.cos_add_pi_div_two]
    have hsin_eq : Real.sin (Real.pi / Real.sqrt 3) = Real.cos t := by
      rw [show Real.pi / Real.sqrt 3 = t + Real.pi / 2 by dsimp only [t]; ring,
        Real.sin_add_pi_div_two]
    rw [hcot, hsin_eq]
    have htan_bd : Real.sin t / Real.cos t < Real.sqrt 3 / (2 * Real.pi) := by
      calc Real.sin t / Real.cos t
          < t / Real.cos t := div_lt_div_of_pos_right hsin_t_hi hcos_t_pos
        _ ≤ t / (1 - t ^ 2 / 2) :=
            div_le_div_of_nonneg_left ht_pos.le (by nlinarith [ht_pos, ht_hi]) hcos_t_lo
        _ < 0.252 / (1 - 0.252 ^ 2 / 2) := by
            have hd1 : 0 < 1 - t ^ 2 / 2 := by nlinarith [ht_pos, ht_hi]
            have hd2 : 0 < 1 - (0.252 : ℝ) ^ 2 / 2 := by norm_num
            rw [div_lt_div_iff₀ hd1 hd2]
            have hfac : (0.252 : ℝ) * (1 - t ^ 2 / 2) - t * (1 - (0.252 : ℝ) ^ 2 / 2) =
                (0.252 - t) * (1 + 0.252 * t / 2) := by ring
            have hpos : 0 < (0.252 - t) * (1 + 0.252 * t / 2) :=
              mul_pos (by linarith) (by positivity)
            linarith
        _ < 1.73 / (2 * 3.15) := by norm_num
        _ < Real.sqrt 3 / (2 * Real.pi) := by
            rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [hsq3_lo, hpi_hi, hpi_pos]
    have hmul := mul_lt_mul_of_pos_left htan_bd (show 0 < 4 * Real.pi by positivity)
    have hsimp : 4 * Real.pi * (Real.sqrt 3 / (2 * Real.pi)) = 2 * Real.sqrt 3 := by
      field_simp [hpi_ne]; ring
    rw [hsimp] at hmul
    have hneg : 4 * Real.pi * (-Real.sin t / Real.cos t) =
        -(4 * Real.pi * (Real.sin t / Real.cos t)) := by ring
    linarith
  refine ⟨?_, ?_, ?_, ?_, hU_bint, hU_strict⟩
  · intro x y
    have hdxx : iteratedDeriv 2 (fun s => triU s y) x =
        -(2 * Real.pi ^ 2 / 3) * Real.cos (Real.pi * x / Real.sqrt 3) *
          Real.cos (Real.pi * y / 3) / Ctri := by
      have hd1 : deriv (fun s => triU s y) =
          fun s => (-(2 * Real.cos (Real.pi * y / 3) / Ctri) * (Real.pi / Real.sqrt 3)) *
            Real.sin (Real.pi / Real.sqrt 3 * s + 0) := by
        ext s; rw [hU_dx]; simp only [add_zero, show Real.pi / Real.sqrt 3 * s = Real.pi * s / Real.sqrt 3 by ring]; ring
      rw [iteratedDeriv_two_eq, hd1,
        ((hasDerivAt_sin_lin _ _ x).const_mul _).deriv]
      simp only [add_zero, show Real.pi / Real.sqrt 3 * x = Real.pi * x / Real.sqrt 3 by ring]
      field_simp [hsq3_ne, hCtri_ne]; rw [hsq3_sq]; ring
    have hdyy : iteratedDeriv 2 (fun s => triU x s) y =
        (-(2 * Real.pi ^ 2 / 9) * Real.cos (Real.pi * x / Real.sqrt 3) * Real.cos (Real.pi * y / 3) -
          (4 * Real.pi ^ 2 / 9) * Real.cos (Real.pi / Real.sqrt 3 - 2 * Real.pi * y / 3)) / Ctri := by
      have hd1 : deriv (fun s => triU x s) =
          fun s => (-(2 * Real.cos (Real.pi * x / Real.sqrt 3) / Ctri) * (Real.pi / 3)) *
              Real.sin (Real.pi / 3 * s + 0) +
            ((1 / Ctri) * (2 * Real.pi / 3)) *
              Real.sin ((-2 * Real.pi / 3) * s + Real.pi / Real.sqrt 3) := by
        ext s; rw [hU_dy]
        simp only [add_zero, show Real.pi / 3 * s = Real.pi * s / 3 by ring]
        rw [show (-2 * Real.pi / 3) * s + Real.pi / Real.sqrt 3 =
          Real.pi / Real.sqrt 3 - 2 * Real.pi * s / 3 by ring]
        ring
      rw [iteratedDeriv_two_eq, hd1]
      have hd2 : HasDerivAt (fun s => (-(2 * Real.cos (Real.pi * x / Real.sqrt 3) / Ctri) * (Real.pi / 3)) *
              Real.sin (Real.pi / 3 * s + 0) +
            ((1 / Ctri) * (2 * Real.pi / 3)) *
              Real.sin ((-2 * Real.pi / 3) * s + Real.pi / Real.sqrt 3))
          ((-(2 * Real.cos (Real.pi * x / Real.sqrt 3) / Ctri) * (Real.pi / 3)) *
              (Real.pi / 3 * Real.cos (Real.pi / 3 * y + 0)) +
            ((1 / Ctri) * (2 * Real.pi / 3)) *
              ((-2 * Real.pi / 3) * Real.cos ((-2 * Real.pi / 3) * y + Real.pi / Real.sqrt 3))) y :=
        ((hasDerivAt_sin_lin _ _ y).const_mul _).add ((hasDerivAt_sin_lin _ _ y).const_mul _)
      rw [hd2.deriv]
      simp only [add_zero, show Real.pi / 3 * y = Real.pi * y / 3 by ring]
      rw [show (-2 * Real.pi / 3) * y + Real.pi / Real.sqrt 3 =
        Real.pi / Real.sqrt 3 - 2 * Real.pi * y / 3 by ring]
      field_simp [hCtri_ne]; ring
    rw [hdxx, hdyy]; dsimp only [triU, Ctri, μ₂]; field_simp [hCtri_ne]; ring
  · intro x; unfold dirDeriv2; rw [hU_dy]
    simp only [mul_zero, zero_div, Real.sin_zero, sub_zero, zero_mul]
    dsimp only [Ctri]; field_simp [hpi_ne, hsin_tri_pos.ne']; ring
  · intro s; unfold dirDeriv2; rw [hU_dx, hU_dy]
    have ha1 : Real.pi * (1 - s) / Real.sqrt 3 + Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    have ha2 : Real.pi / Real.sqrt 3 - 2 * Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    have hd : Real.pi * (1 - s) / Real.sqrt 3 - Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    have hsin_cancel :
        Real.sin (Real.pi * (1 - s) / Real.sqrt 3) * Real.cos (Real.pi * (Real.sqrt 3 * s) / 3) =
        (Real.sin (Real.pi / Real.sqrt 3) + Real.sin (Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3)) / 2 := by
      rw [sin_mul_cos_eq, ha1, hd]
    have hcos_cancel :
        Real.cos (Real.pi * (1 - s) / Real.sqrt 3) * Real.sin (Real.pi * (Real.sqrt 3 * s) / 3) =
        (Real.sin (Real.pi / Real.sqrt 3) - Real.sin (Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3)) / 2 := by
      rw [cos_mul_sin_eq, ha1, hd]
    rw [ha2,
      mul_assoc (-2 * Real.pi / Real.sqrt 3), hsin_cancel,
      mul_assoc (-2 * Real.pi / 3), hcos_cancel]
    dsimp only [Ctri]; field_simp [hsq3_ne, hpi_ne, hsin_tri_pos.ne']; ring
  · intro s; unfold dirDeriv2; rw [hU_dx, hU_dy]
    rw [show Real.pi * (-1 + s) / Real.sqrt 3 = -(Real.pi * (1 - s) / Real.sqrt 3) by ring,
      Real.sin_neg, Real.cos_neg]
    have ha1 : Real.pi * (1 - s) / Real.sqrt 3 + Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    have ha2 : Real.pi / Real.sqrt 3 - 2 * Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    have hd : Real.pi * (1 - s) / Real.sqrt 3 - Real.pi * (Real.sqrt 3 * s) / 3 =
        Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3 := by
      field_simp [hsq3_ne]; rw [hsq3_sq]; ring
    have hsin_cancel :
        Real.sin (Real.pi * (1 - s) / Real.sqrt 3) * Real.cos (Real.pi * (Real.sqrt 3 * s) / 3) =
        (Real.sin (Real.pi / Real.sqrt 3) + Real.sin (Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3)) / 2 := by
      rw [sin_mul_cos_eq, ha1, hd]
    have hcos_cancel :
        Real.cos (Real.pi * (1 - s) / Real.sqrt 3) * Real.sin (Real.pi * (Real.sqrt 3 * s) / 3) =
        (Real.sin (Real.pi / Real.sqrt 3) - Real.sin (Real.pi / Real.sqrt 3 - 2 * Real.pi * s / Real.sqrt 3)) / 2 := by
      rw [cos_mul_sin_eq, ha1, hd]
    have hneg : (-2 * Real.pi / Real.sqrt 3 * -Real.sin (Real.pi * (1 - s) / Real.sqrt 3)) *
        Real.cos (Real.pi * (Real.sqrt 3 * s) / 3) =
        (2 * Real.pi / Real.sqrt 3) * (Real.sin (Real.pi * (1 - s) / Real.sqrt 3) *
          Real.cos (Real.pi * (Real.sqrt 3 * s) / 3)) := by ring
    rw [ha2, hneg, hsin_cancel,
      mul_assoc (-2 * Real.pi / 3), hcos_cancel]
    dsimp only [Ctri]; field_simp [hsq3_ne, hpi_ne, hsin_tri_pos.ne']; ring

private lemma equilateral_triangle_results :
    let μ₂ : ℝ := 4 * Real.pi ^ 2 / 9;
    (∀ u ∈ ({triTs01, triTa01} : Set (ℝ → ℝ → ℝ)),
      (∀ x y : ℝ,
        iteratedDeriv 2 (fun s => u s y) x + iteratedDeriv 2 (fun s => u x s) y + μ₂ * u x y = 0) ∧
      (∀ x : ℝ, dirDeriv2 u x 0 0 (-1) = 0) ∧
      (∀ s : ℝ, dirDeriv2 u (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
      (∀ s : ℝ, dirDeriv2 u (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
      triBoundaryInt u = 0) ∧
    (∀ x y : ℝ,
      iteratedDeriv 2 (fun s => triU s y) x +
        iteratedDeriv 2 (fun s => triU x s) y + μ₂ * triU x y = 0) ∧
    (∀ x : ℝ, dirDeriv2 triU x 0 0 (-1) = -1) ∧
    (∀ s : ℝ, dirDeriv2 triU (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = -1) ∧
    (∀ s : ℝ, dirDeriv2 triU (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = -1) ∧
    μ₂ * triBoundaryInt triU =
      8 * Real.sqrt 3 + 4 * Real.pi * (Real.cos (Real.pi / Real.sqrt 3) / Real.sin (Real.pi / Real.sqrt 3)) ∧
    μ₂ * triBoundaryInt triU > (1 / 2) * (6 ^ 2 / Real.sqrt 3) := by
  refine ⟨?_, tri_U_ok⟩
  intro u hu
  rcases hu with rfl | rfl
  · exact tri_Ts_ok
  · exact tri_Ta_ok

private lemma main_body :
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val),
          2 ^ (n - 1) * Real.pi * (sigma a n / (a ⟨0, by omega⟩ * a i)) *
            (1 / Real.tan (Real.pi / 2 * (a i / a ⟨0, by omega⟩)))) +
        2 ^ (n + 1) * sigma a (n - 2) ≥
      ((n : ℝ) - 1) / n * 2 ^ n * (sigma a (n - 1) ^ 2 / sigma a n)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      (boxLHS hn a = boxRHS a ↔ ∀ i : Fin n, a i = a ⟨0, by omega⟩)) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      let a₀ := a ⟨0, by omega⟩
      let μ₂ := (Real.pi / (2 * a₀)) ^ 2
      (∀ c ∈ Set.Ioo 0 μ₂,
        (∀ i : Fin n, 0 < Real.sin (Real.sqrt c * a i)) ∧
        (∀ x : Fin n → ℝ,
          (∑ i : Fin n, iteratedDeriv 2 (fun t => boxU c a (Function.update x i t)) (x i)) +
            c * boxU c a x = 0) ∧
        (∀ (i : Fin n) (x : Fin n → ℝ),
          deriv (fun t => boxU c a (Function.update x i t)) (a i) = -1 ∧
          -deriv (fun t => boxU c a (Function.update x i t)) (-a i) = -1) ∧
        boxBoundaryInt c a =
          ∑ i : Fin n,
            ((1 / Real.sqrt c) * (2 ^ n * sigma a n / a i) *
                (Real.cos (Real.sqrt c * a i) / Real.sin (Real.sqrt c * a i)) +
              (1 / c) * (2 ^ n * sigma a n / a i) *
                ∑ j ∈ Finset.univ.erase i, (1 / a j))) ∧
      Filter.Tendsto (fun c => c * boxBoundaryInt c a) (nhdsWithin μ₂ (Set.Iio μ₂))
        (nhds (boxLHS hn a))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (a : Fin n → ℝ), Antitone a → (∀ i, 0 < a i) →
      let P := 2 ^ n * sigma a (n - 1)
      let corRHS := 2 ^ n * (n : ℝ) * ((n : ℝ) - 1) *
        (P / ((n : ℝ) * 2 ^ n)) ^ (((n : ℝ) - 2) / ((n : ℝ) - 1))
      boxLHS hn a ≥ corRHS ∧
      (boxLHS hn a = corRHS ↔ ∀ i : Fin n, a i = a ⟨0, by omega⟩)) ∧
    (let μ₂ : ℝ := 4 * Real.pi ^ 2 / 9;
      (∀ u ∈ ({triTs01, triTa01} : Set (ℝ → ℝ → ℝ)),
        (∀ x y : ℝ,
          iteratedDeriv 2 (fun s => u s y) x + iteratedDeriv 2 (fun s => u x s) y + μ₂ * u x y = 0) ∧
        (∀ x : ℝ, dirDeriv2 u x 0 0 (-1) = 0) ∧
        (∀ s : ℝ, dirDeriv2 u (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = 0) ∧
        (∀ s : ℝ, dirDeriv2 u (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = 0) ∧
        triBoundaryInt u = 0) ∧
      (∀ x y : ℝ,
        iteratedDeriv 2 (fun s => triU s y) x +
          iteratedDeriv 2 (fun s => triU x s) y + μ₂ * triU x y = 0) ∧
      (∀ x : ℝ, dirDeriv2 triU x 0 0 (-1) = -1) ∧
      (∀ s : ℝ, dirDeriv2 triU (1 - s) (Real.sqrt 3 * s) (Real.sqrt 3 / 2) (1 / 2) = -1) ∧
      (∀ s : ℝ, dirDeriv2 triU (-1 + s) (Real.sqrt 3 * s) (-(Real.sqrt 3 / 2)) (1 / 2) = -1) ∧
      μ₂ * triBoundaryInt triU =
        8 * Real.sqrt 3 + 4 * Real.pi * (Real.cos (Real.pi / Real.sqrt 3) / Real.sin (Real.pi / Real.sqrt 3)) ∧
      μ₂ * triBoundaryInt triU > (1 / 2) * (6 ^ 2 / Real.sqrt 3)) := by
  refine ⟨fun n hn a hanti ha => (ineq_1_7_and_eq hn a hanti ha).1,
    fun n hn a hanti ha => (ineq_1_7_and_eq hn a hanti ha).2,
    fun n hn a hanti ha => box_pde_and_limit hn a hanti ha,
    ?_, equilateral_triangle_results⟩
  intro n hn a hanti ha P corRHS
  have hσ_pos : 0 < sigma a n := sigma_pos ha
  have hσ1_pos : 0 < sigma a (n - 1) := by
    rw [sigma_n_sub_one (by omega) ha]
    exact Finset.sum_pos (fun i _ => div_pos hσ_pos (ha i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmac := maclaurin_sigma hn ha
  set s := sigma a (n - 1) / (n : ℝ)
  have hs_pos : 0 < s := by positivity
  have hP_eq : P / ((n : ℝ) * 2 ^ n) = s := by
    dsimp only [P, s]
    have h1 : (n : ℝ) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h1, h2]
  have hcor_le_rhs : corRHS ≤ boxRHS a := by
    dsimp only [corRHS, boxRHS]
    rw [hP_eq]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hdiv : sigma a (n - 1) ^ 2 / s ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤
        sigma a (n - 1) ^ 2 / sigma a n :=
      div_le_div_of_nonneg_left (sq_nonneg _) hσ_pos hmac
    have hLHS_eq : 2 ^ n * (n : ℝ) * ((n : ℝ) - 1) * s ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) =
        ((n : ℝ) - 1) / (n : ℝ) * 2 ^ n *
          (sigma a (n - 1) ^ 2 / s ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
      have hsq_eq : sigma a (n - 1) ^ 2 = (n : ℝ) ^ 2 * s ^ (2 : ℝ) := by
        dsimp only [s]; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hn_pos.ne']
      rw [hsq_eq]
      have hsub : s ^ (2 : ℝ) / s ^ ((n : ℝ) / ((n : ℝ) - 1)) =
          s ^ (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
        rw [← Real.rpow_sub hs_pos]; congr 1
        field_simp [hn1_pos.ne']; ring
      calc 2 ^ n * (n : ℝ) * ((n : ℝ) - 1) * s ^ (((n : ℝ) - 2) / ((n : ℝ) - 1))
          = ((n : ℝ) - 1) / (n : ℝ) * 2 ^ n * ((n : ℝ) ^ 2 * (s ^ (2 : ℝ) / s ^ ((n : ℝ) / ((n : ℝ) - 1)))) := by
            rw [hsub]; field_simp [hn_pos.ne']
        _ = ((n : ℝ) - 1) / (n : ℝ) * 2 ^ n * ((n : ℝ) ^ 2 * s ^ (2 : ℝ) / s ^ ((n : ℝ) / ((n : ℝ) - 1))) := by ring
    rw [hLHS_eq]
    exact mul_le_mul_of_nonneg_left hdiv (by positivity)
  obtain ⟨hge, heq_iff⟩ := ineq_1_7_and_eq hn a hanti ha
  refine ⟨le_trans hcor_le_rhs hge, ?_⟩
  constructor
  · intro heq
    exact heq_iff.mp (by linarith)
  · intro hall
    have h1 : boxLHS hn a = boxRHS a := heq_iff.mpr hall
    have ha0_pos : 0 < a ⟨0, by omega⟩ := ha ⟨0, by omega⟩
    have hσ_eq : sigma a n = a ⟨0, by omega⟩ ^ n := by
      rw [sigma_self]; simp [hall]
    have hσ1_eq : sigma a (n - 1) = (n : ℝ) * a ⟨0, by omega⟩ ^ (n - 1) := by
      rw [sigma_n_sub_one (by omega) ha, hσ_eq]
      simp_rw [hall]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      exact pow_div_self_eq (a ⟨0, by omega⟩) n ha0_pos.ne' (by omega)
    rw [h1]; dsimp only [boxRHS, corRHS]
    rw [hP_eq]
    have hs_eq : s = a ⟨0, by omega⟩ ^ (n - 1) := by
      dsimp only [s]; rw [hσ1_eq]
      have : (n : ℝ) ≠ 0 := by positivity
      field_simp [this]
    rw [hs_eq, ← Real.rpow_natCast (a ⟨0, by omega⟩) (n - 1),
      ← Real.rpow_mul ha0_pos.le, hσ_eq, hσ1_eq]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hexp : ((n - 1 : ℕ) : ℝ) * (((n : ℝ) - 2) / ((n : ℝ) - 1)) = ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; field_simp [hn1_ne]
    rw [hexp, Real.rpow_natCast]
    have ha_pow : (a ⟨0, by omega⟩ ^ (n - 1)) ^ 2 / a ⟨0, by omega⟩ ^ n = a ⟨0, by omega⟩ ^ (n - 2) := by
      rw [← pow_mul]
      have hsub : (n - 1) * 2 = (n - 2) + n := by omega
      rw [hsub, pow_add]
      field_simp [ha0_pos.ne']
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    calc ((n : ℝ) - 1) / (n : ℝ) * 2 ^ n *
          (((n : ℝ) * a ⟨0, by omega⟩ ^ (n - 1)) ^ 2 / a ⟨0, by omega⟩ ^ n)
        = 2 ^ n * (n : ℝ) * ((n : ℝ) - 1) *
            ((a ⟨0, by omega⟩ ^ (n - 1)) ^ 2 / a ⟨0, by omega⟩ ^ n) := by
              field_simp [hn_ne]
      _ = 2 ^ n * (n : ℝ) * ((n : ℝ) - 1) * a ⟨0, by omega⟩ ^ (n - 2) := by rw [ha_pow]

end OMA.P_arxiv_2211_15110_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_15110_c2.main :=
  OMA.P_arxiv_2211_15110_c2.main_body
