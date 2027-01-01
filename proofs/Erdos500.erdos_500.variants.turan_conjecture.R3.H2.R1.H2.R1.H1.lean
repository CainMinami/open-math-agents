import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1
import Mathlib

open Finset

namespace Lane4Erdos500H1

private lemma erase_triple_fst {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) :
    ({a, b, c} : Finset α).erase a = {b, c} := by
  ext x; simp [hab, hac]

private lemma erase_triple_snd {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxb, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hxb
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hbc.symm, Or.inr (Or.inr rfl)⟩

private lemma erase_triple_thd {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hxc, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxc
  · rintro (rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩

private noncomputable def F {n : ℕ} (G : Finset (Finset (Fin n))) (x : Fin n → ℝ) : ℝ :=
  54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3

private noncomputable def d_w {n : ℕ} (G : Finset (Finset (Fin n))) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b

private noncomputable def L_w {n : ℕ} (G : Finset (Finset (Fin n))) (w v : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, v j * (18 * d_w G w j + 5 * w j ^ 2)

private noncomputable def Q_w {n : ℕ} (G : Finset (Finset (Fin n))) (w v : Fin n → ℝ) : ℝ :=
  18 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + 5 * ∑ i, w i * v i ^ 2

private lemma prod_card_three_expand {n : ℕ} {e : Finset (Fin n)} (he : e.card = 3)
    (w v : Fin n → ℝ) (t : ℝ) :
    (∏ i ∈ e, (w i + t * v i)) =
      (∏ i ∈ e, w i)
      + t * (∑ a ∈ e, v a * ∏ b ∈ e.erase a, w b)
      + t ^ 2 * (∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b)
      + t ^ 3 * (∏ i ∈ e, v i) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp he
  have h_a := erase_triple_fst hab hac
  have h_b := erase_triple_snd hab hbc
  have h_c := erase_triple_thd hac hbc
  simp only [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    hab, hac, hbc, or_self, not_false_eq_true, Finset.prod_singleton,
    Finset.sum_singleton, h_a, h_b, h_c]
  ring

private lemma sum_edge_linear_eq {n : ℕ} (G : Finset (Finset (Fin n))) (w v : Fin n → ℝ) :
    (∑ e ∈ G, ∑ a ∈ e, v a * ∏ b ∈ e.erase a, w b) =
      ∑ j : Fin n, v j * d_w G w j := by
  trans (∑ e ∈ G, ∑ j : Fin n, if j ∈ e then v j * ∏ b ∈ e.erase j, w b else 0)
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext j; simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [d_w, Finset.mul_sum, ← Finset.sum_filter]

private lemma F_expand {n : ℕ} (G : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ G, e.card = 3) (w v : Fin n → ℝ) (t : ℝ) :
    F G (fun i => w i + t * v i) =
      F G w + 3 * t * L_w G w v + 3 * t ^ 2 * Q_w G w v + t ^ 3 * F G v := by
  have hG : (∑ e ∈ G, ∏ i ∈ e, (w i + t * v i)) =
      (∑ e ∈ G, ∏ i ∈ e, w i)
      + t * (∑ e ∈ G, ∑ a ∈ e, v a * ∏ b ∈ e.erase a, w b)
      + t ^ 2 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b)
      + t ^ 3 * (∑ e ∈ G, ∏ i ∈ e, v i) := by
    have hcongr : (∑ e ∈ G, ∏ i ∈ e, (w i + t * v i)) =
        ∑ e ∈ G, ((∏ i ∈ e, w i)
          + t * (∑ a ∈ e, v a * ∏ b ∈ e.erase a, w b)
          + t ^ 2 * (∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b)
          + t ^ 3 * (∏ i ∈ e, v i)) :=
      Finset.sum_congr rfl fun e he => prod_card_three_expand (h3 e he) w v t
    rw [hcongr]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hC : (∑ i : Fin n, (w i + t * v i) ^ 3) =
      (∑ i : Fin n, w i ^ 3)
      + 3 * t * (∑ i : Fin n, v i * w i ^ 2)
      + 3 * t ^ 2 * (∑ i : Fin n, w i * v i ^ 2)
      + t ^ 3 * (∑ i : Fin n, v i ^ 3) := by
    have hcongr : (∑ i : Fin n, (w i + t * v i) ^ 3) =
        ∑ i : Fin n, (w i ^ 3 + 3 * t * (v i * w i ^ 2)
          + 3 * t ^ 2 * (w i * v i ^ 2) + t ^ 3 * v i ^ 3) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hcongr]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL : L_w G w v = 18 * (∑ j : Fin n, v j * d_w G w j) + 5 * (∑ i : Fin n, v i * w i ^ 2) := by
    unfold L_w
    have : (∑ j : Fin n, v j * (18 * d_w G w j + 5 * w j ^ 2)) =
        ∑ j : Fin n, (18 * (v j * d_w G w j) + 5 * (v j * w j ^ 2)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold F Q_w
  rw [hG, hC, sum_edge_linear_eq, hL]
  ring

private lemma L_w_self {n : ℕ} (G : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ G, e.card = 3) (w : Fin n → ℝ) :
    L_w G w w = F G w := by
  have h1 : (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, w b) = 3 * ∑ e ∈ G, ∏ i ∈ e, w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (h3 e he)
    have h_a := erase_triple_fst hab hac
    have h_b := erase_triple_snd hab hbc
    have h_c := erase_triple_thd hac hbc
    simp only [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hab, hac, hbc, or_self, not_false_eq_true, Finset.prod_singleton,
      Finset.sum_singleton, h_a, h_b, h_c]
    ring
  have hL : L_w G w w = 18 * (∑ j : Fin n, w j * d_w G w j) + 5 * (∑ i : Fin n, w i ^ 3) := by
    unfold L_w
    have : (∑ j : Fin n, w j * (18 * d_w G w j + 5 * w j ^ 2)) =
        ∑ j : Fin n, (18 * (w j * d_w G w j) + 5 * w j ^ 3) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hL, ← sum_edge_linear_eq, h1, F]
  ring

private lemma edge_quad_pair {n : ℕ} {e : Finset (Fin n)} (he : e.card = 3)
    (w : Fin n → ℝ) {p q : Fin n} (hpq : p ≠ q) :
    (∑ a ∈ e, w a * ∏ b ∈ e.erase a, ((if b = p then (1 : ℝ) else 0) - if b = q then 1 else 0)) =
      if p ∈ e ∧ q ∈ e then -(∏ c ∈ (e.erase p).erase q, w c) else 0 := by
  set v : Fin n → ℝ := fun b => (if b = p then (1 : ℝ) else 0) - if b = q then 1 else 0
  have hvp : v p = 1 := by simp [v, hpq]
  have hvq : v q = -1 := by simp [v, hpq.symm]
  have hvo : ∀ x, x ≠ p → x ≠ q → v x = 0 := fun x hxp hxq => by simp [v, hxp, hxq]
  by_cases hpq_mem : p ∈ e ∧ q ∈ e
  · rw [if_pos hpq_mem]
    have hcard1 : ((e.erase p).erase q).card = 1 := by
      have h1 : (e.erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hpq_mem.1, he]
      have hq_mem : q ∈ e.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hpq_mem.2⟩
      rw [Finset.card_erase_of_mem hq_mem, h1]
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
    have hr_mem : r ∈ (e.erase p).erase q := by rw [hr_eq]; simp
    have hrq : r ≠ q := (Finset.mem_erase.mp hr_mem).1
    have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).1
    have he_eq : e = {p, q, r} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_cases hxp : x = p
        · simp [hxp]
        · by_cases hxq : x = q
          · simp [hxq]
          · have hx_in : x ∈ (e.erase p).erase q :=
              Finset.mem_erase.mpr ⟨hxq, Finset.mem_erase.mpr ⟨hxp, hx⟩⟩
            rw [hr_eq, Finset.mem_singleton] at hx_in
            simp [hx_in]
      · rw [he]
        have hpr : p ≠ r := hrp.symm
        have hqr : q ≠ r := hrq.symm
        simp [Finset.card_insert_of_notMem, hpq, hpr, hqr]
    rw [hr_eq, Finset.prod_singleton, he_eq]
    have hpr : p ≠ r := hrp.symm
    have hqr : q ≠ r := hrq.symm
    have h_p := erase_triple_fst hpq hpr
    have h_q := erase_triple_snd hpq hqr
    have h_r := erase_triple_thd hpr hqr
    simp only [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      hpq, hpr, hqr, or_self, not_false_eq_true, Finset.prod_singleton,
      Finset.sum_singleton, h_p, h_q, h_r, hvp, hvq, hvo r hrp hrq]
    ring
  · rw [if_neg hpq_mem]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hzero : ∃ b ∈ e.erase a, v b = 0 := by
      have hcard2 : (e.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, he]
      obtain ⟨b₁, b₂, hb12, hbeq⟩ := Finset.card_eq_two.mp hcard2
      have hb1e : b₁ ∈ e := Finset.mem_of_mem_erase (by rw [hbeq]; simp)
      have hb2e : b₂ ∈ e := Finset.mem_of_mem_erase (by rw [hbeq]; simp)
      by_cases hb1 : b₁ = p ∨ b₁ = q
      · by_cases hb2 : b₂ = p ∨ b₂ = q
        · exfalso
          apply hpq_mem
          rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
          · exact absurd rfl hb12
          · exact ⟨hb1e, hb2e⟩
          · exact ⟨hb2e, hb1e⟩
          · exact absurd rfl hb12
        · push Not at hb2
          exact ⟨b₂, by rw [hbeq]; simp, hvo b₂ hb2.1 hb2.2⟩
      · push Not at hb1
        exact ⟨b₁, by rw [hbeq]; simp, hvo b₁ hb1.1 hb1.2⟩
    obtain ⟨b, hb_mem, hb_zero⟩ := hzero
    rw [Finset.prod_eq_zero hb_mem hb_zero, mul_zero]

theorem main_proof :
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    ∀ w ∈ stdSimplex ℝ (Fin n),
      (∀ x ∈ stdSimplex ℝ (Fin n),
        54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ x ∈ stdSimplex ℝ (Fin n), ∀ y ∈ stdSimplex ℝ (Fin n),
        (∀ i, x i + y i = 2 * w i) → x ≠ y →
        (54 * (∑ e ∈ G, ∏ i ∈ e, x i) + 5 * ∑ i, x i ^ 3) +
        (54 * (∑ e ∈ G, ∏ i ∈ e, y i) + 5 * ∑ i, y i ^ 3) <
        2 * (54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3)) →
      (∀ j : Fin n,
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) ∧
      (∀ j : Fin n, 0 < w j →
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 =
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) ∧
      (∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∀ i, w i = 0 → v i = 0) → v ≠ 0 →
        18 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + 5 * ∑ i, w i * v i ^ 2 < 0) ∧
      (∀ p q : Fin n, p ≠ q → 0 < w p → 0 < w q →
        5 * (w p + w q) <
        18 * ∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c) := by
  intro n G h3 w hw hmax hstab
  have hw_nonneg : ∀ i, 0 ≤ w i := hw.1
  have hw_sum : ∑ i, w i = 1 := hw.2
  have h1 : ∀ j : Fin n, 18 * d_w G w j + 5 * w j ^ 2 ≤ F G w := by
    intro j
    by_contra hlt
    push Not at hlt
    set v : Fin n → ℝ := fun i => (if i = j then (1 : ℝ) else 0) - w i
    have hLv : L_w G w v = (18 * d_w G w j + 5 * w j ^ 2) - F G w := by
      have hsplit : L_w G w v =
          (∑ i : Fin n, (if i = j then (1 : ℝ) else 0) * (18 * d_w G w i + 5 * w i ^ 2)) - L_w G w w := by
        unfold L_w
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [v]; ring
      rw [hsplit, L_w_self G h3 w]
      simp
    set δ : ℝ := (18 * d_w G w j + 5 * w j ^ 2) - F G w
    have hδ : 0 < δ := sub_pos.mpr hlt
    set M : ℝ := 3 * |Q_w G w v| + |F G v| + 1
    have hM : 0 < M := by positivity
    set t : ℝ := min 1 (δ / M)
    have ht_pos : 0 < t := lt_min one_pos (div_pos hδ hM)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ δ / M := min_le_right _ _
    have hx_mem : (fun i => w i + t * v i) ∈ stdSimplex ℝ (Fin n) := by
      constructor
      · intro i
        dsimp only [v]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le1
        have hwi : 0 ≤ w i := hw_nonneg i
        have hif : 0 ≤ (if i = j then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        have : w i + t * ((if i = j then (1 : ℝ) else 0) - w i) =
            (1 - t) * w i + t * (if i = j then (1 : ℝ) else 0) := by ring
        rw [this]
        nlinarith
      · have hsum_v : ∑ i : Fin n, v i = 0 := by
          dsimp only [v]
          rw [Finset.sum_sub_distrib, hw_sum]
          simp
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v, hw_sum]
        ring
    have hle : F G (fun i => w i + t * v i) ≤ F G w := hmax _ hx_mem
    rw [F_expand G h3 w v t, hLv] at hle
    have hbound : -(3 * t ^ 2 * Q_w G w v + t ^ 3 * F G v) ≤ t ^ 2 * M := by
      have hQ : -(3 * Q_w G w v) ≤ 3 * |Q_w G w v| := by
        have := neg_le_abs (Q_w G w v); linarith
      have hFv : -(t * F G v) ≤ |F G v| := by
        have h1 : |t * F G v| = t * |F G v| := by rw [abs_mul, abs_of_pos ht_pos]
        have h2 : -(t * F G v) ≤ |t * F G v| := neg_le_abs _
        have h3' : t * |F G v| ≤ 1 * |F G v| := mul_le_mul_of_nonneg_right ht_le1 (abs_nonneg _)
        linarith
      have hstep : -(3 * Q_w G w v + t * F G v) ≤ M := by
        dsimp only [M]; linarith
      have : -(3 * t ^ 2 * Q_w G w v + t ^ 3 * F G v) = t ^ 2 * (-(3 * Q_w G w v + t * F G v)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hstep (sq_nonneg t)
    have htm : t * M ≤ δ := (le_div_iff₀ hM).mp ht_le_div
    have ht2m : t ^ 2 * M ≤ t * δ := by
      have : t ^ 2 * M = t * (t * M) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left htm ht_pos.le
    have h3δ : 3 * t * δ ≤ t ^ 2 * M := by linarith
    have : 2 * t * δ ≤ 0 := by linarith
    have hpos2 : 0 < 2 * t * δ := by positivity
    linarith
  have h2 : ∀ j : Fin n, 0 < w j → 18 * d_w G w j + 5 * w j ^ 2 = F G w := by
    intro j hwj
    have hsum_zero : ∑ i : Fin n, w i * (F G w - (18 * d_w G w i + 5 * w i ^ 2)) = 0 := by
      have : (∑ i : Fin n, w i * (F G w - (18 * d_w G w i + 5 * w i ^ 2))) =
          (∑ i : Fin n, w i) * F G w - L_w G w w := by
        unfold L_w
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [this, hw_sum, one_mul, L_w_self G h3 w, sub_self]
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ w i * (F G w - (18 * d_w G w i + 5 * w i ^ 2)) := fun i _ =>
      mul_nonneg (hw_nonneg i) (sub_nonneg.mpr (h1 i))
    have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj_zero with h0 | hdiff
    · linarith
    · linarith
  have h3_hess : ∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∀ i, w i = 0 → v i = 0) → v ≠ 0 →
      Q_w G w v < 0 := by
    intro v hv_sum hv_supp hv_ne
    have hpos_exists : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin n, 0 ≤ w i + t * v i ∧ 0 ≤ w i - t * v i := by
      by_cases hS : (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).Nonempty
      · set S := Finset.univ.filter (fun i : Fin n => v i ≠ 0)
        set f : Fin n → ℝ := fun i => w i / |v i|
        obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image S f hS
        have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
        have hwi₀_pos : 0 < w i₀ := by
          rcases lt_or_eq_of_le (hw_nonneg i₀) with hlt | heq
          · exact hlt
          · exact absurd (hv_supp i₀ heq.symm) hvi₀
        refine ⟨f i₀, div_pos hwi₀_pos (abs_pos.mpr hvi₀), fun i => ?_⟩
        by_cases hvi : v i = 0
        · simp [hvi, hw_nonneg i]
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩
          have hle : f i₀ ≤ w i / |v i| := hi₀_min i hiS
          have hmul : f i₀ * |v i| ≤ w i := (le_div_iff₀ (abs_pos.mpr hvi)).mp hle
          have h1' : -(f i₀ * v i) ≤ f i₀ * |v i| := by
            have := neg_le_abs (v i)
            have hf0 : 0 ≤ f i₀ := le_of_lt (div_pos hwi₀_pos (abs_pos.mpr hvi₀))
            nlinarith
          have h2' : f i₀ * v i ≤ f i₀ * |v i| := by
            have := le_abs_self (v i)
            have hf0 : 0 ≤ f i₀ := le_of_lt (div_pos hwi₀_pos (abs_pos.mpr hvi₀))
            nlinarith
          exact ⟨by linarith, by linarith⟩
      · exfalso
        apply hv_ne
        ext i
        by_contra hvi
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩⟩
    obtain ⟨t, ht_pos, ht_bounds⟩ := hpos_exists
    set x : Fin n → ℝ := fun i => w i + t * v i
    set y : Fin n → ℝ := fun i => w i - t * v i
    have hx_mem : x ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => (ht_bounds i).1, ?_⟩
      dsimp only [x]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hv_sum, hw_sum]
      ring
    have hy_mem : y ∈ stdSimplex ℝ (Fin n) := by
      refine ⟨fun i => (ht_bounds i).2, ?_⟩
      dsimp only [y]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, hw_sum]
      ring
    have hxy_sum : ∀ i, x i + y i = 2 * w i := fun i => by dsimp only [x, y]; ring
    have hxy_ne : x ≠ y := by
      intro heq
      apply hv_ne
      ext i
      have hi : x i = y i := congrFun heq i
      dsimp only [x, y] at hi
      have : 2 * t * v i = 0 := by linarith
      rcases mul_eq_zero.mp this with h2t | hvi
      · linarith
      · exact hvi
    have hlt := hstab x hx_mem y hy_mem hxy_sum hxy_ne
    have hFx : F G x = F G w + 3 * t * L_w G w v + 3 * t ^ 2 * Q_w G w v + t ^ 3 * F G v :=
      F_expand G h3 w v t
    have hFy : F G y = F G w + 3 * (-t) * L_w G w v + 3 * (-t) ^ 2 * Q_w G w v + (-t) ^ 3 * F G v := by
      have hy_eq : y = fun i => w i + (-t) * v i := by ext i; dsimp only [y]; ring
      rw [hy_eq]
      exact F_expand G h3 w v (-t)
    have h6 : 6 * t ^ 2 * Q_w G w v < 0 := by
      change F G x + F G y < 2 * F G w at hlt
      rw [hFx, hFy] at hlt
      linarith
    have h6t2 : 0 < 6 * t ^ 2 := by positivity
    nlinarith
  have h4 : ∀ p q : Fin n, p ≠ q → 0 < w p → 0 < w q →
      5 * (w p + w q) <
      18 * ∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c := by
    intro p q hpq hwp hwq
    set v : Fin n → ℝ := fun i => (if i = p then (1 : ℝ) else 0) - if i = q then 1 else 0
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      dsimp only [v]
      rw [Finset.sum_sub_distrib]
      simp
    have hv_supp : ∀ i, w i = 0 → v i = 0 := by
      intro i hwi
      have hip : i ≠ p := fun h => by rw [h] at hwi; linarith
      have hiq : i ≠ q := fun h => by rw [h] at hwi; linarith
      simp [v, hip, hiq]
    have hv_ne : v ≠ 0 := by
      intro h0
      have hp : v p = 0 := congrFun h0 p
      simp [v, hpq] at hp
    have hQlt : Q_w G w v < 0 := h3_hess v hv_sum hv_supp hv_ne
    have hQ_edge : (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) =
        -(∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c) := by
      have hcongr : (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) =
          ∑ e ∈ G, if p ∈ e ∧ q ∈ e then -(∏ c ∈ (e.erase p).erase q, w c) else 0 :=
        Finset.sum_congr rfl fun e he => edge_quad_pair (h3 e he) w hpq
      rw [hcongr, ← Finset.sum_filter, Finset.sum_neg_distrib]
    have hQ_diag : (∑ i : Fin n, w i * v i ^ 2) = w p + w q := by
      have hcongr : (∑ i : Fin n, w i * v i ^ 2) =
          ∑ i : Fin n, ((if i = p then w p else 0) + (if i = q then w q else 0)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hip : i = p
        · subst hip; simp [v, hpq]
        · by_cases hiq : i = q
          · subst hiq; simp [v, hpq.symm]
          · simp [v, hip, hiq]
      rw [hcongr, Finset.sum_add_distrib]
      simp
    unfold Q_w at hQlt
    rw [hQ_edge, hQ_diag] at hQlt
    linarith
  exact ⟨h1, h2, h3_hess, h4⟩

end Lane4Erdos500H1

theorem OMA.solution : OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1.H1 :=
  Lane4Erdos500H1.main_proof
