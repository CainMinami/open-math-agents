import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1.H4.R1.H1.R1 for Exit A Over-Cap F3-B

Runs Stage 1 attachment and tracks the deterministic F3-B Phase-1 degree/dF trajectory,
splitting F3-B into three independent subcases:
- H1: High regime after Phase 1 (`¬(M_f + 1 ≤ t ∧ M_f ≤ p + q - 2)`).
- H2: Low regime with `Dm_f ≤ 2`.
- H3: Low regime with `3 ≤ Dm_f`.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega



private def attS (att : List (ℕ × ℕ)) : ℕ := (att.map Prod.snd).sum

private def attB (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.2 + 1)).sum

private def attB1 (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.1 - 1 - p.2)).sum

private def attDF (att : List (ℕ × ℕ)) : ℕ := (att.map (fun p => p.1 - p.2)).sum

private def attC (att : List (ℕ × ℕ)) : Multiset ℕ := (att.map Prod.fst : Multiset ℕ)

private def attValid (att : List (ℕ × ℕ)) : Prop := ∀ p ∈ att, 1 ≤ p.2 ∧ p.2 ≤ p.1 - 1


private lemma list_head_rel_of_pairwise {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
    z = L.head hne ∨ r (L.head hne) z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)

/-- Lexicographic order for Stage 1: descending by `deg`, tie-breaking ascending by `attDF`. -/

private def s5LexStage1 (a b : ℕ × List (ℕ × ℕ)) : Prop :=
  a.1 > b.1 ∨ (a.1 = b.1 ∧ attDF a.2 ≤ attDF b.2)

/-- Insert `(deg, att)` into a list sorted descending by `deg`, tie-breaking ascending by `attDF`. -/

private def s5InsertDesc (item : ℕ × List (ℕ × ℕ)) :
    List (ℕ × List (ℕ × ℕ)) → List (ℕ × List (ℕ × ℕ))
  | [] => [item]
  | hd :: tl =>
    if item.1 > hd.1 ∨ (item.1 = hd.1 ∧ attDF item.2 ≤ attDF hd.2) then item :: hd :: tl
    else hd :: s5InsertDesc item tl


private lemma s5InsertDesc_props (item : ℕ × List (ℕ × ℕ)) (L : List (ℕ × List (ℕ × ℕ)))
    (hpw : List.Pairwise s5LexStage1 L) :
    (s5InsertDesc item L).length = L.length + 1 ∧
    ((s5InsertDesc item L : Multiset _) = item ::ₘ (L : Multiset _)) ∧
    List.Pairwise s5LexStage1 (s5InsertDesc item L) := by
  induction L with
  | nil => simp [s5InsertDesc]
  | cons hd tl ih =>
    have hpw_tl : List.Pairwise s5LexStage1 tl := (List.pairwise_cons.mp hpw).2
    have hhd_ge : ∀ x ∈ tl, s5LexStage1 hd x := (List.pairwise_cons.mp hpw).1
    rcases ih hpw_tl with ⟨hlen, hms, hpw'⟩
    simp only [s5InsertDesc]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact h
      · have hdx := hhd_ge x hxt
        dsimp only [s5LexStage1] at hdx ⊢; omega
    · refine ⟨by simp [hlen], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
      · intro x hx
        have hmem : x ∈ (s5InsertDesc item tl : Multiset _) := Multiset.mem_coe.mpr hx
        rw [hms] at hmem
        rcases Multiset.mem_cons.mp hmem with rfl | hxt
        · dsimp only [s5LexStage1]; omega
        · exact hhd_ge x (Multiset.mem_coe.mp hxt)


private lemma s5_stage1_stop4_props {M c₁ Y_top c_in_sum : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 : List (ℕ × List (ℕ × ℕ))}
    (hM3 : 3 ≤ M) (hc1 : 1 ≤ c₁) (hb_len : (it0 :: it1 :: b_tl2).length = M)
    (hbpw : List.Pairwise s5LexStage1 (it0 :: it1 :: b_tl2))
    (hb_all : ∀ it ∈ it0 :: it1 :: b_tl2, 2 ≤ it.1 ∧ attValid it.2)
    (h0_ge4 : 4 ≤ it0.1) (y : ℕ) (co_tl : List ℕ) (b₁ sr : ℕ)
    (hy_bd : 2 ≤ y ∧ y ≤ Y_top) (hco_tl_sum : 2 * co_tl.length ≤ co_tl.sum)
    (hcin : M * Y_top ≤ c_in_sum)
    (hsum1 : ((it0 :: it1 :: b_tl2).map Prod.fst).sum = (2 * M + 1) + sr + (co_tl.length + 1) + c₁)
    (hsum2 : ((it0 :: it1 :: b_tl2).map Prod.fst).sum + b₁ = c_in_sum + (y + co_tl.sum) + c₁)
    (hinv : it0.1 ≤ Y_top ∨ sr + 3 ≤ M + b₁) (hsr_pos : 1 ≤ sr) :
    let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
    let k := min sr (min (y - 1) max_k)
    (it1.1 = 2 → sr + 5 ≤ it0.1) ∧ 1 ≤ max_k ∧ 1 ≤ k ∧ y - 1 - k ≤ b₁ ∧ (1 ≤ b₁ → y - 1 - k < b₁) := by
  have hpw_tl : List.Pairwise s5LexStage1 (it1 :: b_tl2) := (List.pairwise_cons.mp hbpw).2
  have h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1 := fun z hz => by
    have := (List.pairwise_cons.mp hbpw).1 z hz; dsimp only [s5LexStage1] at this; omega
  have h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1 := fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hzr
    · exact le_rfl
    · have := (List.pairwise_cons.mp hpw_tl).1 z hzr; dsimp only [s5LexStage1] at this; omega
  have hit1_eq2_sr : it1.1 = 2 → sr + 5 ≤ it0.1 := by
    intro h12
    have haux : ∀ L : List (ℕ × List (ℕ × ℕ)), (∀ z ∈ L, z.1 = 2) →
        (L.map Prod.fst).sum = 2 * L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a r ihr =>
        intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := ha a (by simp); have := ihr (fun z hz => ha z (by simp [hz])); omega
    have htl_sum : ((it1 :: b_tl2).map Prod.fst).sum = 2 * (M - 1) := by
      have h1 := haux (it1 :: b_tl2) (fun z hz => by
        have := (hb_all z (by simp [hz])).1; have := h1_dom z hz; omega)
      have hl : (it1 :: b_tl2).length = M - 1 := by simp at hb_len ⊢; omega
      omega
    simp only [List.map_cons, List.sum_cons] at hsum1 htl_sum
    clear * - hsum1 htl_sum hc1 hM3; omega
  have hlist_bd : ∀ (L : List (ℕ × List (ℕ × ℕ))) (B : ℕ), (∀ z ∈ L, z.1 ≤ B) →
      (L.map Prod.fst).sum ≤ L.length * B := by
    intro L B; induction L with
    | nil => intro _; simp
    | cons a r ihr =>
      intro ha; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := ha a (by simp); have h2 := ihr (fun z hz => ha z (by simp [hz]))
      nlinarith only [h1, h2]
  have hb_sum_le : ((it0 :: it1 :: b_tl2).map Prod.fst).sum ≤ M * it0.1 := by
    have h1 := hlist_bd (it0 :: it1 :: b_tl2) it0.1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact le_rfl
      · exact h0_dom z hzt)
    simpa [hb_len] using h1
  have hb_sum_strict : it1.1 < it0.1 →
      ((it0 :: it1 :: b_tl2).map Prod.fst).sum + (M - 1) ≤ M * it0.1 := by
    intro hlt
    have h1 := hlist_bd (it1 :: b_tl2) (it0.1 - 1) (fun z hz => by have := h1_dom z hz; omega)
    have hl : (it1 :: b_tl2).length = M - 1 := by simp at hb_len ⊢; omega
    rw [hl] at h1
    simp only [List.map_cons, List.sum_cons] at h1 ⊢
    have hmul : (M - 1) * (it0.1 - 1) + (M - 1) = (M - 1) * it0.1 := by
      rw [← Nat.mul_add_one]; congr 1; omega
    have hM1 : M = (M - 1) + 1 := by omega
    nlinarith only [h1, hmul, hM1]
  have hb1_sr_ge : (M + 1) * (y - 2) + co_tl.length ≤ b₁ + sr := by
    have hcin_y : M * y ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M hy_bd.2) hcin
    have hy2 : (y - 2) + 2 = y := by omega
    nlinarith only [hcin_y, hco_tl_sum, hsum1, hsum2, hy2, hM3]
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  have hmk_pos : 1 ≤ max_k := by
    dsimp only [max_k]; split_ifs with h
    · rcases h with ⟨h5, _⟩ | h2
      · omega
      · have := hit1_eq2_sr h2; omega
    · omega
  let k := min sr (min (y - 1) max_k)
  have hk1 : 1 ≤ k := by dsimp only [k]; clear * - hsr_pos hy_bd hmk_pos; omega
  refine ⟨hit1_eq2_sr, hmk_pos, hk1, ?_⟩
  by_cases hk_eq_y : k = y - 1
  · constructor <;> [clear * - hk_eq_y; (intro hb1; clear * - hk_eq_y hb1)] <;> omega
  · by_cases hk_eq_sr : k = sr
    · have hy3 : 3 ≤ y := by dsimp only [k] at hk_eq_y hk_eq_sr; clear * - hk_eq_y hk_eq_sr hsr_pos hy_bd; omega
      have h4 : 4 * (y - 2) ≤ (M + 1) * (y - 2) := Nat.mul_le_mul_right _ (by omega)
      constructor <;> [clear * - h4 hb1_sr_ge hy3 hk_eq_sr; (intro _; clear * - h4 hb1_sr_ge hy3 hk_eq_sr hk_eq_y)] <;> omega
    · have hk_eq_mk : k = max_k := by dsimp only [k] at hk_eq_y hk_eq_sr ⊢; clear * - hk_eq_y hk_eq_sr; omega
      have h1_ne2 : it1.1 ≠ 2 := by
        intro h12; have hs := hit1_eq2_sr h12
        dsimp only [max_k] at hk_eq_mk; rw [if_pos (Or.inr h12)] at hk_eq_mk
        dsimp only [k] at hk_eq_sr; clear * - hs hk_eq_mk hk_eq_sr; omega
      by_cases h5lt : 5 ≤ it0.1 ∧ it1.1 < it0.1
      · have hk_v : k = it0.1 - 4 := by
          dsimp only [max_k] at hk_eq_mk; rw [if_pos (Or.inl h5lt)] at hk_eq_mk; exact hk_eq_mk
        by_cases h0_leY : it0.1 ≤ Y_top
        · have hmul : M * it0.1 ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M h0_leY) hcin
          have hst := hb_sum_strict h5lt.2
          constructor
          · clear * - hsum2 hst hmul hy_bd hc1 hco_tl_sum hM3 hk_v h5lt; omega
          · intro _; clear * - hsum2 hst hmul hy_bd hc1 hco_tl_sum hM3 hk_v h5lt; omega
        · have hinv_r : sr + 3 ≤ M + b₁ := hinv.resolve_left h0_leY
          have hy3 : 3 ≤ y := by clear * - hk_v h5lt hk_eq_y hy_bd hk1; omega
          have h2b : 2 * b₁ ≥ M * (y - 3) + y + 1 := by
            have hy_eq : (y - 3) + 1 = y - 2 := by clear * - hy3; omega
            have hy_eq2 : (y - 3) + 3 = y := by clear * - hy3; omega
            nlinarith only [hb1_sr_ge, hinv_r, hy_eq, hy_eq2, hM3]
          have h3y : 3 * (y - 3) ≤ M * (y - 3) := Nat.mul_le_mul_right _ hM3
          constructor
          · clear * - h2b h3y hy3 hk1; omega
          · intro _; clear * - h2b h3y hy3 hk1; omega
      · have hk_v : k = it0.1 - 3 := by
          dsimp only [max_k] at hk_eq_mk; rw [if_neg (by tauto)] at hk_eq_mk; exact hk_eq_mk
        by_cases h0_leY : it0.1 ≤ Y_top
        · have hmul : M * it0.1 ≤ c_in_sum := le_trans (Nat.mul_le_mul_left M h0_leY) hcin
          constructor
          · clear * - hsum2 hb_sum_le hmul hy_bd hc1 hco_tl_sum hk_v h0_ge4; omega
          · intro _; clear * - hsum2 hb_sum_le hmul hy_bd hc1 hco_tl_sum hk_v h0_ge4; omega
        · have hinv_r : sr + 3 ≤ M + b₁ := hinv.resolve_left h0_leY
          have hy3 : 3 ≤ y := by clear * - hk_v h0_ge4 hk_eq_y hy_bd hk1; omega
          have h2b : 2 * b₁ ≥ M * (y - 3) + y + 1 := by
            have hy_eq : (y - 3) + 1 = y - 2 := by clear * - hy3; omega
            have hy_eq2 : (y - 3) + 3 = y := by clear * - hy3; omega
            nlinarith only [hb1_sr_ge, hinv_r, hy_eq, hy_eq2, hM3]
          have h3y : 3 * (y - 3) ≤ M * (y - 3) := Nat.mul_le_mul_right _ hM3
          constructor
          · clear * - h2b h3y hy3 hk1; omega
          · intro _; clear * - h2b h3y hy3 hk1; omega


private lemma s5_attach_first_step_ms (it0 : ℕ × List (ℕ × ℕ)) (b_tl : List (ℕ × List (ℕ × ℕ)))
    (y k : ℕ) (co_tl : List ℕ) (b_next : List (ℕ × List (ℕ × ℕ)))
    (hk_le : k + 1 ≤ it0.1)
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ (b_tl : Multiset _)) :
    (b_next.map (fun it => it.1 + attB it.2) : Multiset ℕ) =
      ((it0 :: b_tl).map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
    (b_next.map (fun it => attB1 it.2)).sum =
      ((it0 :: b_tl).map (fun it => attB1 it.2)).sum + (y - 1 - k) ∧
    (b_next.map (fun it => attS it.2)).sum =
      ((it0 :: b_tl).map (fun it => attS it.2)).sum + k ∧
    (co_tl : Multiset ℕ) + (b_next.map (fun it => attC it.2)).sum =
      ((y :: co_tl : List ℕ) : Multiset ℕ) + ((it0 :: b_tl).map (fun it => attC it.2)).sum := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    simp only [List.map_cons, ← Multiset.cons_coe, attB, List.sum_cons]
    congr 1; omega
  · have h1 : (b_next.map (fun it => attB1 it.2) : Multiset ℕ) =
        attB1 ((y, k) :: it0.2) ::ₘ (b_tl.map (fun it => attB1 it.2) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    have hb1' : attB1 ((y, k) :: it0.2) = (y - 1 - k) + attB1 it0.2 := by simp [attB1]
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
    clear * - h2 hb1'; omega
  · have h1 : (b_next.map (fun it => attS it.2) : Multiset ℕ) =
        attS ((y, k) :: it0.2) ::ₘ (b_tl.map (fun it => attS it.2) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    have hs' : attS ((y, k) :: it0.2) = k + attS it0.2 := by simp [attS]
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
    clear * - h2 hs'; omega
  · have h1 : (b_next.map (fun it => attC it.2) : Multiset (Multiset ℕ)) =
        attC ((y, k) :: it0.2) ::ₘ (b_tl.map (fun it => attC it.2) : Multiset (Multiset ℕ)) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    have hc' : attC ((y, k) :: it0.2) = y ::ₘ attC it0.2 := by simp [attC]
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons,
      ← Multiset.cons_coe] at h2 ⊢
    rw [h2, hc', ← Multiset.singleton_add y (attC it0.2), ← Multiset.singleton_add y (co_tl : Multiset ℕ)]
    ac_rfl


private lemma s5_attach_first_step_att {Y_top sr y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (h0_ge4 : 4 ≤ it0.1) (hyY : y ≤ Y_top)
    (h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1) (h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1)
    (hk_def : k = min sr (min (y - 1)
      (if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)))
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _))
    (hatt_inv : ∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2,
      p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr = 0 ∨
        ((∀ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ 3)))) :
    ∀ it ∈ b_next, ∀ p ∈ it.2,
      p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr - k = 0 ∨
        ((∀ z ∈ b_next, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_next, z.1 ≤ 3))) := by
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
  have hlift_old : ∀ (p : ℕ × ℕ),
      (p.2 = p.1 - 1 ∨ sr = 0 ∨
        ((∀ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ p.2 + 3) ∧
          (∃ z ∈ it0 :: it1 :: b_tl2, z.1 ≤ 3))) →
      (p.2 = p.1 - 1 ∨ sr - k = 0 ∨
        ((∀ z ∈ b_next, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_next, z.1 ≤ 3))) := by
    intro p hp
    rcases hp with h1 | h2 | ⟨hdom, ⟨z3, hz3_in, hz3_le⟩⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by omega))
    · refine Or.inr (Or.inr ⟨fun z hz => ?_, ?_⟩)
      · have hm : z ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hz
        rw [hbn_ms] at hm
        rcases Multiset.mem_cons.mp hm with rfl | htl
        · have := hdom it0 (by simp); omega
        · exact hdom z (List.mem_cons_of_mem _ (Multiset.mem_coe.mp htl))
      · rcases List.mem_cons.mp hz3_in with rfl | htl
        · exfalso; omega
        · exact ⟨z3, Multiset.mem_coe.mp (by rw [hbn_ms]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr htl)), hz3_le⟩
  intro it hit p hp
  have hm : it ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hit
  rw [hbn_ms] at hm
  rcases Multiset.mem_cons.mp hm with rfl | htl
  · rcases List.mem_cons.mp hp with rfl | hpr
    · refine ⟨hyY, ?_⟩
      by_cases hky_eq : k = y - 1
      · exact Or.inl hky_eq
      · by_cases hksr_eq : k = sr
        · exact Or.inr (Or.inl (by omega))
        · have hk_mk : k = max_k := by dsimp only [max_k]; clear * - hk_def hky_eq hksr_eq; omega
          refine Or.inr (Or.inr ⟨fun z hz => ?_, ⟨it0', Multiset.mem_coe.mp (by rw [hbn_ms]; simp [it0']), ?_⟩⟩)
          · have hmz : z ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hz
            rw [hbn_ms] at hmz
            rcases Multiset.mem_cons.mp hmz with rfl | hzt
            · dsimp only [max_k] at hk_mk; split_ifs at hk_mk <;> omega
            · have hz0 := h0_dom z (Multiset.mem_coe.mp hzt)
              have hz1 := h1_dom z (Multiset.mem_coe.mp hzt)
              dsimp only [max_k] at hk_mk; split_ifs at hk_mk with hcond
              · rcases hcond with ⟨_, hlt⟩ | h12 <;> omega
              · omega
          · dsimp only [it0', max_k] at hk_mk ⊢; split_ifs at hk_mk <;> omega
    · have hold := hatt_inv it0 (by simp) p hpr
      exact ⟨hold.1, hlift_old p hold.2⟩
  · have hold := hatt_inv it (List.mem_cons_of_mem _ (Multiset.mem_coe.mp htl)) p hp
    exact ⟨hold.1, hlift_old p hold.2⟩


private lemma s5_attach_first_step_inv {M Y_top b₁ sr y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (hM3 : 3 ≤ M) (hy_bd : 2 ≤ y ∧ y ≤ Y_top) (hk1 : 1 ≤ k) (hksr : k ≤ sr)
    (hneed_b1 : y - 1 - k ≤ b₁) (hit1_eq2_sr : it1.1 = 2 → sr + 5 ≤ it0.1)
    (h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1)
    (hhd_le0 : ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it0.1)
    (hinv0 : it0.1 ≤ Y_top ∨ sr + 3 ≤ M + b₁)
    (hk_def : k = min sr (min (y - 1)
      (if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)))
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _)) :
    ∀ hne : b_next ≠ [],
      (b_next.head hne).1 ≤ Y_top ∨ (sr - k) + 3 ≤ M + (b₁ - (y - 1 - k)) := by
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  intro hne
  rcases hinv0 with hL | hR
  · exact Or.inl (le_trans (hhd_le0 hne) hL)
  · by_cases h0_leY : it0.1 ≤ Y_top
    · exact Or.inl (le_trans (hhd_le0 hne) h0_leY)
    · by_cases hk_sr : k = sr
      · right; clear * - hk_sr hM3; omega
      · by_cases hk_y : k = y - 1
        · right; clear * - hR hk_y hksr hk1; omega
        · have hk_mk : k = max_k := by dsimp only [max_k]; clear * - hk_def hk_sr hk_y; omega
          have h1_ne2 : it1.1 ≠ 2 := by
            intro h12; have := hit1_eq2_sr h12
            dsimp only [max_k] at hk_mk; rw [if_pos (Or.inr h12)] at hk_mk
            clear * - this hk_mk hk_sr hksr; omega
          by_cases h5lt : 5 ≤ it0.1 ∧ it1.1 < it0.1
          · have hk_v : k = it0.1 - 4 := by
              dsimp only [max_k] at hk_mk; rw [if_pos (Or.inl h5lt)] at hk_mk; exact hk_mk
            by_cases h6 : 6 ≤ it0.1
            · right; clear * - hR hk_v h6 h0_leY hy_bd hksr hneed_b1; omega
            · have h05 : it0.1 = 5 := by clear * - h5lt h6; omega
              by_cases hy4 : y = 4
              · left
                have hm : b_next.head hne ∈ (b_next : Multiset _) :=
                  Multiset.mem_coe.mpr (List.head_mem hne)
                rw [hbn_ms] at hm
                rcases Multiset.mem_cons.mp hm with heq | htl
                · rw [heq]; clear * - hk_v h05 hy4 hy_bd; omega
                · have := h1_dom _ (Multiset.mem_coe.mp htl)
                  clear * - this h5lt h05 hy4 hy_bd; omega
              · right; clear * - hR hk_v h05 hy4 h0_leY hy_bd hksr hneed_b1; omega
          · have hk_v : k = it0.1 - 3 := by
              dsimp only [max_k] at hk_mk; rw [if_neg (by tauto)] at hk_mk; exact hk_mk
            right; clear * - hR hk_v h0_leY hy_bd hksr hneed_b1 hk1; omega


private lemma s5_attach_first_step_deg2 {y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (h0_ge4 : 4 ≤ it0.1) (hbpw : List.Pairwise s5LexStage1 (it0 :: it1 :: b_tl2))
    (h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1)
    (hstop34 : ¬ (it0.1 = 3 ∨ (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
      ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2)))
    (hkmk : k ≤ if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _))
    (hdeg2_inv : ∀ it ∈ it0 :: it1 :: b_tl2, it.1 = 2 → attDF it.2 = 0 ∨
      ∃ p ∈ it.2, 2 * attDF it.2 ≤ ((it0 :: it1 :: b_tl2).map (fun z => attDF z.2)).sum + (p.1 - p.2)) :
    ∀ it ∈ b_next, it.1 = 2 → attDF it.2 = 0 ∨
      ∃ p ∈ it.2, 2 * attDF it.2 ≤ (b_next.map (fun z => attDF z.2)).sum + (p.1 - p.2) := by
  let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
  have hdf0' : attDF it0'.2 = (y - k) + attDF it0.2 := by simp [it0', attDF]
  have hdf_sum_next : (b_next.map (fun z => attDF z.2)).sum =
      ((it0 :: it1 :: b_tl2).map (fun z => attDF z.2)).sum + (y - k) := by
    have h1 : (b_next.map (fun z => attDF z.2) : Multiset ℕ) =
        attDF it0'.2 ::ₘ ((it1 :: b_tl2).map (fun z => attDF z.2) : Multiset ℕ) := by
      rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
    have h2 := congrArg Multiset.sum h1
    simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
    clear * - h2 hdf0'; omega
  intro it hit h2
  have hm : it ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hit
  rw [hbn_ms] at hm
  rcases Multiset.mem_cons.mp hm with rfl | htl
  · right
    refine ⟨(y, k), by simp, ?_⟩
    have hmk3 : ¬ ((5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2) := by
      intro hcond; rw [if_pos hcond] at hkmk; dsimp only at h2; omega
    have hmem_sum : ∀ z ∈ it1 :: b_tl2,
        attDF it0'.2 + attDF z.2 ≤ (b_next.map (fun w => attDF w.2)).sum := by
      intro z hz
      have hle : attDF z.2 ≤ ((it1 :: b_tl2).map (fun w => attDF w.2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨z, hz, rfl⟩)
      simp only [List.map_cons, List.sum_cons] at hle hdf_sum_next
      clear * - hle hdf_sum_next hdf0'; omega
    by_cases heq01 : it1.1 = it0.1
    · have hlex := (List.pairwise_cons.mp hbpw).1 it1 (by simp)
      have hle01 : attDF it0.2 ≤ attDF it1.2 := by dsimp only [s5LexStage1] at hlex; omega
      have hms := hmem_sum it1 (by simp)
      dsimp only [it0'] at hms hdf0' ⊢; clear * - hle01 hms hdf0'; omega
    · have h04 : it0.1 = 4 ∧ it1.1 ≤ 3 := by
        have := h0_dom it1 (by simp); clear * - hmk3 h0_ge4 heq01 this; omega
      by_cases h0z : attDF it0.2 = 0
      · dsimp only [it0'] at hdf0' ⊢; clear * - h0z hdf_sum_next hdf0'; omega
      · have hex_z : ∃ z ∈ it1 :: b_tl2, z.1 = 3 ∧ attDF it0.2 < attDF z.2 := by
          by_contra hno; push Not at hno
          exact hstop34 (Or.inr ⟨h04.1, h04.2, by omega, hno⟩)
        rcases hex_z with ⟨z, hz_in, _, hz_gt⟩
        have hms := hmem_sum z hz_in
        dsimp only [it0'] at hms hdf0' ⊢; clear * - hz_gt hms hdf0'; omega
  · rcases hdeg2_inv it (List.mem_cons_of_mem _ (Multiset.mem_coe.mp htl)) h2 with h0 | ⟨p, hp, hle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨p, hp, by clear * - hle hdf_sum_next; omega⟩

/-- Stage 1 (`b_cur`-based `attach_first`): drains `co` against `sr` by attaching `y = co.head`
    onto the current min-`dF` maximum `b_cur[0] ≥ 4` and re-sorting lexicographically. Preserves
    both the sharp op-size invariant and the monotonic Monster-3 `deg = 2` `dF` invariant. -/

private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private lemma s5InsertDesc_map_eq_takeWhile_dropWhile (item : ℕ × List (ℕ × ℕ))
    (L : List (ℕ × List (ℕ × ℕ))) :
    let nw : ℕ × ℕ := (item.1, attDF item.2)
    let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
    (s5InsertDesc item L).map (fun r => (r.1, attDF r.2)) =
      (L.map (fun r => (r.1, attDF r.2))).takeWhile pr ++ nw :: (L.map (fun r => (r.1, attDF r.2))).dropWhile pr := by
  intro nw pr
  induction L with
  | nil => simp [s5InsertDesc, nw]
  | cons hd tl ih =>
    simp only [s5InsertDesc, List.map_cons]
    by_cases h : item.1 > hd.1 ∨ (item.1 = hd.1 ∧ attDF item.2 ≤ attDF hd.2)
    · rw [if_pos h]
      have hpr : pr (hd.1, attDF hd.2) = false := by
        dsimp only [pr, nw]; rw [decide_eq_false_iff_not]; omega
      simp [hpr, nw]
    · rw [if_neg h]
      have hpr : pr (hd.1, attDF hd.2) = true := by
        dsimp only [pr, nw]; rw [decide_eq_true_eq]; omega
      simp only [List.map_cons, List.takeWhile_cons, List.dropWhile_cons, hpr, ite_true, List.cons_append]
      exact congrArg ((hd.1, attDF hd.2) :: ·) ih


private lemma s5_desc_branch_facts {d : ℕ} {m : Multiset ℕ} {L : List ℕ}
    (hm : Branch d m) (hL_ms : (L : Multiset ℕ) = m.filter (2 ≤ ·)) :
    L.length = (m.filter (2 ≤ ·)).card ∧
    (∀ x ∈ L, 2 ≤ x) ∧
    m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 ∧
    L.sum + m.count 1 = d ∧
    m.card = L.length + m.count 1 := by
  have hL_ge2 : ∀ x ∈ L, 2 ≤ x := fun x hx =>
    (Multiset.mem_filter.mp (by rw [← hL_ms]; exact Multiset.mem_coe.mpr hx)).2
  have hm_split : m = (L : Multiset ℕ) + Multiset.replicate (m.count 1) 1 := by
    rw [hL_ms]; apply Multiset.ext.mpr; intro k
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk2 : 2 ≤ k
      · simp [hk2, Ne.symm hk1]
      · simp [hk2, Ne.symm hk1]; intro hkm; have := hm.1 k hkm; omega
  have hsum := congrArg Multiset.sum hm_split
  rw [hm.2.1, Multiset.sum_add, Multiset.sum_coe, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
  have hcard := congrArg Multiset.card hm_split
  rw [Multiset.card_add, Multiset.coe_card, Multiset.card_replicate] at hcard
  exact ⟨by have := congrArg Multiset.card hL_ms; simpa using this, hL_ge2, hm_split, hsum.symm, hcard⟩



private def stage1Step4 (acc : List (ℕ × ℕ) × ℕ × ℕ × ℕ) (y : ℕ) : List (ℕ × ℕ) × ℕ × ℕ × ℕ :=
  if acc.2.2.1 > 0 then (acc.1, acc.2.1, acc.2.2.1 + 1, acc.2.2.2)
  else if acc.2.1 = 0 then (acc.1, 0, 1, acc.2.2.2)
  else match acc.1 with
    | u :: v :: tl =>
      if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
        (acc.1, acc.2.1, 1, acc.2.2.2)
      else
        let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
        let k := min acc.2.1 (min (y - 1) mk)
        let nw := (u.1 - (k + 1), u.2 + (y - k))
        let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
        ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0, max acc.2.2.2 (y - k))
    | _ => (acc.1, acc.2.1, 1, acc.2.2.2)



private lemma stage1Step4_foldl_stopped (L : List ℕ) (b : List (ℕ × ℕ)) (sr r m : ℕ) (hr : 0 < r) :
    L.foldl stage1Step4 (b, sr, r, m) = (b, sr, r + L.length, m) := by
  induction L generalizing r with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, stage1Step4, show r > 0 by omega, if_pos, List.length_cons]
    rw [ih (r + 1) (by omega)]; congr 1; congr 1; congr 1; omega



private lemma s5_attach_first_step_rich {M Y_top b₁ sr y k : ℕ}
    {it0 it1 : ℕ × List (ℕ × ℕ)} {b_tl2 b_next : List (ℕ × List (ℕ × ℕ))}
    (h0_ge4 : 4 ≤ it0.1) (h1_ge2 : 2 ≤ it1.1) (hy_bd : 2 ≤ y ∧ y ≤ Y_top) (hk1 : 1 ≤ k) (hksr : k ≤ sr) (hky : k ≤ y - 1)
    (hneed_b1 : y - 1 - k ≤ b₁)
    (hbpw : List.Pairwise s5LexStage1 (it0 :: it1 :: b_tl2))
    (h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1)
    (hstop34 : ¬ (it0.1 = 3 ∨ (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
      ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2)))
    (hk_def : k = min sr (min (y - 1)
      (if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3)))
    (_hbn_pw : List.Pairwise s5LexStage1 b_next)
    (hbn_ms : (b_next : Multiset _) = (it0.1 - (k + 1), (y, k) :: it0.2) ::ₘ ((it1 :: b_tl2) : Multiset _))
    (hgap : ∀ it ∈ it0 :: it1 :: b_tl2, ∀ z ∈ it0 :: it1 :: b_tl2, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1)
    (htail1 : 0 < sr → ∀ it ∈ it0 :: it1 :: b_tl2, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
      (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1))
    (hb_gap : ∀ it ∈ it0 :: it1 :: b_tl2, it.2 ≠ [] → it0.1 ≤ it.1 + Y_top)
    (hb_d2 : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ it0 :: it1 :: b_tl2, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ it0 :: it1 :: b_tl2, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1)
    (hb_d2_le2 : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      ∀ z ∈ it0 :: it1 :: b_tl2, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ it0 :: it1 :: b_tl2, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2)
    (hb_d2t : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ it0 :: it1 :: b_tl2, z.1 = 2 → z.2 ≠ [] → it0.1 = 2 + Y_top → attDF z.2 ≤ attDF it0.2 + 1)
    (h5_d2b : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) → 5 ≤ it0.1 →
      3 + sr + 2 * ((it0 :: it1 :: b_tl2).filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + b₁)
    (hu_bud : (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      3 + sr + ((it0 :: it1 :: b_tl2).map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + b₁) :
    (∀ it ∈ b_next, ∀ z ∈ b_next, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1) ∧
    (0 < sr - k → ∀ it ∈ b_next, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
      (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1)) ∧
    (∀ it ∈ b_next, it.2 ≠ [] → ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it.1 + Y_top) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ b_next, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      ∀ z ∈ b_next, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      ∀ z ∈ b_next, z.1 = 2 → z.2 ≠ [] → ∀ hne : b_next ≠ [], (b_next.head hne).1 = 2 + Y_top →
        attDF z.2 ≤ attDF (b_next.head hne).2 + 1) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) → ∀ hne : b_next ≠ [], 5 ≤ (b_next.head hne).1 →
      3 + (sr - k) + 2 * (b_next.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + (b₁ - (y - 1 - k))) ∧
    ((∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
      3 + (sr - k) + (b_next.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + (b₁ - (y - 1 - k))) := by
  let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
  let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
  have hkmk : k ≤ max_k := by dsimp only [max_k]; clear * - hk_def; omega
  have hdf0' : attDF it0'.2 = (y - k) + attDF it0.2 := by simp [it0', attDF]
  have hmem_bn : ∀ z, z ∈ b_next ↔ z = it0' ∨ z ∈ it1 :: b_tl2 := fun z => by
    rw [← Multiset.mem_coe, hbn_ms, Multiset.mem_cons, Multiset.mem_coe]
  have hhd_le0 : ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it0.1 := fun hne => by
    rcases (hmem_bn _).mp (List.head_mem hne) with heq | htl
    · rw [heq]; dsimp only [it0']; omega
    · exact h0_dom _ htl
  have hprev_bd : ∀ B : ℕ, (∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ B) →
      (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 ≤ B) ∧ y - k ≤ B := fun B hB => by
    have hit0' := hB it0' ((hmem_bn _).mpr (Or.inl rfl))
    refine ⟨fun it hit p hp => ?_, hit0' (y, k) (by simp [it0'])⟩
    rcases List.mem_cons.mp hit with rfl | htl
    · exact hit0' p (List.mem_cons_of_mem _ hp)
    · exact hB it ((hmem_bn _).mpr (Or.inr htl)) p hp
  have hprev_eq1 : (∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
      (∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1) ∧ y - k = 1 := fun h1 => by
    have hit0' := h1 it0' ((hmem_bn _).mpr (Or.inl rfl))
    refine ⟨fun it hit p hp => ?_, hit0' (y, k) (by simp [it0'])⟩
    rcases List.mem_cons.mp hit with rfl | htl
    · exact hit0' p (List.mem_cons_of_mem _ hp)
    · exact h1 it ((hmem_bn _).mpr (Or.inr htl)) p hp
  have hdom_it0_drop : it0'.1 = 2 → ∃ w ∈ it1 :: b_tl2, 3 ≤ w.1 ∧ attDF it0.2 ≤ attDF w.2 := fun h2 => by
    have hmk3 : ¬ ((5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2) := by
      intro hc; dsimp only [max_k] at hkmk; rw [if_pos hc] at hkmk; dsimp only [it0'] at h2; clear * - hkmk h2 h0_ge4; omega
    by_cases heq : it1.1 = it0.1
    · have hlex := (List.pairwise_cons.mp hbpw).1 it1 (by simp)
      exact ⟨it1, by simp, by clear * - heq h0_ge4; omega, by dsimp only [s5LexStage1] at hlex; clear * - hlex heq; omega⟩
    · have h04 : it0.1 = 4 ∧ it1.1 ≤ 3 := by
        have := h0_dom it1 (by simp); clear * - hmk3 h0_ge4 heq this; omega
      have h1_ge3 : 3 ≤ it1.1 := by
        by_contra hlt; exact hmk3 (Or.inr (by clear * - h1_ge2 hlt; omega))
      by_cases h0z : attDF it0.2 = 0
      · exact ⟨it1, by simp, h1_ge3, by clear * - h0z; omega⟩
      · have hex : ∃ w ∈ it1 :: b_tl2, w.1 = 3 ∧ attDF it0.2 < attDF w.2 := by
          by_contra hno; push Not at hno; exact hstop34 (Or.inr ⟨h04.1, h04.2, by clear * - h0z; omega, hno⟩)
        rcases hex with ⟨w, hw_in, hw3, hwgt⟩
        exact ⟨w, hw_in, by clear * - hw3; omega, by clear * - hwgt; omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. hgap
    intro it hit z hz hle
    rcases (hmem_bn it).mp hit with rfl | hit_tl <;> rcases (hmem_bn z).mp hz with rfl | hz_tl
    · exfalso; clear * - hle hy_bd; omega
    · have hz0 := h0_dom z hz_tl
      have hzeq : z.1 = it0.1 ∧ y = Y_top ∧ k = y - 1 := by
        dsimp only [it0'] at hle; clear * - hle hz0 hy_bd hky hk1; omega
      have hlex := (List.pairwise_cons.mp hbpw).1 z hz_tl
      have hle_df : attDF it0.2 ≤ attDF z.2 := by dsimp only [s5LexStage1] at hlex; clear * - hlex hzeq; omega
      clear * - hdf0' hzeq hle_df; omega
    · have h1 := hgap it (List.mem_cons_of_mem _ hit_tl) it0 (by simp)
        (by dsimp only [it0'] at hle; clear * - hle; omega)
      clear * - h1 hdf0'; omega
    · exact hgap it (List.mem_cons_of_mem _ hit_tl) z (List.mem_cons_of_mem _ hz_tl) hle
  · -- 2. htail1
    intro hsr_pos' it hit
    have hsr_pos : 0 < sr := by clear * - hsr_pos' hksr; omega
    rcases (hmem_bn it).mp hit with rfl | hit_tl
    · have hit0_1 : ∀ q ∈ it0.2, q.1 - q.2 = 1 := (htail1 hsr_pos it0 (by simp)).1 h0_ge4
      refine ⟨fun h4 p hp => ?_, fun p rest hcons q hq => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hpr
        · have hk_eq_y : k = y - 1 := by
            by_contra hne
            have hk_mk : k = max_k := by dsimp only [max_k]; clear * - hk_def hne hsr_pos'; omega
            dsimp only [it0', max_k] at h4 hk_mk; split_ifs at hk_mk <;> omega
          clear * - hk_eq_y hy_bd; omega
        · exact hit0_1 p hpr
      · simp only [it0', List.cons.injEq] at hcons; rw [← hcons.2] at hq; exact hit0_1 q hq
    · exact htail1 hsr_pos it (List.mem_cons_of_mem _ hit_tl)
  · -- 3. hb_gap
    intro it hit hne_ops hne_bn
    have hhd := hhd_le0 hne_bn
    rcases (hmem_bn it).mp hit with rfl | hit_tl
    · dsimp only [it0']; clear * - hhd hky hy_bd hk1 h0_ge4; omega
    · exact le_trans hhd (hb_gap it (List.mem_cons_of_mem _ hit_tl) hne_ops)
  · -- 4. hb_d2
    intro h1 z hz hz2
    rcases hprev_eq1 h1 with ⟨h1_prev, hyk1⟩
    rcases (hmem_bn z).mp hz with rfl | hz_tl
    · rcases hdom_it0_drop hz2 with ⟨w, hw_in, hw3, hwle⟩
      exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hw_in), hw3, by clear * - hdf0' hyk1 hwle; omega⟩
    · rcases hb_d2 h1_prev z (List.mem_cons_of_mem _ hz_tl) hz2 with h0 | ⟨w, hw_in, hw3, hwle⟩
      · exact Or.inl h0
      · rcases List.mem_cons.mp hw_in with rfl | hwtl
        · by_cases h0'3 : 3 ≤ it0'.1
          · exact Or.inr ⟨it0', (hmem_bn _).mpr (Or.inl rfl), h0'3, by clear * - hwle hdf0'; omega⟩
          · have h0'2 : it0'.1 = 2 := by
              dsimp only [it0', max_k] at hkmk h0'3 ⊢; split_ifs at hkmk <;> omega
            rcases hdom_it0_drop h0'2 with ⟨u, hu_in, hu3, hule⟩
            exact Or.inr ⟨u, (hmem_bn u).mpr (Or.inr hu_in), hu3, by clear * - hwle hule; omega⟩
        · exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hwtl), hw3, hwle⟩
  · -- 5. hb_d2_le2
    intro h2 z hz hz2
    rcases hprev_bd 2 h2 with ⟨h2_prev, hyk2⟩
    rcases (hmem_bn z).mp hz with rfl | hz_tl
    · rcases hdom_it0_drop hz2 with ⟨w, hw_in, hw3, hwle⟩
      exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hw_in), hw3, by clear * - hdf0' hyk2 hwle; omega⟩
    · rcases hb_d2_le2 h2_prev z (List.mem_cons_of_mem _ hz_tl) hz2 with h0 | ⟨w, hw_in, hw3, hwle⟩
      · exact Or.inl h0
      · rcases List.mem_cons.mp hw_in with rfl | hwtl
        · by_cases h0'3 : 3 ≤ it0'.1
          · exact Or.inr ⟨it0', (hmem_bn _).mpr (Or.inl rfl), h0'3, by clear * - hwle hdf0'; omega⟩
          · have h0'2 : it0'.1 = 2 := by
              dsimp only [it0', max_k] at hkmk h0'3 ⊢; split_ifs at hkmk <;> omega
            rcases hdom_it0_drop h0'2 with ⟨u, hu_in, hu3, hule⟩
            exact Or.inr ⟨u, (hmem_bn u).mpr (Or.inr hu_in), hu3, by clear * - hwle hule; omega⟩
        · exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hwtl), hw3, hwle⟩
  · -- 6. hb_d2t
    intro h1 z hz hz2 hzne hne_bn hhd_eq
    rcases hprev_eq1 h1 with ⟨h1_prev, hyk1⟩
    have hit0_eq : it0.1 = 2 + Y_top := by
      have h1' := hhd_le0 hne_bn
      rcases (hmem_bn z).mp hz with rfl | hz_tl
      · dsimp only [it0'] at hz2; clear * - h1' hhd_eq hz2 hky hy_bd hk1; omega
      · have := hb_gap z (List.mem_cons_of_mem _ hz_tl) hzne; clear * - h1' hhd_eq hz2 this; omega
    have hhd_in_tl : b_next.head hne_bn ∈ it1 :: b_tl2 := by
      rcases (hmem_bn _).mp (List.head_mem hne_bn) with heq | htl
      · exfalso; rw [heq] at hhd_eq; dsimp only [it0'] at hhd_eq; clear * - hhd_eq hit0_eq hk1; omega
      · exact htl
    have hhd_df_ge : attDF it0.2 ≤ attDF (b_next.head hne_bn).2 := by
      have hlex := (List.pairwise_cons.mp hbpw).1 (b_next.head hne_bn) hhd_in_tl
      dsimp only [s5LexStage1] at hlex; clear * - hlex hhd_eq hit0_eq; omega
    rcases (hmem_bn z).mp hz with rfl | hz_tl
    · clear * - hdf0' hyk1 hhd_df_ge; omega
    · have := hb_d2t h1_prev z (List.mem_cons_of_mem _ hz_tl) hz2 hzne hit0_eq
      clear * - this hhd_df_ge; omega
  · -- 7. h5_d2b
    intro h1 hne_bn hhd5
    rcases hprev_eq1 h1 with ⟨h1_prev, hyk1⟩
    have h0_ge5 : 5 ≤ it0.1 := le_trans hhd5 (hhd_le0 hne_bn)
    have hprev := h5_d2b h1_prev h0_ge5
    have hb1_eq : b₁ - (y - 1 - k) = b₁ := by clear * - hyk1 hy_bd; omega
    have hflt_eq : (b_next.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length =
        ((it0 :: it1 :: b_tl2).filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length +
          (if it0'.1 = 2 then 1 else 0) := by
      have h1' := congrArg (fun m : Multiset (ℕ × List (ℕ × ℕ)) =>
        (m.filter (fun z => z.1 = 2 ∧ z.2 ≠ [])).card) hbn_ms
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card] at h1'
      have h0ne2 : ¬ (it0.1 = 2 ∧ it0.2 ≠ []) := fun h => by clear * - h h0_ge5; omega
      have h0'ne : it0'.2 ≠ [] := by simp [it0']
      rw [List.filter_cons, if_neg (by simpa using h0ne2)]
      by_cases h2 : it0'.1 = 2
      · rw [if_pos (by dsimp only [it0'] at h2 ⊢; simp [h2]), Multiset.card_add, Multiset.card_singleton, Multiset.coe_card] at h1'
        rw [if_pos h2]; clear * - h1'; omega
      · rw [if_neg (by dsimp only [it0'] at h2 ⊢; simp [h2]), Multiset.card_add, Multiset.card_zero, zero_add, Multiset.coe_card] at h1'
        rw [if_neg h2]; clear * - h1'; omega
    rw [hb1_eq, hflt_eq]
    by_cases h2 : it0'.1 = 2
    · rw [if_pos h2]; have hk2 : 2 ≤ k := by dsimp only [it0'] at h2; clear * - h2 h0_ge5; omega
      clear * - hprev hk2 hksr; omega
    · rw [if_neg h2]; clear * - hprev hksr; omega
  · -- 8. hu_bud
    intro h2
    rcases hprev_bd 2 h2 with ⟨h2_prev, hyk2⟩
    have hprev := hu_bud h2_prev
    have hu_eq : (b_next.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum =
        ((it0 :: it1 :: b_tl2).map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum +
          (if y - k = 1 then 1 else 0) := by
      have h1' := congrArg (fun m : Multiset (ℕ × List (ℕ × ℕ)) =>
        (m.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum) hbn_ms
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe,
        List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true_eq] at h1' ⊢
      split_ifs at h1' ⊢ <;> (try simp only [List.length_cons] at h1' ⊢) <;> (clear * - h1'; omega)
    rw [hu_eq]
    by_cases h1 : y - k = 1
    · rw [if_pos h1]; clear * - hprev h1 hy_bd hk1 hksr; omega
    · rw [if_neg h1]; have hyk_eq2 : y - k = 2 := by clear * - h1 hyk2 hky hy_bd; omega
      clear * - hprev hyk_eq2 hy_bd hk1 hksr hneed_b1; omega

/-- Rich Stage-1 loop (`s5_attach_first_loop_rich`): identical execution to `s5_attach_first_loop`,
    additionally preserving `hgap`, `htail1`, `hb_gap`, `hb_d2`, `hb_d2_le2`, `hb_d2t`, `h5_d2b`,
    and `hu_bud` for unified dispatch into `Fam1`, `F3-B`, `F3-A`, `Origin B`, and `Origin C`. -/

private lemma s5_attach_first_loop_rich4 :
    ∀ (n : ℕ) {M c₁ Y_top c_in_sum : ℕ}
      (b_cur : List (ℕ × List (ℕ × ℕ))) (co : List ℕ) (b₁ sr m : ℕ),
      co.length = n → 3 ≤ M → 1 ≤ c₁ →
      b_cur.length = M →
      List.Pairwise s5LexStage1 b_cur →
      (∀ it ∈ b_cur, 2 ≤ it.1 ∧ attValid it.2) →
      (∀ hne : b_cur ≠ [], 3 ≤ (b_cur.head hne).1) →
      List.Pairwise (· ≥ ·) co →
      (∀ y ∈ co, 2 ≤ y ∧ y ≤ Y_top) →
      M * Y_top ≤ c_in_sum →
      (b_cur.map Prod.fst).sum = (2 * M + 1) + sr + co.length + c₁ →
      (b_cur.map Prod.fst).sum + b₁ = c_in_sum + co.sum + c₁ →
      (∀ hne : b_cur ≠ [], (b_cur.head hne).1 ≤ Y_top ∨ sr + 3 ≤ M + b₁) →
      sr + 3 ≤ M + co.length + c₁ →
      (Y_top ≤ 3 → sr + 3 ≤ M + b₁) →
      (∀ it ∈ b_cur, ∀ p ∈ it.2,
        p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr = 0 ∨
          ((∀ z ∈ b_cur, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_cur, z.1 ≤ 3)))) →
      (∀ it ∈ b_cur, it.1 = 2 → attDF it.2 = 0 ∨
        ∃ p ∈ it.2, 2 * attDF it.2 ≤ (b_cur.map (fun z => attDF z.2)).sum + (p.1 - p.2)) →
      (∀ it ∈ b_cur, ∀ z ∈ b_cur, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1) →
      (0 < sr → ∀ it ∈ b_cur, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
        (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1)) →
      (∀ it ∈ b_cur, it.2 ≠ [] → ∀ hne : b_cur ≠ [], (b_cur.head hne).1 ≤ it.1 + Y_top) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) →
        ∀ z ∈ b_cur, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
        ∀ z ∈ b_cur, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) →
        ∀ z ∈ b_cur, z.1 = 2 → z.2 ≠ [] → ∀ hne : b_cur ≠ [], (b_cur.head hne).1 = 2 + Y_top →
          attDF z.2 ≤ attDF (b_cur.head hne).2 + 1) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) → ∀ hne : b_cur ≠ [], 5 ≤ (b_cur.head hne).1 →
        3 + sr + 2 * (b_cur.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + b₁) →
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
        3 + sr + (b_cur.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + b₁) →
      (∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 ≤ m) →
      (m = 0 ∨ ∃ it ∈ b_cur, ∃ p ∈ it.2, p.1 - p.2 = m) →
      ∃ (b_fin : List (ℕ × List (ℕ × ℕ))) (co_fin : List ℕ) (b₁_fin sr_fin m_fin : ℕ),
        b_fin.length = M ∧
        List.Pairwise s5LexStage1 b_fin ∧
        (∀ it ∈ b_fin, 2 ≤ it.1 ∧ attValid it.2) ∧
        (∀ hne : b_fin ≠ [], 3 ≤ (b_fin.head hne).1) ∧
        List.Pairwise (· ≥ ·) co_fin ∧
        (∀ y ∈ co_fin, 2 ≤ y ∧ y ≤ Y_top) ∧
        (b_fin.map Prod.fst).sum = (2 * M + 1) + sr_fin + co_fin.length + c₁ ∧
        (b_fin.map Prod.fst).sum + b₁_fin = c_in_sum + co_fin.sum + c₁ ∧
        (b_fin.map (fun it => it.1 + attB it.2) : Multiset ℕ) =
          (b_cur.map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
        b₁_fin + (b_fin.map (fun it => attB1 it.2)).sum =
          b₁ + (b_cur.map (fun it => attB1 it.2)).sum ∧
        sr_fin + (b_fin.map (fun it => attS it.2)).sum =
          sr + (b_cur.map (fun it => attS it.2)).sum ∧
        (co_fin : Multiset ℕ) + (b_fin.map (fun it => attC it.2)).sum =
          (co : Multiset ℕ) + (b_cur.map (fun it => attC it.2)).sum ∧
        (∀ hne : b_fin ≠ [], (b_fin.head hne).1 ≤ Y_top ∨ sr_fin + 3 ≤ M + b₁_fin) ∧
        sr_fin + 3 ≤ M + co_fin.length + c₁ ∧
        (Y_top ≤ 3 → sr_fin + 3 ≤ M + b₁_fin) ∧
        (∀ it ∈ b_fin, ∀ p ∈ it.2,
          p.1 ≤ Y_top ∧ (p.2 = p.1 - 1 ∨ sr_fin = 0 ∨
            ((∀ z ∈ b_fin, z.1 ≤ p.2 + 3) ∧ (∃ z ∈ b_fin, z.1 ≤ 3)))) ∧
        (∀ it ∈ b_fin, it.1 = 2 → attDF it.2 = 0 ∨
          ∃ p ∈ it.2, 2 * attDF it.2 ≤ (b_fin.map (fun z => attDF z.2)).sum + (p.1 - p.2)) ∧
        (∀ it ∈ b_fin, ∀ z ∈ b_fin, it.1 + Y_top ≤ z.1 → attDF it.2 ≤ attDF z.2 + 1) ∧
        (0 < sr_fin → ∀ it ∈ b_fin, (4 ≤ it.1 → ∀ p ∈ it.2, p.1 - p.2 = 1) ∧
          (∀ p rest, it.2 = p :: rest → ∀ q ∈ rest, q.1 - q.2 = 1)) ∧
        (∀ it ∈ b_fin, it.2 ≠ [] → ∀ hne : b_fin ≠ [], (b_fin.head hne).1 ≤ it.1 + Y_top) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) →
          ∀ z ∈ b_fin, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_fin, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
          ∀ z ∈ b_fin, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_fin, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 2) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) →
          ∀ z ∈ b_fin, z.1 = 2 → z.2 ≠ [] → ∀ hne : b_fin ≠ [], (b_fin.head hne).1 = 2 + Y_top →
            attDF z.2 ≤ attDF (b_fin.head hne).2 + 1) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) → ∀ hne : b_fin ≠ [], 5 ≤ (b_fin.head hne).1 →
          3 + sr_fin + 2 * (b_fin.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length ≤ M + b₁_fin) ∧
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ 2) →
          3 + sr_fin + (b_fin.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ≤ M + b₁_fin) ∧
        (∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ m_fin) ∧
        (m_fin = 0 ∨ ∃ it ∈ b_fin, ∃ p ∈ it.2, p.1 - p.2 = m_fin) ∧
        (1 ≤ b₁ → 1 ≤ b₁_fin) ∧
        co.foldl stage1Step4 (b_cur.map (fun r => (r.1, attDF r.2)), sr, 0, m) =
          (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length, m_fin) := by
  intro n; induction n with
  | zero =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr m hlen _ _ hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hgap htail1 hb_gap hb_d2 hb_d2_le2 hb_d2t h5_d2b hu_bud hm_le hm_ex
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    exact ⟨b_cur, [], b₁, sr, m, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv,
      hgap, htail1, hb_gap, hb_d2, hb_d2_le2, hb_d2t, h5_d2b, hu_bud, hm_le, hm_ex, id, rfl⟩
  | succ n ih =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr m hlen hM3 hc1 hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hgap htail1 hb_gap hb_d2 hb_d2_le2 hb_d2t h5_d2b hu_bud hm_le hm_ex
    cases co with
    | nil => simp at hlen
    | cons y co_tl =>
      by_cases hsr0 : sr = 0
      · subst hsr0
        have hfold : (y :: co_tl).foldl stage1Step4 (b_cur.map (fun r => (r.1, attDF r.2)), 0, 0, m) =
            (b_cur.map (fun r => (r.1, attDF r.2)), 0, (y :: co_tl).length, m) := by
          simp only [List.foldl_cons, stage1Step4, Nat.not_lt_zero, ite_false, ite_true]
          rw [stage1Step4_foldl_stopped co_tl _ 0 1 m (Nat.zero_lt_one)]; simp [Nat.add_comm]
        exact ⟨b_cur, y :: co_tl, b₁, 0, m, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
          hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv,
          hgap, htail1, hb_gap, hb_d2, hb_d2_le2, hb_d2t, h5_d2b, hu_bud, hm_le, hm_ex, id, hfold⟩
      · cases b_cur with
        | nil => simp at hb_len; omega
        | cons it0 b_tl =>
          cases b_tl with
          | nil => simp at hb_len; omega
          | cons it1 b_tl2 =>
            have h0_ge3 : 3 ≤ it0.1 := hb0 (by simp)
            have hall_iff : ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).all
                (fun z => decide (z.1 = 3 → z.2 ≤ attDF it0.2)) = true ↔
                ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2 := by
              rw [List.all_eq_true]; constructor
              · intro h z hz h3; exact of_decide_eq_true (h (z.1, attDF z.2) (List.mem_map_of_mem hz)) h3
              · intro h w hw; rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
                exact decide_eq_true (h z hz)
            by_cases hstop34 : it0.1 = 3 ∨
                (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
                  ∀ z ∈ it1 :: b_tl2, z.1 = 3 → attDF z.2 ≤ attDF it0.2)
            · have hstop_b : it0.1 = 3 ∨
                  (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
                    ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).all
                      (fun z => decide (z.1 = 3 → z.2 ≤ attDF it0.2)) = true) := by
                rcases hstop34 with h3 | ⟨h4, h13, hpos, hdom⟩
                · exact Or.inl h3
                · exact Or.inr ⟨h4, h13, hpos, hall_iff.mpr hdom⟩
              have hfold : (y :: co_tl).foldl stage1Step4 (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0, m) =
                  (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, (y :: co_tl).length, m) := by
                simp only [List.foldl_cons, stage1Step4, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_pos (by simpa only [List.map_cons] using hstop_b)]
                rw [stage1Step4_foldl_stopped co_tl _ sr 1 m (Nat.zero_lt_one)]
                simp [Nat.add_comm]
              exact ⟨it0 :: it1 :: b_tl2, y :: co_tl, b₁, sr, m, hb_len, hbpw, hb_all, hb0,
                hcopw, hco_bd, hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv,
                hgap, htail1, hb_gap, hb_d2, hb_d2_le2, hb_d2t, h5_d2b, hu_bud, hm_le, hm_ex, id, hfold⟩
            · have hstop_nb : ¬ (it0.1 = 3 ∨
                  (it0.1 = 4 ∧ it1.1 ≤ 3 ∧ 0 < attDF it0.2 ∧
                    ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).all
                      (fun z => decide (z.1 = 3 → z.2 ≤ attDF it0.2)) = true)) := by
                intro h; apply hstop34
                rcases h with h3 | ⟨h4, h13, hpos, hdom⟩
                · exact Or.inl h3
                · exact Or.inr ⟨h4, h13, hpos, hall_iff.mp hdom⟩
              have h0_ge4 : 4 ≤ it0.1 := by have : it0.1 ≠ 3 := fun h => hstop34 (Or.inl h); omega
              have hpw_tl : List.Pairwise s5LexStage1 (it1 :: b_tl2) := (List.pairwise_cons.mp hbpw).2
              have h0_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it0.1 := fun z hz => by
                have := (List.pairwise_cons.mp hbpw).1 z hz; dsimp only [s5LexStage1] at this; omega
              have h1_dom : ∀ z ∈ it1 :: b_tl2, z.1 ≤ it1.1 := fun z hz => by
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact le_rfl
                · have := (List.pairwise_cons.mp hpw_tl).1 z hzr; dsimp only [s5LexStage1] at this; omega
              have hy_bd : 2 ≤ y ∧ y ≤ Y_top := hco_bd y (by simp)
              have hco_tl_bd : ∀ z ∈ co_tl, 2 ≤ z ∧ z ≤ Y_top := fun z hz => hco_bd z (by simp [hz])
              have hco_tl_sum : 2 * co_tl.length ≤ co_tl.sum := by
                have haux : ∀ L : List ℕ, (∀ z ∈ L, 2 ≤ z) → 2 * L.length ≤ L.sum := by
                  intro L; induction L with | nil => intro _; simp | cons a r ihr =>
                    intro ha; simp only [List.length_cons, List.sum_cons]
                    have := ha a (by simp); have := ihr (fun z hz => ha z (by simp [hz])); omega
                exact haux co_tl (fun z hz => (hco_tl_bd z hz).1)
              rcases s5_stage1_stop4_props hM3 hc1 hb_len hbpw hb_all h0_ge4 y co_tl b₁ sr
                hy_bd hco_tl_sum hcin (by simpa using hsum1) (by simpa using hsum2)
                (hinv (by simp)) (by clear * - hsr0; omega) with ⟨hit1_eq2_sr, _, hk1, hneed_b1, hlt_b1⟩
              let max_k := if (5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2 then it0.1 - 4 else it0.1 - 3
              let k := min sr (min (y - 1) max_k)
              have hky : k ≤ y - 1 := by dsimp only [k]; omega
              have hksr : k ≤ sr := by dsimp only [k]; omega
              have hkmk : k ≤ max_k := by dsimp only [k]; omega
              let it0' : ℕ × List (ℕ × ℕ) := (it0.1 - (k + 1), (y, k) :: it0.2)
              let b_next := s5InsertDesc it0' (it1 :: b_tl2)
              rcases s5InsertDesc_props it0' (it1 :: b_tl2) hpw_tl with ⟨hbn_len, hbn_ms, hbn_pw⟩
              change b_next.length = _ at hbn_len
              have hit0'_ge2 : 2 ≤ it0'.1 := by
                dsimp only [it0', max_k] at hkmk ⊢; split_ifs at hkmk <;> omega
              have hit0'_att : attValid it0'.2 := fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hqr
                · exact ⟨hk1, hky⟩
                · exact (hb_all it0 (by simp)).2 q hqr
              have hmem_bn : ∀ z, z ∈ b_next ↔ z = it0' ∨ z ∈ it1 :: b_tl2 := fun z => by
                rw [← Multiset.mem_coe, hbn_ms, Multiset.mem_cons, Multiset.mem_coe]
              have hbn_all : ∀ it ∈ b_next, 2 ≤ it.1 ∧ attValid it.2 := fun it hit => by
                rcases (hmem_bn it).mp hit with rfl | htl
                · exact ⟨hit0'_ge2, hit0'_att⟩
                · exact hb_all it (by simp [htl])
              have hbn_head : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).1 := fun hne => by
                have hmem1 : it1 ∈ b_next := (hmem_bn it1).mpr (Or.inr (by simp))
                have hmem0 : it0' ∈ b_next := (hmem_bn it0').mpr (Or.inl rfl)
                have hhd_ge : ∀ z ∈ b_next, (b_next.head hne).1 ≥ z.1 := fun z hz => by
                  rcases list_head_rel_of_pairwise hbn_pw hne hz with rfl | hrel
                  · exact le_rfl
                  · dsimp only [s5LexStage1, b_next] at hrel ⊢; rcases hrel with hgt | ⟨heq, _⟩ <;> omega
                by_cases h13 : 3 ≤ it1.1
                · have := hhd_ge it1 hmem1; omega
                · have h12 : it1.1 = 2 := by have := (hb_all it1 (by simp)).1; omega
                  have := hhd_ge it0' hmem0
                  dsimp only [max_k] at hkmk; rw [if_pos (Or.inr h12)] at hkmk
                  dsimp only [it0'] at this; omega
              have hsum_map : (b_next.map Prod.fst).sum + (k + 1) =
                  ((it0 :: it1 :: b_tl2).map Prod.fst).sum := by
                have h1 : (b_next.map Prod.fst : Multiset ℕ) =
                    it0'.1 ::ₘ ((it1 :: b_tl2).map Prod.fst : Multiset ℕ) := by
                  rw [← Multiset.map_coe, hbn_ms, Multiset.map_cons, Multiset.map_coe]
                have h2 := congrArg Multiset.sum h1
                simp only [Multiset.sum_coe, Multiset.sum_cons, List.map_cons, List.sum_cons] at h2 ⊢
                dsimp only [it0'] at h2 hit0'_ge2; omega
              have hsum1' : (b_next.map Prod.fst).sum = (2 * M + 1) + (sr - k) + co_tl.length + c₁ := by
                simp only [List.length_cons] at hsum1; clear * - hsum1 hsum_map hksr hk1; omega
              have hsum2' : (b_next.map Prod.fst).sum + (b₁ - (y - 1 - k)) = c_in_sum + co_tl.sum + c₁ := by
                simp only [List.sum_cons] at hsum2; clear * - hsum2 hsum_map hky hk1 hneed_b1; omega
              have hhd_le0 : ∀ hne : b_next ≠ [], (b_next.head hne).1 ≤ it0.1 := fun hne => by
                have hm : b_next.head hne ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr (List.head_mem hne)
                rw [hbn_ms] at hm; rcases Multiset.mem_cons.mp hm with heq | htl
                · rw [heq]; dsimp only [it0']; omega
                · exact h0_dom _ (Multiset.mem_coe.mp htl)
              have hinv' := s5_attach_first_step_inv hM3 hy_bd hk1 hksr hneed_b1 hit1_eq2_sr
                h1_dom hhd_le0 (hinv (by simp)) rfl hbn_ms
              have hsrc' : (sr - k) + 3 ≤ M + co_tl.length + c₁ := by
                simp only [List.length_cons] at hsrc; clear * - hsrc hk1 hksr; omega
              have hY3' : Y_top ≤ 3 → (sr - k) + 3 ≤ M + (b₁ - (y - 1 - k)) := fun hY3le => by
                have h0 := hY3 hY3le; clear * - h0 hY3le hy_bd hk1 hksr hky hneed_b1; omega
              have hatt_inv' := s5_attach_first_step_att h0_ge4 hy_bd.2 h0_dom h1_dom rfl hbn_ms hatt_inv
              have hdeg2_inv' := s5_attach_first_step_deg2 h0_ge4 hbpw h0_dom hstop34 hkmk hbn_ms hdeg2_inv
              rcases s5_attach_first_step_rich h0_ge4 (hb_all it1 (by simp)).1 hy_bd hk1 hksr hky hneed_b1 hbpw h0_dom hstop34 rfl
                  hbn_pw hbn_ms hgap htail1 (fun it hit hne => hb_gap it hit hne (by simp))
                  hb_d2 hb_d2_le2 (fun h1 z hz hz2 hzne h0eq => hb_d2t h1 z hz hz2 hzne (by simp) h0eq)
                  (fun h1 h5 => h5_d2b h1 (by simp) h5) hu_bud with
                ⟨hgap', htail1', hb_gap', hb_d2', hb_d2_le2', hb_d2t', h5_d2b', hu_bud'⟩
              have hm_le' : ∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 ≤ max m (y - k) := fun it hit p hp => by
                rcases (hmem_bn it).mp hit with rfl | htl
                · rcases List.mem_cons.mp hp with rfl | hpr
                  · exact le_max_right _ _
                  · exact le_trans (hm_le it0 (by simp) p hpr) (le_max_left _ _)
                · exact le_trans (hm_le it (by simp [htl]) p hp) (le_max_left _ _)
              have hm_ex' : max m (y - k) = 0 ∨ ∃ it ∈ b_next, ∃ p ∈ it.2, p.1 - p.2 = max m (y - k) := by
                rcases le_total m (y - k) with hle | hle
                · rw [max_eq_right hle]
                  exact Or.inr ⟨it0', (hmem_bn it0').mpr (Or.inl rfl), (y, k), by simp [it0'], rfl⟩
                · rw [max_eq_left hle]
                  rcases hm_ex with rfl | ⟨it, hit, p, hp, hpeq⟩
                  · exact Or.inl rfl
                  · rcases List.mem_cons.mp hit with rfl | htl
                    · exact Or.inr ⟨it0', (hmem_bn it0').mpr (Or.inl rfl), p, List.mem_cons_of_mem _ hp, hpeq⟩
                    · exact Or.inr ⟨it, (hmem_bn it).mpr (Or.inr htl), p, hp, hpeq⟩
              rcases ih b_next co_tl (b₁ - (y - 1 - k)) (sr - k) (max m (y - k)) (by simp at hlen; omega)
                hM3 hc1 (by simp at hb_len hbn_len; omega) hbn_pw hbn_all hbn_head
                (List.pairwise_cons.mp hcopw).2 hco_tl_bd hcin hsum1' hsum2' hinv'
                hsrc' hY3' hatt_inv' hdeg2_inv' hgap' htail1' hb_gap' hb_d2' hb_d2_le2' hb_d2t' h5_d2b' hu_bud' hm_le' hm_ex' with
                ⟨b_fin, co_fin, b₁_fin, sr_fin, m_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                 hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                 hf_gap, hf_t1, hf_bgap, hf_bd2, hf_bd2le2, hf_bd2t, hf_5d2b, hf_ubud, hf_mle, hf_mex, hf_b1pos, hf_fold⟩
              rcases s5_attach_first_step_ms it0 (it1 :: b_tl2) y k co_tl b_next
                  (by dsimp only [it0'] at hit0'_ge2; clear * - hit0'_ge2; omega) hbn_ms with
                ⟨hms_b, hms_b1, hms_s, hms_c⟩
              have hstep_eq : stage1Step4 (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0, m) y =
                  (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0, max m (y - k)) := by
                have h_att : attDF it0'.2 = attDF it0.2 + (y - k) := by
                  simp only [it0', attDF, List.map_cons, List.sum_cons]; omega
                have hins := s5InsertDesc_map_eq_takeWhile_dropWhile it0' (it1 :: b_tl2)
                simp only [stage1Step4, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_neg (by simpa only [List.map_cons] using hstop_nb)]
                change (((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).takeWhile _ ++
                    (it0.1 - (k + 1), attDF it0.2 + (y - k)) :: ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).dropWhile _,
                  sr - k, 0, max m (y - k)) = (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0, max m (y - k))
                congr 1; dsimp only [b_next]; rw [hins, ← h_att]
              have hfold : (y :: co_tl).foldl stage1Step4 (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0, m) =
                  (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length, m_fin) := by
                rw [List.foldl_cons, hstep_eq]; exact hf_fold
              exact ⟨b_fin, co_fin, b₁_fin, sr_fin, m_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                hf_s1, hf_s2, hf_b.trans hms_b,
                by clear * - hf_b1 hms_b1 hneed_b1; omega,
                by clear * - hf_s hms_s hksr; omega,
                hf_c.trans hms_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                hf_gap, hf_t1, hf_bgap, hf_bd2, hf_bd2le2, hf_bd2t, hf_5d2b, hf_ubud, hf_mle, hf_mex,
                fun hb1 => hf_b1pos (Nat.sub_pos_of_lt (hlt_b1 hb1)), hfold⟩


/-- F3-B high regime after Phase 1 (not (M_f + 1 <= t and M_f <= p + q - 2)). -/
def H1 : Prop :=
  ∀ (d M p q t Y sr b₁ c₁ : ℕ) (bR : List (ℕ × List (ℕ × ℕ))) (cN : List ℕ),
  let df := fun L : List (ℕ × ℕ) => (L.map (fun u => u.1 - u.2)).sum
  let bp := bR.map (fun r => (r.1, df r.2))
  let bs := (bp.map (·.1)).sum
  let ds := (bR.map (fun r => (r.2.map (·.2)).sum)).sum
  let f3b := (List.replicate M ()).foldl (fun a _ =>
    if a.2.2.1 ≤ (((a.1.map (·.1 - 2)).zip (a.2.1.map (· - 2))).map (fun v => min v.1 v.2)).sum - 1 then a
    else match a.1, a.2.1 with
      | h :: bt, c :: ct => let k := ct.erase Y
        (bt, k.takeWhile (· > c - 1) ++ (c - 1) :: k.dropWhile (· > c - 1), a.2.2.1 - (Y - 1), max a.2.2.2 (2 + h.2))
      | _, _ => a) (bp, cN, sr, 2)
  3 ≤ M → 3 ≤ Y → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  bR.length = M → cN.length = M →
  List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2) bp → List.Pairwise (· ≥ ·) cN →
  (∀ r ∈ bR, 2 ≤ r.1 ∧ ∀ u ∈ r.2, 1 ≤ u.2 ∧ u.2 ≤ u.1 - 1) →
  (∀ y ∈ cN, Y ≤ y) → (bp.headD (0, 0)).1 = Y + 1 →
  (∀ r ∈ bR, (4 ≤ r.1 → ∀ u ∈ r.2, u.1 - u.2 = 1) ∧ (∀ u rs, r.2 = u :: rs → ∀ w ∈ rs, w.1 - w.2 = 1)) →
  (∀ r ∈ bR, ∀ u ∈ r.2, u.1 - u.2 ≤ 2) →
  (∀ r ∈ bp, r.1 = 2 → r.2 = 0 ∨ ∃ w ∈ bp, 3 ≤ w.1 ∧ r.2 ≤ w.2 + 2) →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = cN.sum + c₁ →
  p + q + t = 2 * M + 1 + (bp.map (·.2)).sum + b₁ + c₁ →
  sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  3 + sr + (bR.map (fun r => r.2.countP (fun u => decide (u.1 - u.2 = 1)))).sum ≤ M + b₁ →
  d = p + q + t + sr + ds → (¬(f3b.1.length + 1 ≤ t ∧ f3b.1.length ≤ p + q - 2)) →
  ∃ x y z : Perm (Fin d),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds) 1 ∧
    fullCycleType y = (bR.map (fun r => r.1 + (r.2.map (·.2 + 1)).sum) : Multiset ℕ) +
      replicate ((bR.map (fun r => (r.2.map (fun u => u.1 - 1 - u.2)).sum)).sum + b₁) 1 ∧
    fullCycleType z = (cN : Multiset ℕ) + (bR.map (fun r => (r.2.map (·.1) : Multiset ℕ))).sum +
      replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- F3-B low regime with Dm_f <= 2. -/
def H2 : Prop :=
  ∀ (d M p q t Y sr b₁ c₁ : ℕ) (bR : List (ℕ × List (ℕ × ℕ))) (cN : List ℕ),
  let df := fun L : List (ℕ × ℕ) => (L.map (fun u => u.1 - u.2)).sum
  let bp := bR.map (fun r => (r.1, df r.2))
  let bs := (bp.map (·.1)).sum
  let ds := (bR.map (fun r => (r.2.map (·.2)).sum)).sum
  let f3b := (List.replicate M ()).foldl (fun a _ =>
    if a.2.2.1 ≤ (((a.1.map (·.1 - 2)).zip (a.2.1.map (· - 2))).map (fun v => min v.1 v.2)).sum - 1 then a
    else match a.1, a.2.1 with
      | h :: bt, c :: ct => let k := ct.erase Y
        (bt, k.takeWhile (· > c - 1) ++ (c - 1) :: k.dropWhile (· > c - 1), a.2.2.1 - (Y - 1), max a.2.2.2 (2 + h.2))
      | _, _ => a) (bp, cN, sr, 2)
  3 ≤ M → 3 ≤ Y → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  bR.length = M → cN.length = M →
  List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2) bp → List.Pairwise (· ≥ ·) cN →
  (∀ r ∈ bR, 2 ≤ r.1 ∧ ∀ u ∈ r.2, 1 ≤ u.2 ∧ u.2 ≤ u.1 - 1) →
  (∀ y ∈ cN, Y ≤ y) → (bp.headD (0, 0)).1 = Y + 1 →
  (∀ r ∈ bR, (4 ≤ r.1 → ∀ u ∈ r.2, u.1 - u.2 = 1) ∧ (∀ u rs, r.2 = u :: rs → ∀ w ∈ rs, w.1 - w.2 = 1)) →
  (∀ r ∈ bR, ∀ u ∈ r.2, u.1 - u.2 ≤ 2) →
  (∀ r ∈ bp, r.1 = 2 → r.2 = 0 ∨ ∃ w ∈ bp, 3 ≤ w.1 ∧ r.2 ≤ w.2 + 2) →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = cN.sum + c₁ →
  p + q + t = 2 * M + 1 + (bp.map (·.2)).sum + b₁ + c₁ →
  sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  3 + sr + (bR.map (fun r => r.2.countP (fun u => decide (u.1 - u.2 = 1)))).sum ≤ M + b₁ →
  d = p + q + t + sr + ds → (f3b.1.length + 1 ≤ t ∧ f3b.1.length ≤ p + q - 2 ∧ f3b.2.2.2 ≤ 2) →
  ∃ x y z : Perm (Fin d),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds) 1 ∧
    fullCycleType y = (bR.map (fun r => r.1 + (r.2.map (·.2 + 1)).sum) : Multiset ℕ) +
      replicate ((bR.map (fun r => (r.2.map (fun u => u.1 - 1 - u.2)).sum)).sum + b₁) 1 ∧
    fullCycleType z = (cN : Multiset ℕ) + (bR.map (fun r => (r.2.map (·.1) : Multiset ℕ))).sum +
      replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- F3-B low regime with 3 <= Dm_f. -/
def H3 : Prop :=
  ∀ (d M p q t Y sr b₁ c₁ : ℕ) (bR : List (ℕ × List (ℕ × ℕ))) (cN : List ℕ),
  let df := fun L : List (ℕ × ℕ) => (L.map (fun u => u.1 - u.2)).sum
  let bp := bR.map (fun r => (r.1, df r.2))
  let bs := (bp.map (·.1)).sum
  let ds := (bR.map (fun r => (r.2.map (·.2)).sum)).sum
  let f3b := (List.replicate M ()).foldl (fun a _ =>
    if a.2.2.1 ≤ (((a.1.map (·.1 - 2)).zip (a.2.1.map (· - 2))).map (fun v => min v.1 v.2)).sum - 1 then a
    else match a.1, a.2.1 with
      | h :: bt, c :: ct => let k := ct.erase Y
        (bt, k.takeWhile (· > c - 1) ++ (c - 1) :: k.dropWhile (· > c - 1), a.2.2.1 - (Y - 1), max a.2.2.2 (2 + h.2))
      | _, _ => a) (bp, cN, sr, 2)
  3 ≤ M → 3 ≤ Y → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  bR.length = M → cN.length = M →
  List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2) bp → List.Pairwise (· ≥ ·) cN →
  (∀ r ∈ bR, 2 ≤ r.1 ∧ ∀ u ∈ r.2, 1 ≤ u.2 ∧ u.2 ≤ u.1 - 1) →
  (∀ y ∈ cN, Y ≤ y) → (bp.headD (0, 0)).1 = Y + 1 →
  (∀ r ∈ bR, (4 ≤ r.1 → ∀ u ∈ r.2, u.1 - u.2 = 1) ∧ (∀ u rs, r.2 = u :: rs → ∀ w ∈ rs, w.1 - w.2 = 1)) →
  (∀ r ∈ bR, ∀ u ∈ r.2, u.1 - u.2 ≤ 2) →
  (∀ r ∈ bp, r.1 = 2 → r.2 = 0 ∨ ∃ w ∈ bp, 3 ≤ w.1 ∧ r.2 ≤ w.2 + 2) →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = cN.sum + c₁ →
  p + q + t = 2 * M + 1 + (bp.map (·.2)).sum + b₁ + c₁ →
  sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  3 + sr + (bR.map (fun r => r.2.countP (fun u => decide (u.1 - u.2 = 1)))).sum ≤ M + b₁ →
  d = p + q + t + sr + ds → (f3b.1.length + 1 ≤ t ∧ f3b.1.length ≤ p + q - 2 ∧ 3 ≤ f3b.2.2.2) →
  ∃ x y z : Perm (Fin d),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds) 1 ∧
    fullCycleType y = (bR.map (fun r => r.1 + (r.2.map (·.2 + 1)).sum) : Multiset ℕ) +
      replicate ((bR.map (fun r => (r.2.map (fun u => u.1 - 1 - u.2)).sum)).sum + b₁) 1 ∧
    fullCycleType z = (cN : Multiset ℕ) + (bR.map (fun r => (r.2.map (·.1) : Multiset ℕ))).sum +
      replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro hH1 hH2 hH3 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbl3 hblc h1b h1c hb_ge3 hc_nu3 _hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  have _ := ha; have _ := hs1
  dsimp only at hcond
  set st := (cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)
  set dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
  change st.2.2.1 = 0 ∧ dcap < st.2.1 ∧ 4 ≤ bL.length ∧ 2 ≤ st.2.2.2 at hcond
  rcases hcond with ⟨hrem0, hover_st, _hM4_st, hm2_st⟩
  rcases s5_desc_branch_facts hb hbL_ms with ⟨hbL_len, hbL_ge2, hb_split, hbL_sum, hb_card⟩
  rcases s5_desc_branch_facts hc hcL_ms with ⟨hcL_len, hcL_ge2, hc_split, hcL_sum, hc_card⟩
  set M := bL.length
  set b₁ := b.count 1
  set c₁ := c.count 1
  have hM3 : 3 ≤ M := hbl3
  have hb1 : 1 ≤ b₁ := Multiset.count_pos.mpr h1b
  have hc1 : 1 ≤ c₁ := Multiset.count_pos.mpr h1c
  have ha_card : a.card = s + 3 := by rw [ha_eq]; simp
  let c_in_nat := cL.take M
  let co_init := cL.drop M
  have hc_sp_list : c_in_nat ++ co_init = cL := List.take_append_drop M cL
  have hc_in_len : c_in_nat.length = M := by simp [c_in_nat, hblc]
  have hc_in_pw : List.Pairwise (· ≥ ·) c_in_nat := by
    have := hcL_pw; rw [← hc_sp_list] at this; exact (List.pairwise_append.mp this).1
  have hco_pw : List.Pairwise (· ≥ ·) co_init := by
    have := hcL_pw; rw [← hc_sp_list] at this; exact (List.pairwise_append.mp this).2.1
  let Y_top := c_in_nat[M - 1]'(by clear * - hM3 hc_in_len; omega)
  have hc_in_geY : ∀ y ∈ c_in_nat, Y_top ≤ y := fun y hy => by
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1
    · subst he; exact le_rfl
    · exact list_pairwise_ge_getElem hc_in_pw (i := i) (j := M - 1)
        (by clear * - hi he hc_in_len; omega) (by clear * - hM3 hc_in_len; omega)
  have hco_bd : ∀ y ∈ co_init, 2 ≤ y ∧ y ≤ Y_top := fun y hy => by
    have hy_in : y ∈ cL := by rw [← hc_sp_list]; exact List.mem_append_right _ hy
    refine ⟨hcL_ge2 y hy_in, ?_⟩
    have hpw_app := (List.pairwise_append.mp (hc_sp_list.symm ▸ hcL_pw)).2.2
    exact hpw_app Y_top (List.getElem_mem _) y hy
  have hcin_lb : M * Y_top ≤ c_in_nat.sum := by
    simpa [hc_in_len] using list_length_mul_le_sum (L := c_in_nat) (a := Y_top) hc_in_geY
  have hc_sum_sp : cL.sum = c_in_nat.sum + co_init.sum := by rw [← hc_sp_list, List.sum_append]
  have hc_len_sp : cL.length = M + co_init.length := by
    have := congrArg List.length hc_sp_list; rw [List.length_append, hc_in_len] at this; exact this.symm
  have hsum1_init : bL.sum = (2 * M + 1) + s + co_init.length + c₁ := by
    clear * - heuler ha_card hb_card hc_card hc_len_sp hbL_sum hbL_len hcL_len; omega
  have hsum2_init : bL.sum + b₁ = c_in_nat.sum + co_init.sum + c₁ := by
    clear * - hbL_sum hcL_sum hc_sum_sp; omega
  have hsum_f_init : p + q + t = (2 * M + 1) + b₁ + c₁ + co_init.length := by
    clear * - heuler ha_card hb_card hc_card hc_len_sp hdA hbL_len hcL_len; omega
  have hsrb_init : s + 3 ≤ M + b₁ := by clear * - hab ha_card hb_card hbL_len; omega
  have hsrc_init : s + 3 ≤ M + co_init.length + c₁ := by clear * - hac ha_card hc_card hc_len_sp hcL_len; omega
  have hbL0_ge3 : 3 ≤ bL[0]'(by clear * - hM3; exact Nat.lt_of_lt_of_le (by omega) hM3) := by
    rcases hb_ge3 with ⟨x, hx, hx3⟩
    have hx_in : x ∈ bL := Multiset.mem_coe.mp (by rw [hbL_ms]; exact Multiset.mem_filter.mpr ⟨hx, by clear * - hx3; omega⟩)
    rcases List.getElem_of_mem hx_in with ⟨i, hi, rfl⟩
    cases i with | zero => exact hx3 | succ m =>
      exact le_trans hx3 (list_pairwise_ge_getElem hbL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
  have _ := hc_nu3
  let b_s1_init : List (ℕ × List (ℕ × ℕ)) := bL.map (fun x => (x, []))
  have hbs1_len : b_s1_init.length = M := by simp [b_s1_init, M]
  have hbs1_pw : List.Pairwise s5LexStage1 b_s1_init := by
    dsimp only [b_s1_init]; rw [List.pairwise_map]
    exact hbL_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, attDF]; omega)
  have hbs1_map1 : b_s1_init.map Prod.fst = bL := by simp [b_s1_init, Function.comp_def]
  have hbs1_zero_att : ∀ it ∈ b_s1_init, it.2 = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, _, rfl⟩; rfl
  rcases s5_attach_first_loop_rich4 co_init.length (M := M) (c₁ := c₁) (Y_top := Y_top) (c_in_sum := c_in_nat.sum)
      b_s1_init co_init b₁ s 0 rfl hM3 hc1 hbs1_len hbs1_pw
      (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hbL_ge2 x hx, fun _ hp => by simp at hp⟩)
      (fun hne => by rw [List.head_eq_getElem hne]; simp only [b_s1_init, List.getElem_map]; exact hbL0_ge3)
      hco_pw hco_bd hcin_lb (by rw [hbs1_map1]; exact hsum1_init) (by rw [hbs1_map1]; exact hsum2_init)
      (fun _ => Or.inr hsrb_init) hsrc_init (fun _ => hsrb_init)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (fun it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF]))
      (fun it hit _ _ _ => by simp [hbs1_zero_att it hit, attDF])
      (fun _ it hit => ⟨fun _ p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp,
        fun _ _ hc => by rw [hbs1_zero_att it hit] at hc; simp at hc⟩)
      (fun it hit hne => absurd (hbs1_zero_att it hit) hne)
      (fun _ z hz _ => Or.inl (by simp [hbs1_zero_att z hz, attDF]))
      (fun _ z hz _ => Or.inl (by simp [hbs1_zero_att z hz, attDF]))
      (fun _ z hz _ hne => absurd (hbs1_zero_att z hz) hne)
      (fun _ _ _ => by
        have hf0 : (b_s1_init.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp [hbs1_zero_att z hz]
        rw [hf0]; clear * - hsrb_init; omega)
      (fun _ => by
        have hz : (b_s1_init.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum = 0 :=
          List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit])
        rw [hz]; clear * - hsrb_init; omega)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (Or.inl rfl) with
    ⟨bR, co1, b₁_fin, sr1, m_fin, hf_len, hf_pw, hf_all, _hf_hd, _, _,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, _, hf_att, _,
     _, hf_t1, _, _, hf_bd2le2, _, _, hf_ubud, _, hf_mex, hf_b1pos, hf_fold⟩
  have hmap_init : b_s1_init.map (fun r => (r.1, attDF r.2)) = bL.map (·, 0) := by
    simp [b_s1_init, attDF]
  have hst_eq : st = (bR.map (fun r => (r.1, attDF r.2)), sr1, co1.length, m_fin) := by
    dsimp only [st]; change co_init.foldl stage1Step4 (bL.map (·, 0), s, 0, 0) = _
    rw [← hmap_init]; exact hf_fold
  have hco1_nil : co1 = [] := List.eq_nil_of_length_eq_zero ((congrArg (fun x => x.2.2.1) hst_eq).symm.trans hrem0)
  have hst_sr : st.2.1 = sr1 := congrArg (fun x => x.2.1) hst_eq
  have hm_ge2 : 2 ≤ m_fin := by
    have hmeq : st.2.2.2 = m_fin := congrArg (fun x => x.2.2.2) hst_eq
    exact hmeq ▸ hm2_st
  subst hco1_nil
  simp only [List.length_nil, List.sum_nil, add_zero, Multiset.coe_nil, zero_add] at hf_s1 hf_s2 hf_c hf_src
  have hb1_fin : 1 ≤ b₁_fin := hf_b1pos hb1
  have hbR_ne : bR ≠ [] := by intro h; rw [h] at hf_len; simp at hf_len; omega
  have hsr_pos : 0 < sr1 := by clear * - hover_st hst_sr; omega
  have hst_fst : st.1.map Prod.fst = bR.map Prod.fst := by
    rw [hst_eq]; simp [List.map_map, Function.comp_def]
  have hbp_pw : List.Pairwise (fun u v : ℕ × ℕ => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2 ≤ v.2)
      (bR.map (fun r => (r.1, attDF r.2))) := by
    rw [List.pairwise_map]; exact hf_pw.imp (fun {u v} h => by dsimp only [s5LexStage1] at h; exact h)
  have hbR_deg_pw : List.Pairwise (· ≥ ·) (bR.map Prod.fst) := by
    rw [List.pairwise_map]; exact hf_pw.imp (fun {u v} h => by dsimp only [s5LexStage1] at h; omega)
  have hbR0_gtY : Y_top < (bR[0]'(by clear * - hM3 hf_len; omega)).1 := by
    by_contra hle
    have hpt : ∀ i (hi : i < M), (bR[i]'(hf_len.symm ▸ hi)).1 ≤ c_in_nat[i]'(hc_in_len.symm ▸ hi) := fun i hi => by
      have hle0 : (bR[i]'(hf_len.symm ▸ hi)).1 ≤ (bR[0]'(by clear * - hM3 hf_len; omega)).1 := by
        cases i with
        | zero => exact le_rfl
        | succ m =>
          have := list_pairwise_ge_getElem hbR_deg_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by simp [hf_len]; exact hi)
          simpa using this
      exact le_trans hle0 (le_trans (by clear * - hle; omega) (hc_in_geY _ (List.getElem_mem _)))
    have hsum_sub2 : (bR.map (fun r => r.1 - 2)).sum + 2 * M = (bR.map Prod.fst).sum := by
      have h1 : ∀ L : List (ℕ × List (ℕ × ℕ)), (∀ r ∈ L, 2 ≤ r.1) →
          (L.map (fun r => r.1 - 2)).sum + 2 * L.length = (L.map Prod.fst).sum := fun L hL => by
        induction L with | nil => simp | cons x tl ih =>
          have hx := hL x (by simp); have ht := ih (fun z hz => hL z (by simp [hz]))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; clear * - hx ht; omega
      simpa [hf_len] using h1 bR (fun r hr => (hf_all r hr).1)
    have hd_ge : (bR.map (fun r => r.1 - 2)).sum ≤ dcap + 1 := by
      have h1 : st.1.map (fun x => x.1 - 2) = bR.map (fun r => r.1 - 2) := by
        have hL : st.1.map (fun x => x.1 - 2) = (st.1.map Prod.fst).map (· - 2) := by simp [List.map_map, Function.comp_def]
        have hR : bR.map (fun r => r.1 - 2) = (bR.map Prod.fst).map (· - 2) := by simp [List.map_map, Function.comp_def]
        rw [hL, hR, hst_fst]
      have hzip : (bR.map (fun r => r.1 - 2)).sum ≤
          (((bR.map (fun r => r.1 - 2)).zip (c_in_nat.map (· - 2))).map (fun p => min p.1 p.2)).sum := by
        have hL : (bR.map (fun r => r.1 - 2)).sum = ∑ i : Fin M, ((bR[i.val]'(hf_len.symm ▸ i.isLt)).1 - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hf_len]); intro i hi _; simp
        have hR : (((bR.map (fun r => r.1 - 2)).zip (c_in_nat.map (· - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin M, min ((bR[i.val]'(hf_len.symm ▸ i.isLt)).1 - 2) ((c_in_nat[i.val]'(hc_in_len.symm ▸ i.isLt)) - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hf_len, hc_in_len]); intro i hi _; simp
        rw [hL, hR]; exact Finset.sum_le_sum (fun i _ => by have := hpt i.val i.isLt; clear * - this; omega)
      have hd_eq : dcap = (((bR.map (fun r => r.1 - 2)).zip (c_in_nat.map (· - 2))).map (fun p => min p.1 p.2)).sum - 1 := by
        dsimp only [dcap]; change (((st.1.map (fun x => x.1 - 2)).zip (c_in_nat.map (· - 2))).map (fun p => min p.1 p.2)).sum - 1 = _
        rw [h1]
      clear * - hzip hd_eq; omega
    clear * - hd_ge hsum_sub2 hf_s1 hc1 hover_st hst_sr; omega
  clear hst_fst hst_eq hover_st hst_sr hm2_st hrem0 dcap st
  have hsrb : sr1 + 3 ≤ M + b₁_fin := by
    rcases hf_inv hbR_ne with hleY | hok
    · rw [List.head_eq_getElem hbR_ne] at hleY; exfalso; clear * - hleY hbR0_gtY; omega
    · exact hok
  have hDm_le2 : ∀ r ∈ bR, ∀ p ∈ r.2, p.1 - p.2 ≤ 2 := fun r hr p hp => by
    by_contra hgt; push Not at hgt
    have hv := (hf_all r hr).2 p hp
    rcases hf_att r hr p hp with ⟨hpY, hk_eq | hsr0 | ⟨hdom, _⟩⟩
    · clear * - hgt hk_eq hv; omega
    · clear * - hsr0 hsr_pos; omega
    · have := hdom _ (List.getElem_mem (l := bR) (n := 0) (by clear * - hf_len hM3; omega))
      clear * - this hgt hpY hbR0_gtY; omega
  rcases hf_mex with hm0 | ⟨r2, hr2, p2, hp2_in, hp2_eq⟩
  · exfalso; clear * - hm0 hm_ge2; omega
  have h2eq : p2.1 - p2.2 = 2 := by
    have hle := hDm_le2 r2 hr2 p2 hp2_in; clear * - hle hp2_eq hm_ge2; omega
  have hv2 := (hf_all r2 hr2).2 p2 hp2_in
  rcases hf_att r2 hr2 p2 hp2_in with ⟨hp2Y, hk_eq | hsr0 | ⟨hdom, _⟩⟩
  · exfalso; clear * - h2eq hk_eq hv2; omega
  · exfalso; clear * - hsr0 hsr_pos; omega
  have hY3 : 3 ≤ Y_top := by clear * - h2eq hv2 hp2Y; omega
  have hb0_eq : (bR[0]'(by clear * - hf_len hM3; omega)).1 = Y_top + 1 := by
    have := hdom _ (List.getElem_mem (l := bR) (n := 0) (by clear * - hf_len hM3; omega))
    clear * - this h2eq hp2Y hbR0_gtY; omega
  have hbp_hd : ((bR.map (fun r => (r.1, attDF r.2))).headD (0, 0)).1 = Y_top + 1 := by
    cases hbRc : bR with
    | nil => exact absurd hbRc hbR_ne
    | cons hd tl => simp only [List.map_cons, List.headD_cons]; simpa [hbRc] using hb0_eq
  have hinit_b : (b_s1_init.map (fun it => it.1 + attB it.2) : Multiset ℕ) = (bL : Multiset ℕ) := by
    dsimp only [b_s1_init]; rw [List.map_map]; congr 1
    apply List.ext_getElem (by simp); intro i hi _; simp [attB]
  have hinit_b1 : (b_s1_init.map (fun it => attB1 it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attB1])
  have hinit_s : (b_s1_init.map (fun it => attS it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attS])
  have hinit_c : (b_s1_init.map (fun it => attC it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attC])
  have hsr_ds_eq : sr1 + (bR.map (fun r => (r.2.map (·.2)).sum)).sum = s := by
    have h := hf_s; rw [hinit_s, add_zero] at h; exact h
  have hb_ms_back : (bR.map (fun r => r.1 + (r.2.map (·.2 + 1)).sum) : Multiset ℕ) +
      replicate ((bR.map (fun r => (r.2.map (fun u => u.1 - 1 - u.2)).sum)).sum + b₁_fin) 1 = b := by
    have hb1_eq : (bR.map (fun it => attB1 it.2)).sum + b₁_fin = b₁ := by
      have h := hf_b1; rw [hinit_b1, add_zero] at h; clear * - h; omega
    have h1 : (bR.map (fun r => r.1 + (r.2.map (·.2 + 1)).sum) : Multiset ℕ) =
        (bR.map (fun it => it.1 + attB it.2) : Multiset ℕ) := rfl
    rw [h1, hf_b, hinit_b, hb_split]
    congr 1; rw [← hb1_eq]; rfl
  have hc_ms_back : (c_in_nat : Multiset ℕ) + (bR.map (fun r => (r.2.map (·.1) : Multiset ℕ))).sum +
      replicate c₁ 1 = c := by
    rw [hc_split, ← hc_sp_list, ← Multiset.coe_add]
    have hco_eq : (bR.map (fun r => (r.2.map (·.1) : Multiset ℕ))).sum = (co_init : Multiset ℕ) := by
      have h := hf_c; rw [hinit_c, add_zero] at h; exact h
    rw [hco_eq]
  have hdf_b1_eq : (bR.map (fun r => attDF r.2)).sum + b₁_fin = b₁ + co_init.length := by
    have haux_df : ∀ L : List (ℕ × ℕ), attValid L → attDF L = attB1 L + L.length := fun L hL => by
      induction L with | nil => simp [attDF, attB1] | cons p r ihr =>
        have hp := hL p (by simp); have hr := ihr (fun q hq => hL q (by simp [hq]))
        simp only [attDF, attB1, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
        clear * - hp hr; omega
    have hsum_df : (bR.map (fun it => attDF it.2)).sum =
        (bR.map (fun it => attB1 it.2)).sum + (bR.map (fun it => it.2.length)).sum := by
      have h1 : ∀ it ∈ bR, attDF it.2 = attB1 it.2 + it.2.length := fun it hit => haux_df it.2 (hf_all it hit).2
      clear * - h1; induction bR with | nil => simp | cons a r ih =>
        have ha := h1 a (by simp); have hr := ih (fun x hx => h1 x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons]; clear * - ha hr; omega
    have hcard_c : (bR.map (fun it => it.2.length)).sum = co_init.length := by
      have h1 := congrArg Multiset.card hf_c
      rw [hinit_c, add_zero, Multiset.coe_card] at h1
      have h2 : ((bR.map (fun it => attC it.2)).sum).card = (bR.map (fun it => it.2.length)).sum := by
        clear * - ; induction bR with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]; simp [attC]
      rw [h2] at h1; exact h1
    have hb1_eq : (bR.map (fun it => attB1 it.2)).sum + b₁_fin = b₁ := by
      have h := hf_b1; rw [hinit_b1, add_zero] at h; clear * - h; omega
    clear * - hsum_df hb1_eq hcard_c; omega
  have hsum_f_1 : p + q + t = 2 * M + 1 + ((bR.map (fun r => (r.1, attDF r.2))).map (·.2)).sum + b₁_fin + c₁ := by
    simp only [List.map_map, Function.comp_def]; clear * - hsum_f_init hdf_b1_eq; omega
  have hd_1 : d = p + q + t + sr1 + (bR.map (fun r => (r.2.map (·.2)).sum)).sum := by
    clear * - hdA hsr_ds_eq; omega
  have hub_cp : 3 + sr1 + (bR.map (fun r => r.2.countP (fun u => decide (u.1 - u.2 = 1)))).sum ≤ M + b₁_fin := by
    have hcp : ∀ r ∈ bR, r.2.countP (fun u => decide (u.1 - u.2 = 1)) =
        (r.2.filter (fun u => decide (u.1 - u.2 = 1))).length := fun r _ => List.countP_eq_length_filter
    have heq : bR.map (fun r => r.2.countP (fun u => decide (u.1 - u.2 = 1))) =
        bR.map (fun r => (r.2.filter (fun u => decide (u.1 - u.2 = 1))).length) := List.map_congr_left hcp
    rw [heq]; exact hf_ubud hDm_le2
  have hbp_d2 : ∀ r ∈ bR.map (fun r => (r.1, attDF r.2)), r.1 = 2 →
      r.2 = 0 ∨ ∃ w ∈ bR.map (fun r => (r.1, attDF r.2)), 3 ≤ w.1 ∧ r.2 ≤ w.2 + 2 := fun r hr hr2 => by
    rcases List.mem_map.mp hr with ⟨rz, hrz, rfl⟩
    rcases hf_bd2le2 hDm_le2 rz hrz hr2 with h0 | ⟨w, hwin, hw3, hwle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨(w.1, attDF w.2), List.mem_map_of_mem hwin, hw3, hwle⟩
  have hbp_s1 : ((bR.map (fun r => (r.1, attDF r.2))).map (·.1)).sum = 2 * M + 1 + sr1 + c₁ := by
    simp only [List.map_map, Function.comp_def]; exact hf_s1
  have hbp_s2 : ((bR.map (fun r => (r.1, attDF r.2))).map (·.1)).sum + b₁_fin = c_in_nat.sum + c₁ := by
    simp only [List.map_map, Function.comp_def]; exact hf_s2
  let f3b := (List.replicate M ()).foldl (fun (a : List (ℕ × ℕ) × List ℕ × ℕ × ℕ) _ =>
    if a.2.2.1 ≤ (((a.1.map (·.1 - 2)).zip (a.2.1.map (· - 2))).map (fun v => min v.1 v.2)).sum - 1 then a
    else match a.1, a.2.1 with
      | h :: bt, c :: ct => let k := ct.erase Y_top
        (bt, k.takeWhile (· > c - 1) ++ (c - 1) :: k.dropWhile (· > c - 1), a.2.2.1 - (Y_top - 1), max a.2.2.2 (2 + h.2))
      | _, _ => a) (bR.map (fun r => (r.1, attDF r.2)), c_in_nat, sr1, 2)
  have hres : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr1 + (bR.map (fun r => (r.2.map (·.2)).sum)).sum) 1 ∧
      fullCycleType y = (bR.map (fun r => r.1 + (r.2.map (·.2 + 1)).sum) : Multiset ℕ) +
        replicate ((bR.map (fun r => (r.2.map (fun u => u.1 - 1 - u.2)).sum)).sum + b₁_fin) 1 ∧
      fullCycleType z = (c_in_nat : Multiset ℕ) + (bR.map (fun r => (r.2.map (·.1) : Multiset ℕ))).sum +
        replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hlow : f3b.1.length + 1 ≤ t ∧ f3b.1.length ≤ p + q - 2
    · by_cases hdm : f3b.2.2.2 ≤ 2
      · exact hH2 d M p q t Y_top sr1 b₁_fin c₁ bR c_in_nat hM3 hY3 hp2 hpq hq3 hqt hb1_fin hc1
          hf_len hc_in_len hbp_pw hc_in_pw hf_all hc_in_geY hbp_hd (hf_t1 hsr_pos) hDm_le2 hbp_d2
          hbp_s1 hbp_s2 hsum_f_1 hf_src hsrb hub_cp hd_1 ⟨hlow.1, hlow.2, hdm⟩
      · have hdm3 : 3 ≤ f3b.2.2.2 := by clear * - hdm; omega
        exact hH3 d M p q t Y_top sr1 b₁_fin c₁ bR c_in_nat hM3 hY3 hp2 hpq hq3 hqt hb1_fin hc1
          hf_len hc_in_len hbp_pw hc_in_pw hf_all hc_in_geY hbp_hd (hf_t1 hsr_pos) hDm_le2 hbp_d2
          hbp_s1 hbp_s2 hsum_f_1 hf_src hsrb hub_cp hd_1 ⟨hlow.1, hlow.2, hdm3⟩
    · exact hH1 d M p q t Y_top sr1 b₁_fin c₁ bR c_in_nat hM3 hY3 hp2 hpq hq3 hqt hb1_fin hc1
        hf_len hc_in_len hbp_pw hc_in_pw hf_all hc_in_geY hbp_hd (hf_t1 hsr_pos) hDm_le2 hbp_d2
        hbp_s1 hbp_s2 hsum_f_1 hf_src hsrb hub_cp hd_1 hlow
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, by rw [hy, hb_ms_back], by rw [hz, hc_ms_back], hxyz, htr⟩
  rw [hx, hsr_ds_eq, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
