import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4_R1.H2.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1.H2.R1.H2.R1 for Exit A OA-0 (1 <= maxOpDF <= 2)

Runs Stage 1 light setup, dominant diagonal allocation, and deterministic b/c hub-swap dispatch,
exporting the post-allocation pure-partC state `(bS, cD)` into four independent subcases:
- H1: `W0 + u1(hub) >= 1` (`s5_originA1_Dm2_core` W0-positive branch).
- H2: `W0 = u1(hub) = 0` with two separated active tail slots (`s5_originA1_Dm2_core` W0-zero branch).
- H3: `W0 = u1(hub) = 0` with single concentrated tail slot, non-Case-B (`s5_dm2_W0z_repair3`).
- H4: Case B (`all deg = 3, all op dF = 2, sr = M - 2, b1 = c1 = 1`, `s5_dm2_caseB_finish`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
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


private inductive S5Op
  | partC (y k : ℕ)
  | loop12 (wsub : List S5Op)
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)
  | b2c1 (wsub : List S5Op)


private def S5Op.isW : S5Op → Bool
  | .partC _ _ => true
  | .loop12 _ => true
  | .pairW _ _ _ _ => true
  | .attachC _ _ => true
  | .pairC _ _ _ _ => false
  | .attachW _ _ => false
  | .b2c1 _ => false


mutual
  private def s5OpValid : S5Op → Prop
    | .partC y k => 1 ≤ k ∧ k ≤ y - 1
    | .loop12 ws => s5OpsValid true ws
    | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachC x cs => 2 ≤ x ∧ s5OpsValid false cs
    | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachW x ws => 2 ≤ x ∧ s5OpsValid true ws
    | .b2c1 ws => s5OpsValid true ws

  private def s5OpsValid (side : Bool) : List S5Op → Prop
    | [] => True
    | op :: rest => op.isW = side ∧ s5OpValid op ∧ s5OpsValid side rest
end


mutual
  private def s5OpDF : S5Op → ℕ
    | .partC y k => y - k
    | .loop12 ws => 3 + s5OpsDF ws
    | .pairW _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachC _ cs => 1 + s5OpsDF cs
    | .pairC _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachW _ ws => 1 + s5OpsDF ws
    | .b2c1 ws => 2 + s5OpsDF ws

  private def s5OpsDF : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDF op + s5OpsDF rest
end


mutual
  private def s5OpDS : S5Op → ℕ
    | .partC _ k => k
    | .loop12 ws => 1 + s5OpsDS ws
    | .pairW _ y ws cs => (y - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachC x cs => (x - 1) + s5OpsDS cs
    | .pairC x _ ws cs => (x - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachW x ws => (x - 1) + s5OpsDS ws
    | .b2c1 ws => s5OpsDS ws

  private def s5OpsDS : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDS op + s5OpsDS rest
end


mutual
  private def s5OpDBW : S5Op → ℕ
    | .partC _ k => k + 1
    | .loop12 _ => 1
    | .pairW x y _ _ => y - x
    | .attachC x _ => x
    | .pairC _ _ _ _ => 0
    | .attachW _ _ => 0
    | .b2c1 _ => 0

  private def s5OpsDBW : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBW op + s5OpsDBW rest
end


mutual
  private def s5OpDBC : S5Op → ℕ
    | .partC _ _ => 0
    | .loop12 _ => 0
    | .pairW _ _ _ _ => 0
    | .attachC _ _ => 0
    | .pairC x y _ _ => x - y
    | .attachW x _ => x
    | .b2c1 _ => 1

  private def s5OpsDBC : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBC op + s5OpsDBC rest
end


mutual
  private def s5OpBExt : S5Op → Multiset ℕ
    | .partC y k => Multiset.replicate (y - 1 - k) 1
    | .loop12 ws => (3 + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .pairW x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachC _ cs => s5OpsBExt cs
    | .pairC x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachW x ws => (x + s5OpsDBW ws) ::ₘ s5OpsBExt ws
    | .b2c1 ws => (2 + s5OpsDBW ws) ::ₘ s5OpsBExt ws

  private def s5OpsBExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpBExt op + s5OpsBExt rest
end


mutual
  private def s5OpCExt : S5Op → Multiset ℕ
    | .partC y _ => {y}
    | .loop12 ws => 2 ::ₘ 2 ::ₘ s5OpsCExt ws
    | .pairW _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachC x cs => (x + s5OpsDBC cs) ::ₘ s5OpsCExt cs
    | .pairC _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachW _ ws => s5OpsCExt ws
    | .b2c1 ws => 1 ::ₘ s5OpsCExt ws

  private def s5OpsCExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpCExt op + s5OpsCExt rest
end


private lemma list_head_rel_of_pairwise {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
    z = L.head hne ∨ r (L.head hne) z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)


private def s5LexStage1 (a b : ℕ × List (ℕ × ℕ)) : Prop :=
  a.1 > b.1 ∨ (a.1 = b.1 ∧ attDF a.2 ≤ attDF b.2)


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


private structure S5Item where
  deg : ℕ
  ops : List S5Op


private def S5Item.valid (side : Bool) (it : S5Item) : Prop :=
  2 ≤ it.deg ∧ s5OpsValid side it.ops


private def S5Item.dF (it : S5Item) : ℕ := s5OpsDF it.ops


private def S5Item.ds (it : S5Item) : ℕ := s5OpsDS it.ops


private def S5Item.dbw (it : S5Item) : ℕ := s5OpsDBW it.ops


private def S5Item.dbc (it : S5Item) : ℕ := s5OpsDBC it.ops


private def S5Item.bExt (it : S5Item) : Multiset ℕ := s5OpsBExt it.ops


private def S5Item.cExt (it : S5Item) : Multiset ℕ := s5OpsCExt it.ops


private def s5ItemsDF (L : List S5Item) : ℕ := (L.map S5Item.dF).sum


private def s5ItemsDS (L : List S5Item) : ℕ := (L.map S5Item.ds).sum


private def s5ItemsBExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.bExt).sum


private def s5ItemsCExt (L : List S5Item) : Multiset ℕ := (L.map S5Item.cExt).sum


private def s5ItemsWMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbw) : Multiset ℕ)


private def s5ItemsCMs (L : List S5Item) : Multiset ℕ := (L.map (fun it => it.deg + it.dbc) : Multiset ℕ)


private def s5InsertItem (x : S5Item) : List S5Item → List S5Item
  | [] => [x]
  | hd :: tl =>
    if x.deg > hd.deg ∨ (x.deg = hd.deg ∧ x.dF ≥ hd.dF) then x :: hd :: tl
    else hd :: s5InsertItem x tl


private def s5SortItems : List S5Item → List S5Item
  | [] => []
  | x :: rest => s5InsertItem x (s5SortItems rest)


private lemma s5InsertItem_props (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    (s5InsertItem x L).length = L.length + 1 ∧
    ((s5InsertItem x L : Multiset S5Item) = x ::ₘ (L : Multiset S5Item)) ∧
    List.Pairwise (fun a b => a.deg ≥ b.deg) (s5InsertItem x L) := by
  induction L with
  | nil => simp [s5InsertItem]
  | cons hd tl ih =>
    rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hl, hms, hpw'⟩
    have hhd := (List.pairwise_cons.mp hpw).1
    simp only [s5InsertItem]
    split_ifs with h
    · refine ⟨by simp, by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := hhd z hzt; omega
    · refine ⟨by simp [hl], ?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      · simp only [← Multiset.cons_coe, hms, Multiset.cons_swap]
      · intro z hz
        have hm : z ∈ (s5InsertItem x tl : Multiset S5Item) := Multiset.mem_coe.mpr hz
        rw [hms] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hzt
        · omega
        · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortItems_props (L : List S5Item) :
    (s5SortItems L).length = L.length ∧
    ((s5SortItems L : Multiset S5Item) = (L : Multiset S5Item)) ∧
    List.Pairwise (fun a b => a.deg ≥ b.deg) (s5SortItems L) := by
  induction L with
  | nil => simp [s5SortItems]
  | cons x rest ih =>
    rcases ih with ⟨hl, hms, hpw⟩
    rcases s5InsertItem_props x (s5SortItems rest) hpw with ⟨hl', hms', hpw'⟩
    refine ⟨by simp [s5SortItems, hl', hl], ?_, hpw'⟩
    simp only [s5SortItems, hms', hms, Multiset.cons_coe]


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum


private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in


private def s5EndCap (b_cur c_in : List S5Item) : ℕ :=
  let eb0 := (b_cur.headD ⟨3, []⟩).deg - 3
  let ec0 := (c_in.headD ⟨3, []⟩).deg - 3
  let max_ec := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let max_eb := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  min eb0 max_ec + min ec0 max_eb


private def s5DiagPrefix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, rem => min a rem :: s5DiagPrefix rest (rem - min a rem)


private lemma s5DiagPrefix_length : ∀ (L : List ℕ) (rem : ℕ), (s5DiagPrefix L rem).length = L.length
  | [], _ => rfl
  | _ :: rest, rem => by simp [s5DiagPrefix, s5DiagPrefix_length rest]


private lemma s5DiagPrefix_props :
    ∀ (L : List ℕ) (rem : ℕ),
      (s5DiagPrefix L rem).length = L.length ∧
      (∀ i (hi : i < L.length), (s5DiagPrefix L rem)[i]'(by rw [s5DiagPrefix_length]; exact hi) ≤ L[i]'hi) ∧
      (s5DiagPrefix L rem).sum = min rem L.sum ∧
      (L.sum ≤ rem → s5DiagPrefix L rem = L)
  | [], rem => by simp [s5DiagPrefix]
  | a :: rest, rem => by
    rcases s5DiagPrefix_props rest (rem - min a rem) with ⟨hl, hle, hsum, hfull⟩
    refine ⟨by simp [s5DiagPrefix, hl], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [s5DiagPrefix]
      | succ k => simpa [s5DiagPrefix] using hle k (by simp at hi; omega)
    · simp only [s5DiagPrefix, List.sum_cons, hsum]; omega
    · intro hge
      simp only [List.sum_cons] at hge
      have hmin : min a rem = a := Nat.min_eq_left (by omega)
      rw [hmin] at hfull
      rw [s5DiagPrefix, hmin, hfull (by omega)]


private def s5DiagCaps (b_cur c_in : List S5Item) : List ℕ :=
  (b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))


private lemma s5_sum_tail_deg_eq_zero :
    ∀ (m : ℕ) (La : List S5Item) (ua va : List ℕ)
      (_ : La.length = m) (_ : ua.length = m) (_ : va.length = m),
      (∀ i (hi : i < m), 2 + ua[i]'(by omega) + va[i]'(by omega) = (La[i]'(by omega)).deg) →
      2 * m + ua.sum + va.sum = (La.map S5Item.deg).sum
  | 0, La, ua, va, h1, h2, h3, _ => by
    cases La <;> cases ua <;> cases va <;> simp at h1 h2 h3 ⊢
  | m + 1, La, ua, va, h1, h2, h3, hp => by
    cases La with | nil => simp at h1 | cons b Lb =>
    cases ua with | nil => simp at h2 | cons ub ub' =>
    cases va with | nil => simp at h3 | cons vb vb' =>
    have hp0 := hp 0 (by omega); simp at hp0
    have hpr := s5_sum_tail_deg_eq_zero m Lb ub' vb' (by simp at h1; omega) (by simp at h2; omega)
      (by simp at h3; omega) (fun i hi => by simpa using hp (i + 1) (by omega))
    simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_sum_tail_deg_eq :
    ∀ (n : ℕ) (L : List S5Item) (u v : List ℕ) (k x : ℕ)
      (_ : L.length = n) (_ : u.length = n) (_ : v.length = n) (_ : k < n),
      (∀ i (hi : i < n), 2 + u[i]'(by omega) + (if i = k then x else 0) + v[i]'(by omega) =
        (L[i]'(by omega)).deg) →
      2 * n + u.sum + x + v.sum = (L.map S5Item.deg).sum
  | 0, _, _, _, _, _, _, _, _, hk', _ => by omega
  | n + 1, L', u', v', k', x, hL', hu', hv', hk', hpt' => by
    cases L' with | nil => simp at hL' | cons a Lr =>
    cases u' with | nil => simp at hu' | cons ua ur =>
    cases v' with | nil => simp at hv' | cons va vr =>
    have h0 := hpt' 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    by_cases hk0 : k' = 0
    · subst hk0
      simp only [↓reduceIte] at h0
      have hr := s5_sum_tail_deg_eq_zero n Lr ur vr (by simp at hL'; omega) (by simp at hu'; omega)
        (by simp at hv'; omega)
        (fun i hi => by have := hpt' (i + 1) (by omega); simp at this; exact this)
      simp only [List.map_cons, List.sum_cons]; omega
    · simp only [if_neg (Ne.symm hk0), add_zero] at h0
      have hr := s5_sum_tail_deg_eq n Lr ur vr (k' - 1) x (by simp at hL'; omega)
        (by simp at hu'; omega) (by simp at hv'; omega) (by omega) (fun i hi => by
          have := hpt' (i + 1) (by omega)
          have hiff : (i + 1 = k') ↔ (i = k' - 1) := by omega
          simpa [hiff] using this)
      simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_fin_exists_max :
    ∀ (n : ℕ) (_ : 1 ≤ n) (f : Fin n → ℕ),
      ∃ j : Fin n, ∀ i : Fin n, f i ≤ f j := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ f
    by_cases hk : k = 0
    · subst hk
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi0 : i = ⟨0, by omega⟩ := by ext; omega
      rw [hi0]
    · rcases ih (by omega) (fun i : Fin k => f i.castSucc) with ⟨j0, hj0⟩
      by_cases hcmp : f j0.castSucc ≤ f (Fin.last k)
      · refine ⟨Fin.last k, fun i => ?_⟩
        by_cases hil : i.val = k
        · have : i = Fin.last k := by ext; exact hil
          rw [this]
        · exact le_trans (hj0 ⟨i.val, by omega⟩) hcmp
      · refine ⟨j0.castSucc, fun i => ?_⟩
        by_cases hil : i.val = k
        · have : i = Fin.last k := by ext; exact hil
          rw [this]; omega
        · exact hj0 ⟨i.val, by omega⟩


private lemma s5_diag_dom_arith (b0 c0 bi ci di rem0 rbe rcs : ℕ)
    (ie is_ : Bool)
    (hb0 : 3 ≤ b0) (hc0 : 3 ≤ c0) (hbi : 2 ≤ bi) (hci : 2 ≤ ci)
    (hbi_le : bi ≤ b0) (hci_le : ci ≤ c0)
    (hrem0_le : rem0 ≤ min (b0 - 3) (c0 - 3))
    (hrb_le : bi - 2 - di ≤ rbe) (hrc_le : ci - 2 - di ≤ rcs)
    (hfull_or : 0 < rem0 → bi - 2 - di = 0 ∨ ci - 2 - di = 0)
    (hie : ie = true → bi - 2 - di = rbe)
    (his : is_ = true → ci - 2 - di = rcs) :
    let d_end := min rem0 rbe
    let d_start := min (rem0 - d_end) rcs
    let d_00 := rem0 - d_end - d_start
    let eb0 := b0 - 3 - d_00 - d_start
    let ec0 := c0 - 3 - d_00 - d_end
    (bi - 2 - di - (if ie = true then d_end else 0)) +
      (ci - 2 - di - (if is_ = true then d_start else 0)) ≤ eb0 + ec0 + 2 := by
  intro d_end d_start d_00 eb0 ec0
  have hrb_ub : bi - 2 - di ≤ b0 - 2 := by omega
  have hrc_ub : ci - 2 - di ≤ c0 - 2 := by omega
  by_cases hrem0 : rem0 = 0
  · have hd1 : d_end = 0 := by dsimp only [d_end]; omega
    have hd2 : d_start = 0 := by dsimp only [d_start]; omega
    have hd3 : d_00 = 0 := by dsimp only [d_00]; omega
    dsimp only [eb0, ec0]; rw [hd1, hd2, hd3]; split_ifs <;> omega
  · rcases hfull_or (by omega) with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, zero_add]
      by_cases his_t : is_ = true
      · have hreq := his his_t
        rw [if_pos his_t, hreq]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
      · rw [if_neg his_t, Nat.sub_zero]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
    · rw [h0]; simp only [Nat.zero_sub, add_zero]
      by_cases hie_t : ie = true
      · have hreq := hie hie_t
        rw [if_pos hie_t, hreq]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
      · rw [if_neg hie_t, Nat.sub_zero]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega


private lemma s5_diag_all_dom_bounds {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hM2 hblen; omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hM2 hclen; omega)).deg)
    (d_00 d_start d_end rem0 eb0 ec0 : ℕ) (js je : Fin (M - 1))
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1)
    (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (rem_b rem_c : Fin (M - 1) → ℕ)
    (hrem_b_eq : ∀ i : Fin (M - 1),
      rem_b i = (b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega))
    (hrem_c_eq : ∀ i : Fin (M - 1),
      rem_c i = (c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega))
    (hje_max : ∀ i : Fin (M - 1), rem_b i ≤ rem_b je)
    (hjs_max : ∀ i : Fin (M - 1), rem_c i ≤ rem_c js)
    (hrem0_le : rem0 ≤ min ((b_cur[0]'(by clear * - hM2 hblen; omega)).deg - 3)
      ((c_in[0]'(by clear * - hM2 hclen; omega)).deg - 3))
    (hd_end : d_end = min rem0 (rem_b je))
    (hd_start : d_start = min (rem0 - d_end) (rem_c js))
    (hd_00 : d_00 = rem0 - d_end - d_start)
    (heb0 : eb0 = (b_cur[0]'(by clear * - hM2 hblen; omega)).deg - 3 - d_00 - d_start)
    (hec0 : ec0 = (c_in[0]'(by clear * - hM2 hclen; omega)).deg - 3 - d_00 - d_end)
    (hrem_split : d_00 + d_start + d_end = rem0)
    (heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0))
    (hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(by clear * - hi hecl; omega) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0))
    (hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0) :
    (0 < d_start → 0 < d_end → js ≠ je) ∧
    (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) = 0 ∨ ec_int[i]'(by clear * - hi hecl; omega) = 0) ∧
    (0 < d_00 → ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) + ec_int[i]'(by clear * - hi hecl; omega) ≤ eb0 + ec0) ∧
    (∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) + ec_int[i]'(by clear * - hi hecl; omega) ≤ eb0 + ec0 + 2) := by
  have _ := sr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hds hde heq
    have hrem_pos : 0 < rem0 := by clear * - hd_end hde; omega
    have hrb_pos : 0 < rem_b je := by clear * - hd_end hde; omega
    have hrc_pos : 0 < rem_c js := by clear * - hd_start hds; omega
    rw [heq] at hrc_pos
    rcases hfull_zero je hrem_pos with h0 | h0 <;> (clear * - hrb_pos hrc_pos h0; omega)
  · intro hpos i hi
    have hrem_pos : 0 < rem0 := by clear * - hpos hrem_split; omega
    rw [heb_get i hi, hec_get i hi]
    rcases hfull_zero ⟨i, hi⟩ hrem_pos with h0 | h0
    · left; rw [h0]; simp
    · right; rw [h0]; simp
  · intro hd00_pos i hi
    rw [heb_get i hi, hec_get i hi]
    have hrem_pos : 0 < rem0 := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have hrb_le : rem_b ⟨i, hi⟩ ≤ rem_b je := hje_max ⟨i, hi⟩
    have hrc_le : rem_c ⟨i, hi⟩ ≤ rem_c js := hjs_max ⟨i, hi⟩
    have hde_eq : d_end = rem_b je := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have hds_eq : d_start = rem_c js := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have heb0_ge : rem_b je ≤ eb0 := by clear * - heb0 hrem_split hrem0_le hde_eq hds_eq; omega
    have hec0_ge : rem_c js ≤ ec0 := by clear * - hec0 hrem_split hrem0_le hde_eq hds_eq; omega
    rcases hfull_zero ⟨i, hi⟩ hrem_pos with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, zero_add]
      have h1 : rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) ≤ rem_c js :=
        le_trans (Nat.sub_le _ _) hrc_le
      clear * - h1 hec0_ge; omega
    · rw [h0]; simp only [Nat.zero_sub, add_zero]
      have h1 : rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) ≤ rem_b je :=
        le_trans (Nat.sub_le _ _) hrb_le
      clear * - h1 heb0_ge; omega
  · intro i hi
    have hib : i + 1 < b_cur.length := by clear * - hi hblen; omega
    have hic : i + 1 < c_in.length := by clear * - hi hclen; omega
    have hid : i < d_int.length := by clear * - hi hdil; omega
    rw [heb_get i hi, hec_get i hi]
    have hbi_le : (b_cur[i + 1]'hib).deg ≤ (b_cur[0]'(by clear * - hM2 hblen; omega)).deg :=
      list_pairwise_ge_getElem hbpw (Nat.succ_pos i) hib
    have hci_le : (c_in[i + 1]'hic).deg ≤ (c_in[0]'(by clear * - hM2 hclen; omega)).deg :=
      list_pairwise_ge_getElem hcpw (Nat.succ_pos i) hic
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hrb_i := hrem_b_eq ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c_eq ⟨i, hi⟩; dsimp only at hrc_i
    have hres := s5_diag_dom_arith
      (b_cur[0]'(by clear * - hM2 hblen; omega)).deg (c_in[0]'(by clear * - hM2 hclen; omega)).deg
      (b_cur[i + 1]'hib).deg (c_in[i + 1]'hic).deg
      (d_int[i]'hid) rem0 (rem_b je) (rem_c js)
      (decide (i = je.val)) (decide (i = js.val))
      hb0 hc0 hbi2 hci2 hbi_le hci_le hrem0_le
      (hrb_i ▸ hje_max ⟨i, hi⟩) (hrc_i ▸ hjs_max ⟨i, hi⟩)
      (fun hpos => by
        rcases hfull_zero ⟨i, hi⟩ hpos with h0 | h0
        · left; rw [← hrb_i]; exact h0
        · right; rw [← hrc_i]; exact h0)
      (fun h => by
        rw [← hrb_i]; exact congrArg rem_b (Fin.ext (of_decide_eq_true h)))
      (fun h => by
        rw [← hrc_i]; exact congrArg rem_c (Fin.ext (of_decide_eq_true h)))
    dsimp only at hres
    rw [← hd_end, ← hd_start, ← hd_00, ← heb0, ← hec0, ← hrb_i, ← hrc_i] at hres
    simpa only [decide_eq_true_eq] using hres


private lemma s5_diag_all_dom {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have h0b : 0 < b_cur.length := by clear * - hM2 hblen; omega
  have h0c : 0 < c_in.length := by clear * - hM2 hclen; omega
  have hb_cons : b_cur = (b_cur[0]'h0b) :: b_cur.tail := by
    cases b_cur with | nil => simp at h0b | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'h0c) :: c_in.tail := by
    cases c_in with | nil => simp at h0c | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'h0b := by
    cases b_cur with | nil => simp at h0b | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'h0c := by
    cases c_in with | nil => simp at h0c | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) =
        min ((b_cur[i + 1]'(by clear * - hi hblen; omega)).deg - 2)
            ((c_in[i + 1]'(by clear * - hi hclen; omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  obtain ⟨d_int, hd_int⟩ : ∃ l, l = s5DiagPrefix (s5DiagCaps b_cur c_in) sr := ⟨_, rfl⟩
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum, hdifull⟩
  rw [← hd_int] at hdil0 hdisum hdifull
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdile' : ∀ i (hi : i < M - 1),
      d_int[i]'(by clear * - hi hdil; omega) ≤
        (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) := by
    intro i hi
    have h := hdile i (by clear * - hi hcaps_len; omega)
    have heq : (s5DiagPrefix (s5DiagCaps b_cur c_in) sr)[i]'(by rw [s5DiagPrefix_length, hcaps_len]; exact hi) =
        d_int[i]'(by clear * - hi hdil; omega) := by subst hd_int; rfl
    rwa [heq] at h
  obtain ⟨rem_b, hrem_b⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega) := ⟨_, fun _ => rfl⟩
  obtain ⟨rem_c, hrem_c⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2 -
        d_int[i.val]'(by clear * - i hdil; omega) := ⟨_, fun _ => rfl⟩
  rcases s5_fin_exists_max (M - 1) (by clear * - hM2; omega) rem_b with ⟨je, hje_max⟩
  rcases s5_fin_exists_max (M - 1) (by clear * - hM2; omega) rem_c with ⟨js, hjs_max⟩
  obtain ⟨rem0, hrem0⟩ : ∃ v, v = sr - d_int.sum := ⟨_, rfl⟩
  have hrem0_le : rem0 ≤ min ((b_cur[0]'h0b).deg - 3) ((c_in[0]'h0c).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    rw [hrem0, hdisum, hcaps_sum]; clear * - hall; omega
  obtain ⟨d_end, hd_end⟩ : ∃ v, v = min rem0 (rem_b je) := ⟨_, rfl⟩
  obtain ⟨d_start, hd_start⟩ : ∃ v, v = min (rem0 - d_end) (rem_c js) := ⟨_, rfl⟩
  obtain ⟨d_00, hd_00⟩ : ∃ v, v = rem0 - d_end - d_start := ⟨_, rfl⟩
  obtain ⟨eb0, heb0⟩ : ∃ v, v = (b_cur[0]'h0b).deg - 3 - d_00 - d_start := ⟨_, rfl⟩
  obtain ⟨ec0, hec0⟩ : ∃ v, v = (c_in[0]'h0c).deg - 3 - d_00 - d_end := ⟨_, rfl⟩
  obtain ⟨eb_int, heb_int⟩ : ∃ l, l = List.ofFn (fun i : Fin (M - 1) =>
    rem_b i - (if i.val = je.val then d_end else 0)) := ⟨_, rfl⟩
  obtain ⟨ec_int, hec_int⟩ : ∃ l, l = List.ofFn (fun i : Fin (M - 1) =>
    rem_c i - (if i.val = js.val then d_start else 0)) := ⟨_, rfl⟩
  have hebl : eb_int.length = M - 1 := by rw [heb_int, List.length_ofFn]
  have hecl : ec_int.length = M - 1 := by rw [hec_int, List.length_ofFn]
  have heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(by clear * - hi hebl; omega) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) := by
    intro i hi; simp only [heb_int, List.getElem_ofFn]
  have hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(by clear * - hi hecl; omega) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) := by
    intro i hi; simp only [hec_int, List.getElem_ofFn]
  have hrem_split : d_00 + d_start + d_end = rem0 := by
    clear * - hd_00 hd_start hd_end; omega
  have hd_tot : d_00 + d_start + d_end + d_int.sum = sr := by
    have hle : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    clear * - hrem_split hrem0 hle; omega
  have hb0_le : d_00 + d_start ≤ (b_cur[0]'h0b).deg - 3 := by
    clear * - hrem_split hrem0_le; omega
  have hc0_le : d_00 + d_end ≤ (c_in[0]'h0c).deg - 3 := by
    clear * - hrem_split hrem0_le; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hi hdil; omega) + (if i = je.val then d_end else 0) +
        eb_int[i]'(by clear * - hi hebl; omega) = (b_cur[i + 1]'(by clear * - hi hblen; omega)).deg ∧
      2 + d_int[i]'(by clear * - hi hdil; omega) + (if i = js.val then d_start else 0) +
        ec_int[i]'(by clear * - hi hecl; omega) = (c_in[i + 1]'(by clear * - hi hclen; omega)).deg := by
    intro i hi
    have hib : i + 1 < b_cur.length := by clear * - hi hblen; omega
    have hic : i + 1 < c_in.length := by clear * - hi hclen; omega
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hdle := hdile' i hi
    rw [hcaps_get i hi] at hdle
    rw [heb_get i hi, hec_get i hi]
    have hrb_i := hrem_b ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c ⟨i, hi⟩; dsimp only at hrc_i
    constructor
    · by_cases hie : i = je.val
      · have hde_le : d_end ≤ rem_b ⟨i, hi⟩ := by
          have heq : (⟨i, hi⟩ : Fin (M - 1)) = je := Fin.ext hie
          rw [heq, hd_end]; exact Nat.min_le_right _ _
        rw [if_pos hie]; clear * - hbi2 hdle hde_le hrb_i; omega
      · rw [if_neg hie]; clear * - hbi2 hdle hrb_i; omega
    · by_cases his : i = js.val
      · have hds_le : d_start ≤ rem_c ⟨i, hi⟩ := by
          have heq : (⟨i, hi⟩ : Fin (M - 1)) = js := Fin.ext his
          rw [heq, hd_start]; exact Nat.min_le_right _ _
        rw [if_pos his]; clear * - hci2 hdle hds_le hrc_i; omega
      · rw [if_neg his]; clear * - hci2 hdle hrc_i; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int je.val d_end
      (by simp [hblen]) hdil hebl je.isLt
      (fun i hi => by rw [List.getElem_tail]; exact (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'h0b).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    clear * - ht hsp hd_tot hb0 hb0_le heb0 hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int js.val d_start
      (by simp [hclen]) hdil hecl js.isLt
      (fun i hi => by rw [List.getElem_tail]; exact (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'h0c).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    clear * - ht hsp hd_tot hc0 hc0_le hec0 hM2; omega
  have hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0 := by
    intro i hpos
    have hfull : (s5DiagCaps b_cur c_in).sum ≤ sr := by
      rw [hrem0, hdisum] at hpos; clear * - hpos; omega
    have hdi_eq : d_int[i.val]'(by clear * - i hdil; omega) =
        min ((b_cur[i.val + 1]'(by clear * - i hblen; omega)).deg - 2)
            ((c_in[i.val + 1]'(by clear * - i hclen; omega)).deg - 2) := by
      have hf : d_int = s5DiagCaps b_cur c_in := hdifull hfull
      have heq : d_int[i.val]'(by clear * - i hdil; omega) =
          (s5DiagCaps b_cur c_in)[i.val]'(by clear * - i hcaps_len; omega) := by
        subst hf; rfl
      rw [heq, hcaps_get i.val i.isLt]
    have hrb_i := hrem_b i; have hrc_i := hrem_c i
    clear * - hrb_i hrc_i hdi_eq; omega
  rcases s5_diag_all_dom_bounds b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      d_00 d_start d_end rem0 eb0 ec0 js je d_int eb_int ec_int hdil hebl hecl
      rem_b rem_c hrem_b hrem_c hje_max hjs_max hrem0_le hd_end hd_start hd_00 heb0 hec0
      hrem_split heb_get hec_get hfull_zero with ⟨hjs_ne_je, hfull_or, hdom_d00, hdom_all⟩
  exact ⟨d_00, d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
    hdil, hebl, hecl, hd_tot,
    by clear * - heb0 hb0 hb0_le; omega,
    by clear * - hec0 hc0 hc0_le; omega,
    hpt, hbsum, hcsum, hjs_ne_je, hfull_or, hdom_d00, hdom_all⟩


private lemma s5InsertItem_lex_pw (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise (fun a b : S5Item => a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)) L) :
    List.Pairwise (fun a b : S5Item => a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)) (s5InsertItem x L) := by
  induction L with
  | nil => exact List.pairwise_singleton _ _
  | cons hd tl ih =>
    simp only [s5InsertItem]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact h
      · have hhd := (List.pairwise_cons.mp hpw).1 z hzr; omega
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih (List.pairwise_cons.mp hpw).2⟩
      have hms := (s5InsertItem_props x tl (List.pairwise_cons.mp (hpw.imp (fun h' => by rcases h' with h' | ⟨h', _⟩ <;> omega))).2).2.1
      have hz' : z ∈ (x ::ₘ (tl : Multiset S5Item)) := by rw [← hms]; exact Multiset.mem_coe.mpr hz
      rcases Multiset.mem_cons.mp hz' with rfl | hzr
      · omega
      · exact (List.pairwise_cons.mp hpw).1 z (Multiset.mem_coe.mp hzr)


private lemma s5SortItems_lex_pw (L : List S5Item) :
    List.Pairwise (fun a b : S5Item => a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)) (s5SortItems L) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x r ih => exact s5InsertItem_lex_pw x (s5SortItems r) ih


private lemma s5OpsDF_eq_sum (L : List S5Op) : s5OpsDF L = (L.map s5OpDF).sum := by
  induction L with | nil => rfl | cons a r ih => simp [s5OpsDF, ih]


private lemma s5e1_s5OpsValid_iff (side : Bool) (L : List S5Op) :
    s5OpsValid side L ↔ ∀ op ∈ L, op.isW = side ∧ s5OpValid op := by
  induction L with
  | nil => simp [s5OpsValid]
  | cons op rest ih =>
    simp only [s5OpsValid, ih, List.mem_cons]
    constructor
    · rintro ⟨hs, hv, hr⟩ q (rfl | hq)
      · exact ⟨hs, hv⟩
      · exact hr q hq
    · intro h
      exact ⟨(h op (Or.inl rfl)).1, (h op (Or.inl rfl)).2, fun q hq => h q (Or.inr hq)⟩


private lemma s5e1_list_foldr_max_ge :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
  | [] => ⟨by simp, Or.inl rfl⟩
  | a :: rest => by
    rcases s5e1_list_foldr_max_ge rest with ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, Or.inr ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxr
      · simp
      · exact le_trans (h1 x hxr) (le_max_right _ _)
    · simp only [List.foldr_cons]
      by_cases h : a ≥ rest.foldr max 0
      · rw [max_eq_left h]; simp
      · rw [max_eq_right (le_of_not_ge h)]
        rcases h2 with rfl | hm
        · simp at h
        · exact List.mem_cons_of_mem _ hm


private lemma s5e1_list_cap_alloc (caps : List ℕ) (s : ℕ) (hs : s ≤ caps.sum) :
    ∃ (d : List ℕ) (_ : d.length = caps.length),
      (∀ i (hi : i < caps.length), d[i]'(by omega) ≤ caps[i]'hi) ∧
      d.sum = s := by
  rcases s5DiagPrefix_props caps s with ⟨hl, hle, hsum, _⟩
  exact ⟨s5DiagPrefix caps s, hl, fun i hi => hle i hi, hsum.trans (Nat.min_eq_left hs)⟩


private lemma s5e1_diag_path_ends_all {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let d_int := s5DiagPrefix (s5DiagCaps b_cur c_in) sr
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum0, _⟩
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdisum : d_int.sum = min sr (s5DcapInt b_cur c_in) := hdisum0.trans (by rw [hcaps_sum])
  let d_00 := sr - d_int.sum
  let eb0 := (b_cur[0]'(by omega)).deg - 3 - d_00
  let ec0 := (c_in[0]'(by omega)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by omega)).deg - 2 - d_int[i.val]'(by omega))
  have hd00_le : d_00 ≤ min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    dsimp only [d_00]; rw [hdisum]; clear * - hall; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(by omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    have hdle : d_int[i]'(by omega) ≤ (s5DiagCaps b_cur c_in)[i]'(by omega) := hdile i (by omega)
    rw [hcaps_get i hi] at hdle
    simp only [eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    constructor <;> (clear * - hbi2 hci2 hdle; omega)
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int 0 0
      (by simp [hblen]) hdil (by simp [eb_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [eb0, d_00] at *; clear * - ht hsp hds_le hb0 hd00_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil (by simp [ec_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [ec0, d_00] at *; clear * - ht hsp hds_le hc0 hd00_le hM2; omega
  refine ⟨d_00, 0, 0, ⟨0, by omega⟩, ⟨0, by omega⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int], Or.inr ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun hint => by dsimp only [d_00]; rw [hdisum, Nat.min_eq_left hint]; omega,
    by dsimp only [d_00]; rw [hdisum]; omega,
    by dsimp only [eb0]; clear * - hb0 hd00_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd00_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, fun h _ => by omega, ?_⟩
  intro hd00_0 i hi
  simp only [eb_int, ec_int, List.getElem_ofFn]
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  dsimp only [eb0, ec0]; rw [hd00_0]; clear * - hbi_le hci_le hb0 hc0; omega


private lemma s5e1_diag_path_ends_over_dom {M ks ke d_start d_end : ℕ}
    (b_cur c_in : List S5Item) (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hks : ks < M - 1) (hke : ke < M - 1)
    (hds_le : d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg)
    (hde_le : d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
      d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg)
    (i : ℕ) (hi : i < M - 1) :
    ((b_cur[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ke then d_end else 0) +
    ((c_in[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ks then d_start else 0) ≤
    ((b_cur[0]'(by omega)).deg - 3 - d_start) + ((c_in[0]'(by omega)).deg - 3 - d_end) + 2 := by
  have hbi2 : 2 ≤ (b_cur[i + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbi_le : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  have hbks2 : 2 ≤ (b_cur[ks + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hcke2 : 2 ≤ (c_in[ke + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbke_le : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hcks_le : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  by_cases hbc : (c_in[i + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg
  · by_cases hds0 : d_start = 0
    · rw [hds0]; clear * - hbi_le hci2 hbc hb0 hc0 hde_le; omega
    · by_cases hik : i < ks
      · have hcks_le_ci : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        clear * - hbi_le hcks_le_ci hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0; omega
      · have hbi_le_ks : (b_cur[i + 1]'(by omega)).deg ≤ (b_cur[ks + 1]'(by omega)).deg := by
          by_cases heq : ks = i
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        by_cases hde0 : d_end = 0
        · rw [hde0]; clear * - hbi_le_ks hcks_le hbi2 hci2 hbc hb0 hc0 hds_le hds0; omega
        · clear * - hbi_le_ks hcks_le hbke_le hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
  · by_cases hde0 : d_end = 0
    · rw [hde0]; clear * - hci_le hbi2 hbc hb0 hc0 hds_le; omega
    · by_cases hki : ke < i
      · have hci_le_cke : (c_in[i + 1]'(by omega)).deg ≤ (c_in[ke + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        by_cases hds0 : d_start = 0
        · rw [hds0]; clear * - hbke_le hci_le_cke hbi2 hci2 hbc hb0 hc0 hde_le hde0; omega
        · clear * - hbke_le hcks_le hci_le_cke hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
      · have hbke_le_i : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(by omega)).deg := by
          by_cases heq : i = ke
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        clear * - hci_le hbke_le_i hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hde0; omega


private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)


private lemma s5DcapAll_add_one_eq {M : ℕ} (b c : List S5Item) (hM1 : 1 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg) :
    s5DcapAll b c + 1 =
      (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
        (fun p => min p.1 p.2)).sum := by
  cases b with
  | nil => simp at hb; omega
  | cons b0 btl =>
    cases c with
    | nil => simp at hc; omega
    | cons c0 ctl =>
      simp only [s5DcapAll, s5DcapInt, List.headD_cons, List.tail_cons,
        List.map_cons, List.zip_cons_cons, List.sum_cons]
      have hzip : ((btl.map (fun it => it.deg - 2)).zip (ctl.map (fun it => it.deg - 2))).map
            (fun p => min p.1 p.2) =
          (btl.zip ctl).map (fun p => min (p.1.deg - 2) (p.2.deg - 2)) := by
        clear * -
        induction btl generalizing ctl with
        | nil => simp
        | cons x xs ih =>
          cases ctl with
          | nil => simp
          | cons y ys => simp [ih ys]
      rw [hzip]
      simp only [List.getElem_cons_zero] at hb0 hc0
      omega


private lemma s5e1_map_deg_sum_cons (L : List S5Item) (hpos : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hpos).deg + (L.tail.map S5Item.deg).sum := by
  cases L with
  | nil => simp at hpos
  | cons a r => simp


private lemma s5e1_diag_M3_Azero (b0 b1 b2 c0 c1 c2 : S5Item) {sr b₁ c₁ d1 d2 rB1 rB2 rem : ℕ}
    (hb0_3 : 3 ≤ b0.deg) (hc0_3 : 3 ≤ c0.deg) (_hb1_2 : 2 ≤ b1.deg) (_hb2_2 : 2 ≤ b2.deg)
    (_hc1_2 : 2 ≤ c1.deg) (hc2_2 : 2 ≤ c2.deg)
    (hcpw : (c0.deg ≥ c1.deg ∧ c0.deg ≥ c2.deg) ∧ c1.deg ≥ c2.deg)
    (hsum1 : b0.deg + (b1.deg + b2.deg) = 7 + sr + c₁)
    (hsum2 : b0.deg + (b1.deg + b2.deg) + b₁ = c0.deg + (c1.deg + c2.deg) + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hb1_eq : b1.deg = 2 + d1) (hc1_eq : c1.deg = 2 + d1 + rB1)
    (hb2_eq : b2.deg = 2 + d2) (hc2_eq : c2.deg = 2 + d2 + rB2)
    (hrem : rem = sr - d1 - d2) (hd12_le : d1 + d2 ≤ sr)
    (hend : d1 + d2 + (min (b0.deg - 3) (max rB1 rB2) + min (c0.deg - 3) 0) < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = 2) (_ : eb_int.length = 2) (_ : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = ([b0, b1, b2][0]'(by simp)).deg ∧
      3 + d_00 + d_end + ec0 = ([c0, c1, c2][0]'(by simp)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          ([b0, b1, b2][i + 1]'(by simp; omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          ([c0, c1, c2][i + 1]'(by simp; omega)).deg) ∧
      eb0 + eb_int.sum + 7 + sr = ([b0, b1, b2].map S5Item.deg).sum ∧
      ec0 + ec_int.sum + 7 + sr = ([c0, c1, c2].map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2), eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb0_eq : b0.deg - 3 = rem + c₁ := by clear * - hb1_eq hb2_eq hrem hd12_le hsum1 hb0_3; omega
  have hc0_eq : c0.deg - 3 + rB1 + rB2 = rem + b₁ := by
    clear * - hc1_eq hc2_eq hrem hd12_le hsum1 hsum2 hc0_3; omega
  have hmax_lt : max rB1 rB2 < rem := by clear * - hend hb0_eq hrem hd12_le; omega
  have hmin_le_b1 : min rB1 rB2 ≤ b₁ := by
    have hc2_le : c2.deg - 2 ≤ b₁ := by clear * - hsum1 hsum2 hsrb hcpw hc0_3 hc2_2; omega
    clear * - hc2_eq hc2_le; omega
  have hrem_le_sr : rem ≤ sr := by clear * - hrem; omega
  by_cases hge : rB1 ≥ rB2
  · obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB1 := ⟨_, rfl⟩
    obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB1 := ⟨_, rfl⟩
    obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 := ⟨_, rfl⟩
    have hcore : d00 + rB1 = rem ∧ 3 + d00 + rB1 + eb0 = b0.deg ∧ 3 + d00 + ec0 = c0.deg ∧
        rB2 ≤ eb0 + ec0 := by
      clear * - hge hmax_lt hmin_le_b1 hrem_le_sr hsrc hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
    refine ⟨d00, rB1, 0, ⟨0, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [0, rB2], eb0, ec0,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
    · simp only [List.getElem_cons_zero]; exact hcore.2.1
    · simp only [List.getElem_cons_zero, add_zero]; exact hcore.2.2.1
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, one_ne_zero, add_zero];
         clear * - hb1_eq hc1_eq hb2_eq hc2_eq; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hb1_eq hb2_eq hrem hd12_le; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hc1_eq hc2_eq hrem hd12_le; omega
    · intro _ h; omega
    · intro _ i hi; interval_cases i <;> exact Or.inl rfl
    · intro _ i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
  · obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB2 := ⟨_, rfl⟩
    obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB2 := ⟨_, rfl⟩
    obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 := ⟨_, rfl⟩
    have hcore : d00 + rB2 = rem ∧ 3 + d00 + rB2 + eb0 = b0.deg ∧ 3 + d00 + ec0 = c0.deg ∧
        rB1 ≤ eb0 + ec0 := by
      clear * - hge hmax_lt hmin_le_b1 hrem_le_sr hsrc hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
    refine ⟨d00, rB2, 0, ⟨1, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [rB1, 0], eb0, ec0,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
    · simp only [List.getElem_cons_zero]; exact hcore.2.1
    · simp only [List.getElem_cons_zero, add_zero]; exact hcore.2.2.1
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero];
         clear * - hb1_eq hc1_eq hb2_eq hc2_eq; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hb1_eq hb2_eq hrem hd12_le; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hc1_eq hc2_eq hrem hd12_le; omega
    · intro _ h; omega
    · intro _ i hi; interval_cases i <;> exact Or.inl rfl
    · intro _ i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)


private lemma s5_diag_M3_over (b_cur c_in : List S5Item) {sr b₁ c₁ : ℕ}
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hall : s5DcapAll b_cur c_in < sr)
    (hend : s5DcapInt b_cur c_in + s5EndCap b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = 2) (_ : eb_int.length = 2) (_ : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + 7 + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + 7 + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2), eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
  rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hbpw hcpw
  have hb0_3 : 3 ≤ b0.deg := hb0
  have hc0_3 : 3 ≤ c0.deg := hc0
  have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp)
  have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
  have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp)
  have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
  simp only [s5DcapAll, s5DcapInt, s5EndCap, List.headD_cons, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, add_zero] at hall hend
  obtain ⟨d1, hd1⟩ : ∃ x, x = min (b1.deg - 2) (c1.deg - 2) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ x, x = min (b2.deg - 2) (c2.deg - 2) := ⟨_, rfl⟩
  obtain ⟨rA1, hrA1⟩ : ∃ x, x = b1.deg - 2 - d1 := ⟨_, rfl⟩
  obtain ⟨rB1, hrB1⟩ : ∃ x, x = c1.deg - 2 - d1 := ⟨_, rfl⟩
  obtain ⟨rA2, hrA2⟩ : ∃ x, x = b2.deg - 2 - d2 := ⟨_, rfl⟩
  obtain ⟨rB2, hrB2⟩ : ∃ x, x = c2.deg - 2 - d2 := ⟨_, rfl⟩
  obtain ⟨rem, hrem⟩ : ∃ x, x = sr - d1 - d2 := ⟨_, rfl⟩
  have h1_lin : b1.deg = 2 + d1 + rA1 ∧ c1.deg = 2 + d1 + rB1 ∧ (rA1 = 0 ∨ rB1 = 0) ∧
      c1.deg - b1.deg = rB1 ∧ b1.deg - c1.deg = rA1 := by
    clear * - hd1 hrA1 hrB1 hb1_2 hc1_2; omega
  have h2_lin : b2.deg = 2 + d2 + rA2 ∧ c2.deg = 2 + d2 + rB2 ∧ (rA2 = 0 ∨ rB2 = 0) ∧
      c2.deg - b2.deg = rB2 ∧ b2.deg - c2.deg = rA2 := by
    clear * - hd2 hrA2 hrB2 hb2_2 hc2_2; omega
  rw [← hd1, ← hd2] at hall hend
  rw [h1_lin.2.2.2.1, h2_lin.2.2.2.1, h1_lin.2.2.2.2, h2_lin.2.2.2.2] at hend
  have hd12_le : d1 + d2 ≤ sr := by clear * - hall; omega
  have hmax0_rB : max rB1 (max rB2 0) = max rB1 rB2 := by omega
  have hmax0_rA : max rA1 (max rA2 0) = max rA1 rA2 := by omega
  rw [hmax0_rB, hmax0_rA] at hend
  by_cases hA_zero : rA1 = 0 ∧ rA2 = 0
  · exact s5e1_diag_M3_Azero b0 b1 b2 c0 c1 c2 hb0_3 hc0_3 hb1_2 hb2_2 hc1_2 hc2_2
      ⟨hcpw.1, hcpw.2.1⟩ hsum1 hsum2 hsrb hsrc (by clear * - h1_lin hA_zero; omega) h1_lin.2.1
      (by clear * - h2_lin hA_zero; omega) h2_lin.2.1 hrem hd12_le
      (by rw [hA_zero.1, hA_zero.2, max_self] at hend; exact hend)
  · by_cases hB_zero : rB1 = 0 ∧ rB2 = 0
    · have hsum1' : c0.deg + (c1.deg + c2.deg) = 7 + sr + b₁ := by clear * - hsum1 hsum2; omega
      have hsum2' : c0.deg + (c1.deg + c2.deg) + c₁ = b0.deg + (b1.deg + b2.deg) + b₁ := by clear * - hsum2; omega
      have hend' : d1 + d2 + (min (c0.deg - 3) (max rA1 rA2) + min (b0.deg - 3) 0) < sr := by
        rw [hB_zero.1, hB_zero.2, max_self] at hend; clear * - hend; omega
      rcases s5e1_diag_M3_Azero c0 c1 c2 b0 b1 b2 hc0_3 hb0_3 hc1_2 hc2_2 hb1_2 hb2_2
        ⟨hbpw.1, hbpw.2.1⟩ hsum1' hsum2' hsrc hsrb (by clear * - h1_lin hB_zero; omega) h1_lin.1
        (by clear * - h2_lin hB_zero; omega) h2_lin.1 hrem hd12_le hend' with
        ⟨d00, de, ds, je, js, di, eci, ebi, ec0, eb0, hdl, hecl, hebl, htot, hc0e, hb0e, hpt,
         hcs, hbs, hne, hfull, hdom0, hdom⟩
      exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl,
        by omega, hb0e, hc0e, fun i hi => ⟨(hpt i hi).2, (hpt i hi).1⟩, hbs, hcs,
        fun h1 h2 => (hne h2 h1).symm, fun h i hi => (hfull (by omega) i hi).symm,
        fun h i hi => by have := hdom0 h i hi; omega, fun i hi => by have := hdom i hi; omega⟩
    · by_cases hA1_pos : 0 < rA1
      · have hB1_z : rB1 = 0 := by clear * - h1_lin hA1_pos; omega
        have hB2_pos : 0 < rB2 := by clear * - hB_zero hB1_z; omega
        have hA2_z : rA2 = 0 := by clear * - h2_lin hB2_pos; omega
        obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB2 - rA1 := ⟨_, rfl⟩
        obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB2 := ⟨_, rfl⟩
        obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 - rA1 := ⟨_, rfl⟩
        have hb0_eq : b0.deg - 3 + rA1 = rem + c₁ := by
          clear * - hA2_z h1_lin h2_lin hrem hd12_le hsum1 hb0_3; omega
        have hc0_eq : c0.deg - 3 + rB2 = rem + b₁ := by
          clear * - hB1_z h1_lin h2_lin hrem hd12_le hsum1 hsum2 hc0_3; omega
        have hb0_ge_rB2 : rB2 ≤ b0.deg - 3 := by
          clear * - hA1_pos hB1_z hA2_z h1_lin h2_lin hbpw hcpw hb0_3; omega
        have hsum_lt : rB2 + rA1 < rem := by
          clear * - hend hb0_ge_rB2 hc0_eq hB1_z hA2_z hrem hd12_le; omega
        have hcore : d00 + rB2 + rA1 = rem ∧ 3 + d00 + rB2 + eb0 = b0.deg ∧ 3 + d00 + rA1 + ec0 = c0.deg := by
          clear * - hsum_lt hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
        refine ⟨d00, rB2, rA1, ⟨1, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [0, 0], eb0, ec0,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
        · simp only [List.getElem_cons_zero]; exact hcore.2.1
        · simp only [List.getElem_cons_zero]; exact hcore.2.2
        · intro i hi; interval_cases i <;>
            (simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero];
             clear * - h1_lin h2_lin hB1_z hA2_z; omega)
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hB1_z hA2_z hrem hd12_le; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hB1_z hA2_z hrem hd12_le; omega
        · intro _ _ h; simp at h
        · intro _ i hi; interval_cases i <;> exact Or.inl rfl
        · intro _ i hi; interval_cases i <;> simp
        · intro i hi; interval_cases i <;> simp
      · have hA1_z : rA1 = 0 := by omega
        have hA2_pos : 0 < rA2 := by clear * - hA_zero hA1_z; omega
        have hB2_z : rB2 = 0 := by clear * - h2_lin hA2_pos; omega
        have hB1_pos : 0 < rB1 := by clear * - hB_zero hB2_z; omega
        obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB1 - rA2 := ⟨_, rfl⟩
        obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB1 := ⟨_, rfl⟩
        obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 - rA2 := ⟨_, rfl⟩
        have hb0_eq : b0.deg - 3 + rA2 = rem + c₁ := by
          clear * - hA1_z h1_lin h2_lin hrem hd12_le hsum1 hb0_3; omega
        have hc0_eq : c0.deg - 3 + rB1 = rem + b₁ := by
          clear * - hB2_z h1_lin h2_lin hrem hd12_le hsum1 hsum2 hc0_3; omega
        have hnot_both : ¬ (b0.deg - 3 < rB1 ∧ c0.deg - 3 < rA2) := by
          clear * - hA1_z hB2_z h1_lin h2_lin hbpw hcpw hb0_3 hc0_3 hb1_2 hb2_2 hc1_2 hc2_2; omega
        have hsum_lt : rB1 + rA2 < rem := by
          clear * - hend hnot_both hb0_eq hc0_eq hA1_z hB2_z hrem hd12_le; omega
        have hcore : d00 + rB1 + rA2 = rem ∧ 3 + d00 + rB1 + eb0 = b0.deg ∧ 3 + d00 + rA2 + ec0 = c0.deg := by
          clear * - hsum_lt hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
        refine ⟨d00, rB1, rA2, ⟨0, by decide⟩, ⟨1, by decide⟩, [d1, d2], [0, 0], [0, 0], eb0, ec0,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
        · simp only [List.getElem_cons_zero]; exact hcore.2.1
        · simp only [List.getElem_cons_zero]; exact hcore.2.2
        · intro i hi; interval_cases i <;>
            (simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero];
             clear * - h1_lin h2_lin hA1_z hB2_z; omega)
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hA1_z hB2_z hrem hd12_le; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hA1_z hB2_z hrem hd12_le; omega
        · intro _ _ h; simp at h
        · intro _ i hi; interval_cases i <;> exact Or.inl rfl
        · intro _ i hi; interval_cases i <;> simp
        · intro i hi; interval_cases i <;> simp


private lemma s5e1_diag_originA1_over_int {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in)
    (hint_lt : s5DcapInt b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) := by
  have hM2 : 2 ≤ M := by omega
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = L_ec.foldr max 0 := by
    simpa [L_ec, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = L_eb.foldr max 0 := by
    simpa [L_eb, List.getElem_tail] using hke_eq
  obtain ⟨ds, hds_def⟩ : ∃ x, x = min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(by omega)).deg - 3) (L_ec.foldr max 0)) := ⟨_, rfl⟩
  obtain ⟨de, hde_def⟩ : ∃ x, x = (sr - s5DcapInt b_cur c_in) - ds := ⟨_, rfl⟩
  have hds_le : ds ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      ds ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg := by
    have h1 := hds_def; rw [← hks_v] at h1; clear * - h1; omega
  have hde_le : de ≤ (c_in[0]'(by omega)).deg - 3 ∧
      de ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg := by
    have h0 := hend; simp only [s5EndCap, hhd_b, hhd_c] at h0
    have h1 := hds_def
    have hks_v' : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg =
        ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0 := hks_v
    have hke_v' : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg =
        ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0 := hke_v
    rw [← hks_v', ← hke_v'] at h0; rw [← hks_v] at h1
    clear * - h0 h1 hde_def; omega
  have htot_sr : ds + de + s5DcapInt b_cur c_in = sr := by
    clear * - hds_def hde_def hint_lt; omega
  let d_int := s5DiagCaps b_cur c_in
  have hdil_d : d_int.length = M - 1 := hcaps_len
  obtain ⟨eb0, heb0_def⟩ : ∃ x, x = (b_cur[0]'(by omega)).deg - 3 - ds := ⟨_, rfl⟩
  obtain ⟨ec0, hec0_def⟩ : ∃ x, x = (c_in[0]'(by omega)).deg - 3 - de := ⟨_, rfl⟩
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by clear * - hblen i; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil_d i; omega) -
      (if i.val = ke then de else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by clear * - hclen i; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil_d i; omega) -
      (if i.val = ks then ds else 0))
  have hebl : eb_int.length = M - 1 := by simp [eb_int]
  have hecl : ec_int.length = M - 1 := by simp [ec_int]
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil_d hi; omega) + (if i = ke then de else 0) +
          eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil_d hi; omega) + (if i = ks then ds else 0) +
          ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    constructor <;> split_ifs with h <;> (try subst h) <;> (clear * - hbi2 hci2 hds_le hde_le; omega)
  have hb0_eq : 3 + ds + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg := by
    clear * - hb0 hds_le heb0_def; omega
  have hc0_eq : 3 + de + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg := by
    clear * - hc0 hde_le hec0_def; omega
  have hbsum : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke de
      (by simp [hblen]) hdil_d hebl hke_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega)
    have hds_s : d_int.sum = s5DcapInt b_cur c_in := rfl
    rw [hds_s] at ht
    generalize eb_int.sum = E_b at ht ⊢
    clear * - ht hsp hb0_eq htot_sr hsum1 hM2; omega
  have hcsum : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks ds
      (by simp [hclen]) hdil_d hecl hks_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega)
    have hds_s : d_int.sum = s5DcapInt b_cur c_in := rfl
    rw [hds_s] at ht
    generalize ec_int.sum = E_c at ht ⊢
    clear * - ht hsp hc0_eq htot_sr hsum1 hsum2 hM2; omega
  refine ⟨0, ds, de, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil_d, hebl, hecl, by change 0 + ds + de + s5DcapInt b_cur c_in = sr; omega,
    by simpa using hb0_eq, by simpa using hc0_eq,
    hpt, hbsum, hcsum, ?_, ?_, fun h => by omega, ?_, fun _ => rfl⟩
  · intro h1 h2 heq
    have hval : ks = ke := congrArg Fin.val heq
    subst hval; clear * - h1 h2 hds_le hde_le; omega
  · intro _ i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    by_cases hle : (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg
    · left; clear * - hle hbi2 hci2; omega
    · right; clear * - hle hbi2 hci2; omega
  · intro i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi, heb0_def, hec0_def]
    exact s5e1_diag_path_ends_over_dom b_cur c_in hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hks_m hke_m hds_le hde_le i hi


private lemma s5_diag_originA1_dom {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁)) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) := by
  have hM2 : 2 ≤ M := by omega
  by_cases hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in
  · by_cases hint : sr ≤ s5DcapInt b_cur c_in
    · have hall : sr ≤ s5DcapAll b_cur c_in := by simp only [s5DcapAll]; omega
      rcases s5e1_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
        ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, _, hall_z, hint_z, hsum,
         hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
      rcases hall_z hall with ⟨rfl, rfl⟩
      have hd0 : d_00 = 0 := hint_z hint
      subst hd0
      exact ⟨0, 0, 0, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hsum, hb0e, hc0e, hpt,
        by omega, by omega, hne, fun h => by omega, fun h => by omega, hdom rfl, fun _ => rfl⟩
    · exact s5e1_diag_originA1_over_int b_cur c_in hM3 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
        hsum1 hsum2 hend (by omega)
  · by_cases hall : sr ≤ s5DcapAll b_cur c_in
    · rcases s5_diag_all_dom b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
        ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
         hbs, hcs, hne, hfull, hdom0, hdom⟩
      exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
        by omega, by omega, hne, hfull, hdom0, hdom, fun h => (hend h).elim⟩
    · rcases hsr with h1 | h2 | ⟨hM3_eq, hsrb, hsrc⟩
      · exact (hend h1).elim
      · exact (hall h2).elim
      · subst hM3_eq
        rcases s5_diag_M3_over b_cur c_in hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hsum1 hsum2
          hsrb hsrc (by omega) (by omega) with
          ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
           hbs, hcs, hne, hfull, hdom0, hdom⟩
        exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
          by omega, by omega, hne, hfull, hdom0, hdom, fun h => (hend h).elim⟩


private lemma s5_hub_swap_diag {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hall : sr ≤ s5DcapAll b_cur c_in)
    (k : ℕ) (hk1 : 1 ≤ k) (hkM : k < M) (hbk3 : 3 ≤ (b_cur[k]'(by omega)).deg)
    (hbk_le_0 : (b_cur[k]'(by omega)).deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg) :
    let b_sw := (b_cur.set 0 (b_cur[k]'(by omega))).set k (b_cur[0]'(by clear * - hblen hM3; omega))
    ∃ (d_00 d_end : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      b_sw.length = M ∧
      (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      b_sw[0]'(by simp [b_sw, hblen]; omega) = b_cur[k]'(by omega) ∧
      b_sw[k]'(by simp [b_sw, hblen]; omega) = b_cur[0]'(by clear * - hblen hM3; omega) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ k → b_sw[i]'(by simp [b_sw, hblen]; omega) = b_cur[i]'(by omega)) ∧
      d_00 + d_end + d_int.sum = sr ∧
      3 + d_00 + eb0 = (b_sw[0]'(by simp [b_sw, hblen]; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = k - 1 then d_end else 0) + eb_int[i]'(by omega) =
          (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + d_int[i]'(by omega) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      ((b_cur[k]'(by omega)).deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg →
        d_00 + d_end ≤ min ((b_cur[0]'(by clear * - hblen hM3; omega)).deg - 3) ((c_in[0]'(by clear * - hclen hM3; omega)).deg - 3)) := by
  intro b_sw
  have hbsw_len : b_sw.length = M := by simp [b_sw, hblen]
  have hbsw_0 : b_sw[0]'(by omega) = b_cur[k]'(by omega) := by
    dsimp only [b_sw]
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hbsw_k : b_sw[k]'(by omega) = b_cur[0]'(by omega) := by
    dsimp only [b_sw]; rw [List.getElem_set_self]
  have hbsw_other : ∀ i (hi : i < M), i ≠ 0 → i ≠ k → b_sw[i]'(by omega) = b_cur[i]'(by omega) := by
    intro i hi h0 hk; dsimp only [b_sw]
    rw [List.getElem_set_ne (Ne.symm hk), List.getElem_set_ne (Ne.symm h0)]
  have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
    have hperm : b_sw.Perm b_cur := by
      have h1 : b_sw = b_cur.swap 0 k := by
        apply List.ext_getElem (by simp [hbsw_len, hblen])
        intro i hi1 hi2
        by_cases hi0 : i = 0
        · subst hi0; rw [hbsw_0, List.getElem_swap_left]; simp [hblen, hkM]
        · by_cases hik : i = k
          · subst hik; rw [hbsw_k, List.getElem_swap_right]; simp [hblen]; omega
          · rw [hbsw_other i (by omega) hi0 hik, List.getElem_swap_of_ne hi0 hik]
      rw [h1]; exact List.swap_perm b_cur 0 k
    exact Multiset.coe_eq_coe.mpr hperm
  obtain ⟨A, hA⟩ : ∃ x, x = (b_cur[k]'(by omega)).deg - 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = (c_in[0]'(by omega)).deg - 3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ x, x = (b_cur[0]'(by omega)).deg - 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x, x = (c_in[k]'(by omega)).deg - 2 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = min A B := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x, x = min C D := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = min (B - x1) (C - x3) := ⟨_, rfl⟩
  have hflow : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) +
      min ((b_cur[k]'(by omega)).deg - 2) ((c_in[k]'(by omega)).deg - 2) ≤ x1 + x2 + x3 := by
    have hck2 : 2 ≤ (c_in[k]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    clear * - hA hB hC hD hx1 hx2 hx3 hb0 hc0 hbk3 hck2 hbk_le_0; omega
  let caps := List.ofFn (fun i : Fin (M - 1) =>
    if i.val = k - 1 then x3
    else min ((b_cur[i.val + 1]'(by omega)).deg - 2) ((c_in[i.val + 1]'(by omega)).deg - 2))
  have hcaps_len : caps.length = M - 1 := by simp [caps]
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by clear * - hblen hM3; omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by clear * - hclen hM3; omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_rel : caps.sum + min ((b_cur[k]'(by clear * - hblen hkM; omega)).deg - 2)
      ((c_in[k]'(by clear * - hclen hkM; omega)).deg - 2) = s5DcapInt b_cur c_in + x3 := by
    have hold : s5DcapInt b_cur c_in =
        (List.ofFn (fun i : Fin (M - 1) =>
          min ((b_cur[i.val + 1]'(by clear * - hblen i; omega)).deg - 2)
            ((c_in[i.val + 1]'(by clear * - hclen i; omega)).deg - 2))).sum := by
      dsimp only [s5DcapInt]; congr 1
      apply List.ext_getElem (by simp [hblen, hclen])
      intro i hi _; simp [List.getElem_tail]
    have hdiff : ∀ (n : ℕ) (f g : Fin n → ℕ) (j : Fin n),
        (∀ i : Fin n, i ≠ j → f i = g i) →
        (List.ofFn f).sum + g j = (List.ofFn g).sum + f j := by
      intro n f g j hfg
      rw [List.sum_ofFn, List.sum_ofFn]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hcongr : ∑ i ∈ Finset.univ.erase j, f i = ∑ i ∈ Finset.univ.erase j, g i :=
        Finset.sum_congr rfl (fun i hi => hfg i (Finset.ne_of_mem_erase hi))
      rw [hcongr]; omega
    have hd := hdiff (M - 1)
      (fun i : Fin (M - 1) => if i.val = k - 1 then x3
        else min ((b_cur[i.val + 1]'(by clear * - hblen i; omega)).deg - 2)
          ((c_in[i.val + 1]'(by clear * - hclen i; omega)).deg - 2))
      (fun i : Fin (M - 1) =>
        min ((b_cur[i.val + 1]'(by clear * - hblen i; omega)).deg - 2)
          ((c_in[i.val + 1]'(by clear * - hclen i; omega)).deg - 2))
      ⟨k - 1, by clear * - hk1 hkM; omega⟩
      (fun i hi => by have hv : i.val ≠ k - 1 := fun h => hi (Fin.ext h); simp [hv])
    have hk_eq : k - 1 + 1 = k := by clear * - hk1; omega
    simp only [↓reduceIte, hk_eq] at hd
    rw [hold]; exact hd
  have hcaps_sum : caps.sum + x1 + x2 ≥ sr := by
    have hall' := hall
    simp only [s5DcapAll, hhd_b, hhd_c] at hall'
    clear * - hcaps_rel hall' hflow; omega
  obtain ⟨sr_int, hsr_int⟩ : ∃ x, x = min sr caps.sum := ⟨_, rfl⟩
  rcases s5e1_list_cap_alloc caps sr_int (by clear * - hsr_int; omega) with ⟨d_int, hdil, hd_le, hd_sum⟩
  obtain ⟨rem, hrem⟩ : ∃ x, x = sr - sr_int := ⟨_, rfl⟩
  obtain ⟨d_end, hd_end⟩ : ∃ x, x = min rem x2 := ⟨_, rfl⟩
  obtain ⟨d_00, hd_00⟩ : ∃ x, x = rem - d_end := ⟨_, rfl⟩
  have hd00_le : d_00 ≤ x1 := by clear * - hcaps_sum hsr_int hrem hd_end hd_00; omega
  have hde_le : d_end ≤ x2 := by clear * - hd_end; omega
  have hd_tot_eq : d_00 + d_end + sr_int = sr := by clear * - hsr_int hrem hd_end hd_00; omega
  obtain ⟨eb0, heb0⟩ : ∃ x, x = A - d_00 := ⟨_, rfl⟩
  obtain ⟨ec0, hec0⟩ : ∃ x, x = B - d_00 - d_end := ⟨_, rfl⟩
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_sw[i.val + 1]'(by clear * - hbsw_len i; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len i; omega) -
      (if i.val = k - 1 then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by clear * - hclen i; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len i; omega))
  have hdil' : d_int.length = M - 1 := hdil.trans hcaps_len
  have hebl' : eb_int.length = M - 1 := by simp [eb_int]
  have hecl' : ec_int.length = M - 1 := by simp [ec_int]
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil' hi; omega) + (if i = k - 1 then d_end else 0) +
          eb_int[i]'(by clear * - hebl' hi; omega) =
        (b_sw[i + 1]'(by clear * - hbsw_len hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil' hi; omega) + ec_int[i]'(by clear * - hecl' hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := by
    intro i hi
    have hdi := hd_le i (by clear * - hcaps_len hi; omega)
    simp only [caps, List.getElem_ofFn] at hdi
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    by_cases hik : i = k - 1
    · subst hik
      have hk_eq : k - 1 + 1 = k := by clear * - hk1; omega
      simp only [↓reduceIte, hk_eq] at hdi hci2 ⊢
      rw [hbsw_k]
      constructor
      · clear * - hb0 hdi hde_le hx2 hx3 hC; omega
      · clear * - hci2 hdi hx3 hD; omega
    · simp only [hik, ↓reduceIte] at hdi ⊢
      rw [hbsw_other (i + 1) (by clear * - hi; omega) (by omega) (by clear * - hik hk1; omega)]
      have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hi hblen; omega)).deg := hb2 _ (List.getElem_mem _)
      constructor <;> (clear * - hbi2 hci2 hdi; omega)
  have hbsw_sum : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
    have := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
    simpa using this
  have h0_b_eq : 3 + d_00 + eb0 = (b_sw[0]'(by clear * - hbsw_len hM3; omega)).deg := by
    rw [hbsw_0]; clear * - hbk3 hd00_le heb0 hx1 hA; omega
  have h0_c_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg := by
    clear * - hc0 hd00_le hde_le hec0 hx1 hx2 hB; omega
  have hbsum : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_sw.tail d_int eb_int (k - 1) d_end
      (by simp [hbsw_len]) hdil' hebl' (by clear * - hk1 hkM; omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5e1_map_deg_sum_cons b_sw (by clear * - hbsw_len hM3; omega)
    generalize eb_int.sum = E_b at ht ⊢
    clear * - ht hsp h0_b_eq hd_sum hd_tot_eq hbsw_sum hsum1 hM3; omega
  have hcsum : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil' hecl' (by clear * - hM3; omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega)
    generalize ec_int.sum = E_c at ht ⊢
    clear * - ht hsp h0_c_eq hd_sum hd_tot_eq hsum1 hsum2 hM3; omega
  refine ⟨d_00, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
    hbsw_len, hbsw_ms, hbsw_0, hbsw_k, hbsw_other,
    by rw [hd_sum]; exact hd_tot_eq, h0_b_eq, h0_c_eq,
    hpt, hbsum, hcsum, ?_⟩
  intro hbk_le
  have hx3_ge : min ((b_cur[k]'(by clear * - hblen hkM; omega)).deg - 2)
      ((c_in[k]'(by clear * - hclen hkM; omega)).deg - 2) ≤ x3 := by
    clear * - hx3 hC hD hbk_le; omega
  have hcaps_ge : s5DcapInt b_cur c_in ≤ caps.sum := by
    clear * - hcaps_rel hx3_ge; omega
  have hall' := hall
  simp only [s5DcapAll, hhd_b, hhd_c] at hall'
  clear * - hall' hcaps_ge hsr_int hrem hd_end hd_00; omega


private lemma s5e1_itemsDF_split {M : ℕ} (L : List S5Item) (hL : L.length = M) (hM1 : 1 ≤ M) :
    (L[0]'(by omega)).dF +
    ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(by omega)).dF)).sum =
    s5ItemsDF L := by
  rcases List.exists_cons_of_ne_nil (show L ≠ [] by intro h; rw [h] at hL; simp at hL; omega) with ⟨a, tl, rfl⟩
  simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
  congr 1; conv_rhs => rw [← List.ofFn_getElem (xs := tl.map S5Item.dF)]
  congr 1; apply List.ext_getElem (by simp at hL ⊢; omega)
  intro i hi _; simp [List.getElem_cons_succ]


private def s5FullCap (b_cur c_in : List S5Item) : ℕ :=
  let A := (b_cur.headD ⟨3, []⟩).deg - 3
  let B := (c_in.headD ⟨3, []⟩).deg - 3
  let Es := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let Ee := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  let ds := min A Es
  let de := min B Ee
  s5DcapInt b_cur c_in + ds + de + min (A - ds) (B - de)


private lemma s5e1_list_eq_of_le_sum (U V : List ℕ) (hUV : U.length = V.length)
    (hle : ∀ j (hj : j < U.length), U[j]'hj ≤ V[j]'(hUV ▸ hj)) (hs : U.sum = V.sum) :
    ∀ j (hj : j < U.length), U[j]'hj = V[j]'(hUV ▸ hj) := by
  induction U generalizing V with
  | nil => intro j hj; simp at hj
  | cons a r ih =>
    cases V with
    | nil => simp at hUV
    | cons b s =>
      have h0 : a ≤ b := hle 0 (by simp)
      have hsum_le : ∀ (X Y : List ℕ) (hXY : X.length = Y.length),
          (∀ k (hk : k < X.length), X[k]'hk ≤ Y[k]'(by clear * - hXY hk; omega)) → X.sum ≤ Y.sum := by
        intro X; induction X with
        | nil => intro Y h _; cases Y with | nil => simp | cons _ _ => simp at h
        | cons x xs ihx =>
          intro Y h hxy; cases Y with | nil => simp at h | cons y ys =>
            have hx := hxy 0 (by simp)
            have hy := ihx ys (by simp at h; omega) (fun k hk => hxy (k + 1) (by simp; omega))
            simp at hx ⊢; omega
      have hrs := hsum_le r s (by simp at hUV; omega) (fun k hk => hle (k + 1) (by simp; omega))
      simp only [List.sum_cons] at hs
      intro j hj; cases j with
      | zero => simp; omega
      | succ k => exact ih s (by simp at hUV; omega) (fun t ht => hle (t + 1) (by simp; omega)) (by omega) k (by simp at hj; omega)


private lemma s5_diag_fullCap_alloc {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hfc : sr ≤ s5FullCap b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
          (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
          (c_in[i + 1]'(by clear * - hclen hi; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by clear * - hebl hi; omega) = 0 ∨ ec_int[i]'(by clear * - hecl hi; omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1),
        eb_int[i]'(by clear * - hebl hi; omega) ≤ d_end ∧ ec_int[i]'(by clear * - hecl hi; omega) ≤ d_start) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) ∧
      d_start ≤ min ((b_cur[0]'(by clear * - hblen hM3; omega)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
      d_end ≤ min ((c_in[0]'(by clear * - hclen hM3; omega)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0) ∧
      d_int.sum ≤ s5DcapInt b_cur c_in ∧
      (0 < d_00 → d_int.sum = s5DcapInt b_cur c_in ∧
        d_start = min ((b_cur[0]'(by clear * - hblen hM3; omega)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
        d_end = min ((c_in[0]'(by clear * - hclen hM3; omega)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0)) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) := fun i hi => by
    simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  let Es := L_ec.foldr max 0
  let Ee := L_eb.foldr max 0
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = Es := by
    simpa [L_ec, Es, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = Ee := by
    simpa [L_eb, Ee, List.getElem_tail] using hke_eq
  have hle_Es : ∀ i (hi : i < M - 1), (c_in[i + 1]'(by omega)).deg - (b_cur[i + 1]'(by omega)).deg ≤ Es := by
    intro i hi
    have hmem : (c_in[i + 1]'(by omega)).deg - (b_cur[i + 1]'(by omega)).deg ∈ L_ec :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_ec, hblen, hclen]; omega, by simp [L_ec, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_ec).1 _ hmem
  have hle_Ee : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(by omega)).deg - (c_in[i + 1]'(by omega)).deg ≤ Ee := by
    intro i hi
    have hmem : (b_cur[i + 1]'(by omega)).deg - (c_in[i + 1]'(by omega)).deg ∈ L_eb :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_eb, hblen, hclen]; omega, by simp [L_eb, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_eb).1 _ hmem
  let A := (b_cur[0]'(by omega)).deg - 3
  let B := (c_in[0]'(by omega)).deg - 3
  let sr_int := min sr (s5DcapInt b_cur c_in)
  rcases s5e1_list_cap_alloc (s5DiagCaps b_cur c_in) sr_int (by rw [hcaps_sum]; exact Nat.min_le_right _ _) with
    ⟨d_int, hdil, hd_le, hd_sum⟩
  let rem := sr - sr_int
  let ds_cap := min A Es
  let de_cap := min B Ee
  let d_start := min rem ds_cap
  let d_end := min (rem - d_start) de_cap
  let d_00 := rem - d_start - d_end
  have hfc' : sr ≤ s5DcapInt b_cur c_in + ds_cap + de_cap + min (A - ds_cap) (B - de_cap) := by
    dsimp only [s5FullCap] at hfc; rw [hhd_b, hhd_c] at hfc; exact hfc
  have hd00_bd : d_00 ≤ min (A - ds_cap) (B - de_cap) := by
    dsimp only [d_00, d_end, d_start, rem, sr_int] at *
    clear * - hfc'; omega
  let eb0 := A - d_00 - d_start
  let ec0 := B - d_00 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(by clear * - hblen; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ke then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(by clear * - hclen; omega)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ks then d_start else 0))
  have hdi_full : 0 < rem → ∀ i (hi : i < M - 1),
      d_int[i]'(by clear * - hdil hcaps_len hi; omega) = min ((b_cur[i + 1]'(by clear * - hblen hi; omega)).deg - 2) ((c_in[i + 1]'(by clear * - hclen hi; omega)).deg - 2) := by
    intro hrem i hi
    have hsr_ge : s5DcapInt b_cur c_in ≤ sr := by dsimp only [rem, sr_int] at hrem; clear * - hrem; omega
    have hsum_eq : d_int.sum = (s5DiagCaps b_cur c_in).sum := by rw [hd_sum, hcaps_sum]; dsimp only [sr_int]; clear * - hsr_ge; omega
    rw [← hcaps_get i hi]
    exact s5e1_list_eq_of_le_sum d_int (s5DiagCaps b_cur c_in) (by clear * - hdil hcaps_len; omega)
      (fun j hj => hd_le j (by clear * - hdil hcaps_len hj; omega)) hsum_eq i (by clear * - hdil hcaps_len hi; omega)
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; exact hi) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; exact hi) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    have hdi_le : d_int[i]'(by clear * - hdil hcaps_len hi; omega) ≤ min ((b_cur[i + 1]'(by clear * - hblen hi; omega)).deg - 2) ((c_in[i + 1]'(by clear * - hclen hi; omega)).deg - 2) := by
      rw [← hcaps_get i hi]; exact hd_le i (by clear * - hcaps_len hi; omega)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    constructor
    · split_ifs with hke
      · subst hke
        by_cases hrem : 0 < rem
        · have hdi := hdi_full hrem i hi
          have hde_le : d_end ≤ Ee := by dsimp only [d_end, de_cap]; clear * - ; omega
          clear * - hbi2 hci2 hdi hke_v hde_le; omega
        · have hde0 : d_end = 0 := by dsimp only [d_end, d_start]; clear * - hrem; omega
          clear * - hbi2 hdi_le hde0; omega
      · clear * - hbi2 hdi_le; omega
    · split_ifs with hks
      · subst hks
        by_cases hrem : 0 < rem
        · have hdi := hdi_full hrem i hi
          have hds_le : d_start ≤ Es := by dsimp only [d_start, ds_cap]; clear * - ; omega
          clear * - hbi2 hci2 hdi hks_v hds_le; omega
        · have hds0 : d_start = 0 := by dsimp only [d_start]; clear * - hrem; omega
          clear * - hci2 hdi_le hds0; omega
      · clear * - hci2 hdi_le; omega
  have hd00_le_A : d_00 + d_start ≤ A := by
    have h1 : d_00 ≤ A - ds_cap := le_trans hd00_bd (Nat.min_le_left _ _)
    have h2 : d_start ≤ ds_cap := Nat.min_le_right _ _
    have h3 : ds_cap ≤ A := Nat.min_le_left _ _
    clear * - h1 h2 h3; omega
  have hd00_le_B : d_00 + d_end ≤ B := by
    have h1 : d_00 ≤ B - de_cap := le_trans hd00_bd (Nat.min_le_right _ _)
    have h2 : d_end ≤ de_cap := Nat.min_le_right _ _
    have h3 : de_cap ≤ B := Nat.min_le_left _ _
    clear * - h1 h2 h3; omega
  have hsum_arith : ∀ (x0 x1 x2 xs ebs hd_deg tl_sum tot_sum M0 sr0 : ℕ),
      3 ≤ M0 → 3 ≤ hd_deg → x0 + x1 + x2 + xs = sr0 → x0 + x1 ≤ hd_deg - 3 →
      2 * (M0 - 1) + xs + x2 + ebs = tl_sum → tot_sum = hd_deg + tl_sum →
      (hd_deg - 3 - x0 - x1) + ebs + (2 * M0 + 1) + sr0 = tot_sum := by
    clear * - ; intro x0 x1 x2 xs ebs hd_deg tl_sum tot_sum M0 sr0 hM3 hhd htot hle ht hsp; omega
  have htot_sr : d_00 + d_start + d_end + d_int.sum = sr := by
    dsimp only [d_00, d_end, d_start, rem, sr_int]; rw [hd_sum]; clear * - hfc'; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum :=
    hsum_arith d_00 d_start d_end d_int.sum eb_int.sum (b_cur[0]'(by clear * - hblen hM3; omega)).deg
      (b_cur.tail.map S5Item.deg).sum (b_cur.map S5Item.deg).sum M sr hM3 hb0 htot_sr hd00_le_A
      (s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke d_end
        (by simp [hblen]) (by clear * - hdil hcaps_len; omega) (by simp [eb_int]) hke_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1))
      (s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega))
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum :=
    hsum_arith d_00 d_end d_start d_int.sum ec_int.sum (c_in[0]'(by clear * - hclen hM3; omega)).deg
      (c_in.tail.map S5Item.deg).sum (c_in.map S5Item.deg).sum M sr hM3 hc0 (by clear * - htot_sr; omega) hd00_le_B
      (s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks d_start
        (by simp [hclen]) (by clear * - hdil hcaps_len; omega) (by simp [ec_int]) hks_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2))
      (s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega))
  refine ⟨d_00, d_start, d_end, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    by clear * - hdil hcaps_len; omega, by simp [eb_int], by simp [ec_int], htot_sr, ?_, ?_, hpt,
    by clear * - hbsum hsum1; omega, by clear * - hcsum hsum1 hsum2; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eb0, A] at hd00_le_A ⊢; clear * - hd00_le_A hb0; omega
  · dsimp only [ec0, B] at hd00_le_B ⊢; clear * - hd00_le_B hc0; omega
  · intro hds hde heq
    have hk : ks = ke := congrArg Fin.val heq
    subst hk
    have hEs : 0 < Es := lt_of_lt_of_le hds (le_trans (Nat.min_le_right rem ds_cap) (Nat.min_le_right A Es))
    have hEe : 0 < Ee := lt_of_lt_of_le hde (le_trans (Nat.min_le_right (rem - d_start) de_cap) (Nat.min_le_right B Ee))
    clear * - hks_v hke_v hEs hEe; omega
  · intro hpos i hi
    have hrem : 0 < rem :=
      (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < (r - min r a - min (r - min r a) b) + min r a + min (r - min r a) b → 0 < r)
        rem ds_cap de_cap hpos
    have hdi := hdi_full hrem i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    clear * - hdi hbi2 hci2; omega
  · intro hd00 i hi
    have hrem : 0 < rem :=
      (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → 0 < r)
        rem ds_cap de_cap hd00
    have hdi := hdi_full hrem i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(by clear * - hclen hi; omega)).deg := hc2 _ (List.getElem_mem _)
    have h1 : d_00 ≤ A - ds_cap := le_trans hd00_bd (Nat.min_le_left _ _)
    have h2 : d_00 ≤ B - de_cap := le_trans hd00_bd (Nat.min_le_right _ _)
    have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b := by
      clear * - ; intro r a b h; omega
    have hds_c : d_start = ds_cap := (hmin_sat rem ds_cap de_cap hd00).1
    have hde_c : d_end = de_cap := (hmin_sat rem ds_cap de_cap hd00).2
    have hmin_r : ∀ x y z : ℕ, 0 < z → z ≤ x - min x y → min x y = y := by clear * - ; intro x y z h1 h2; omega
    have hds_eq : d_start = Es := hds_c.trans (hmin_r A Es d_00 hd00 h1)
    have hde_eq : d_end = Ee := hde_c.trans (hmin_r B Ee d_00 hd00 h2)
    have hb_le := hle_Ee i hi; have hc_le := hle_Es i hi
    simp only [eb_int, ec_int, List.getElem_ofFn]
    exact ⟨(by clear * - ; intro b c di de ee x h1 h2 h3 h4 h5; omega :
        ∀ b c di de ee x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → de = ee → b - c ≤ ee →
          b - 2 - di - x ≤ de)
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg (c_in[i + 1]'(by clear * - hclen hi; omega)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_end Ee (if i = ke then d_end else 0)
        hdi hbi2 hci2 hde_eq hb_le,
      (by clear * - ; intro b c di ds es x h1 h2 h3 h4 h5; omega :
        ∀ b c di ds es x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → ds = es → c - b ≤ es →
          c - 2 - di - x ≤ ds)
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg (c_in[i + 1]'(by clear * - hclen hi; omega)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_start Es (if i = ks then d_start else 0)
        hdi hbi2 hci2 hds_eq hc_le⟩
  · intro hend
    dsimp only [s5EndCap] at hend; rw [hhd_b, hhd_c] at hend
    exact (by clear * - ; intro s d a b h; omega :
      ∀ s d a b : ℕ, s ≤ d + (a + b) →
        (s - min s d) - min (s - min s d) a - min ((s - min s d) - min (s - min s d) a) b = 0)
      sr (s5DcapInt b_cur c_in) ds_cap de_cap hend
  · exact Nat.min_le_right rem ds_cap
  · exact Nat.min_le_right (rem - d_start) de_cap
  · rw [hd_sum]; exact Nat.min_le_right sr (s5DcapInt b_cur c_in)
  · intro hd00
    have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b ∧ 0 < r := by
      clear * - ; intro r a b h; omega
    rcases hmin_sat rem ds_cap de_cap hd00 with ⟨hds_c, hde_c, hrem⟩
    exact ⟨by rw [hd_sum]; dsimp only [rem, sr_int] at hrem ⊢; clear * - hrem; omega, hds_c, hde_c⟩


private lemma s5_diag_M3_hub_swap (b_cur c_in : List S5Item) {sr b₁ c₁ : ℕ}
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hsort : ((c_in[1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg ∧
              (c_in[2]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg) ∨
             ((b_cur[1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg ∧
              (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg)) :
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = 2) (hebl : eb_int.length = 2) (hecl : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
          (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
          (c_in[i + 1]'(by clear * - hclen hi; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2),
        eb_int[i]'(by clear * - hebl hi; omega) = 0 ∨ ec_int[i]'(by clear * - hecl hi; omega) = 0) := by
  have hfc : sr ≤ s5FullCap b_cur c_in := by
    rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
    rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
    have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp); have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
    have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp); have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hc0 hsort
    simp only [s5FullCap, s5DcapInt, List.headD_cons, List.tail_cons,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, add_zero]
    set d1 := min (b1.deg - 2) (c1.deg - 2)
    set d2 := min (b2.deg - 2) (c2.deg - 2)
    set A := b0.deg - 3; set B := c0.deg - 3
    set Es := max (c1.deg - b1.deg) (max (c2.deg - b2.deg) 0)
    set Ee := max (b1.deg - c1.deg) (max (b2.deg - c2.deg) 0)
    set ds := min A Es; set de := min B Ee
    have hkey : d1 + d2 + ds + de + min (A - ds) (B - de) = d1 + d2 + min (A + de) (B + ds) := by
      have hds : ds ≤ A := Nat.min_le_left _ _; have hde : de ≤ B := Nat.min_le_left _ _
      clear * - hds hde; omega
    rw [hkey]
    have hEs1 : c1.deg - b1.deg ≤ Es := le_max_left _ _
    have hEs2 : c2.deg - b2.deg ≤ Es := le_trans (le_max_left _ _) (le_max_right _ _)
    have hEe1 : b1.deg - c1.deg ≤ Ee := le_max_left _ _
    have hEe2 : b2.deg - c2.deg ≤ Ee := le_trans (le_max_left _ _) (le_max_right _ _)
    have hds_c : ds = A ∨ ds = Es := min_choice A Es
    have hde_c : de = B ∨ de = Ee := min_choice B Ee
    have hd1_c : d1 = b1.deg - 2 ∨ d1 = c1.deg - 2 := min_choice _ _
    have hd2_c : d2 = b2.deg - 2 ∨ d2 = c2.deg - 2 := min_choice _ _
    have hA_def : A = b0.deg - 3 := rfl; have hB_def : B = c0.deg - 3 := rfl
    have h1 : sr ≤ d1 + d2 + A + de := by
      rcases hde_c with hde | hde <;> rcases hd1_c with hd1 | hd1 <;> rcases hd2_c with hd2 | hd2 <;>
        (clear * - hb0 hc0 hb1_2 hb2_2 hc1_2 hc2_2 hsum1 hsum2 hsrb hsrc hsort hA_def hB_def hde hd1 hd2 hEe1 hEe2; omega)
    have h2 : sr ≤ d1 + d2 + B + ds := by
      rcases hds_c with hds | hds <;> rcases hd1_c with hd1 | hd1 <;> rcases hd2_c with hd2 | hd2 <;>
        (clear * - hb0 hc0 hb1_2 hb2_2 hc1_2 hc2_2 hsum1 hsum2 hsrb hsrc hsort hA_def hB_def hds hd1 hd2 hEs1 hEs2; omega)
    clear * - h1 h2; omega
  rcases s5_diag_fullCap_alloc b_cur c_in le_rfl hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hfc with
    ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, _, _, _, _, _, _⟩
  exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩


private lemma s5_hub_swap_b_resat_W0 {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(by omega)).deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
        (c_in[2]'(by omega)).deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg))
    (u : Fin (M - 1)) (hbu3 : 3 ≤ (b_cur[u.val + 1]'(by clear * - hblen; omega)).deg)
    (hbu_le_0 : (b_cur[u.val + 1]'(by clear * - hblen; omega)).deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg) :
    let b_sw := (b_cur.set 0 (b_cur[u.val + 1]'(by clear * - hblen; omega))).set (u.val + 1) (b_cur[0]'(by clear * - hblen hM3; omega))
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      b_sw.length = M ∧ (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      b_sw[0]'(by simp [b_sw, hblen]; omega) = b_cur[u.val + 1]'(by clear * - hblen; omega) ∧
      b_sw[u.val + 1]'(by simp [b_sw, hblen]; omega) = b_cur[0]'(by clear * - hblen hM3; omega) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → b_sw[i]'(by simp [b_sw, hblen]; omega) = b_cur[i]'(by omega)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(by simp [b_sw, hblen]; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
          (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
          (c_in[i + 1]'(by clear * - hclen hi; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0) ∧
      (0 < d_00 + d_end → eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0 ∨ ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0) ∧
      (M = 3 → 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) := by
  intro b_sw
  by_cases hM3_eq : M = 3
  · subst hM3_eq
    rcases hsr.2 rfl with ⟨hsrb, hsrc, hc10, hc20⟩
    have hbsw_len : b_sw.length = 3 := by simp [b_sw, hblen]
    have hbsw_0 : b_sw[0]'(by omega) = b_cur[u.val + 1]'(by omega) := by
      dsimp only [b_sw]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    have hbsw_k : b_sw[u.val + 1]'(by omega) = b_cur[0]'(by omega) := by
      dsimp only [b_sw]; rw [List.getElem_set_self]
    have hbsw_o : ∀ i (hi : i < 3), i ≠ 0 → i ≠ u.val + 1 → b_sw[i]'(by omega) = b_cur[i]'(by omega) := by
      intro i hi h0 hk; dsimp only [b_sw]; rw [List.getElem_set_ne (Ne.symm hk), List.getElem_set_ne (Ne.symm h0)]
    have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
      have h1 : b_sw = b_cur.swap 0 (u.val + 1) := by
        apply List.ext_getElem (by simp [hbsw_len, hblen]); intro i hi1 hi2
        by_cases h0 : i = 0; · subst h0; rw [hbsw_0, List.getElem_swap_left, dif_pos (by omega)]
        · by_cases hk : i = u.val + 1; · subst hk; rw [hbsw_k, List.getElem_swap_right, dif_pos (by omega)]
          · rw [hbsw_o i (by omega) h0 hk, List.getElem_swap_of_ne h0 hk]
      rw [h1]; exact Multiset.coe_eq_coe.mpr (List.swap_perm b_cur 0 (u.val + 1))
    have hbsw2 : ∀ it ∈ b_sw, 2 ≤ it.deg := fun it hit => hb2 it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))
    have hbsw_sum : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
      simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
    rcases s5_diag_M3_hub_swap b_sw c_in hbsw_len hclen hbsw2 (by rw [hbsw_0]; exact hbu3) hc2 hc0
        (by omega) (by omega) hsrb hsrc (Or.inl ⟨hc10, hc20⟩) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
      hbsw_len, hbsw_ms, hbsw_0, hbsw_k, hbsw_o, hdt, hb0e, hc0e, hpt, hebt, hect, hne,
      Or.inr (Or.inl rfl), fun h => hxor (by omega) u.val u.isLt, fun _ => hxor⟩
  · have hall : sr ≤ s5DcapAll b_cur c_in := by rcases hsr.1 with h | h; exact h; omega
    rcases s5_hub_swap_diag b_cur c_in hM3 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hall (u.val + 1) (by omega) (by omega) hbu3 hbu_le_0 with
      ⟨d00_a, de_a, di_a, ebi_a, eci_a, eb0_a, ec0_a, hdila, hebla, hecla,
       h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, _⟩
    let δ1 := min d00_a (min (ebi_a[u.val]'(by omega)) (eci_a[u.val]'(by omega)))
    let δ2 := min de_a (eci_a[u.val]'(by omega) - δ1)
    let d00_b := d00_a - δ1; let de_b := de_a - δ2
    let eb0_b := eb0_a + δ1; let ec0_b := ec0_a + δ1 + δ2
    let di_b := di_a.set u.val (di_a[u.val]'(by omega) + δ1 + δ2)
    let ebi_b := ebi_a.set u.val (ebi_a[u.val]'(by omega) - δ1)
    let eci_b := eci_a.set u.val (eci_a[u.val]'(by omega) - δ1 - δ2)
    have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (v : ℕ),
        (L.set idx v).sum + L[idx]'hidx = L.sum + v := by
      intro L; induction L with
      | nil => intro _ h; simp at h
      | cons a r ih =>
        intro idx hidx v; cases idx with
        | zero => simp; omega
        | succ k => have h := ih k (by simp at hidx; omega) v; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; omega
    have hdi_s := hsum_set di_a u.val (by omega) (di_a[u.val]'(by omega) + δ1 + δ2)
    have hebi_s := hsum_set ebi_a u.val (by omega) (ebi_a[u.val]'(by omega) - δ1)
    have heci_s := hsum_set eci_a u.val (by omega) (eci_a[u.val]'(by omega) - δ1 - δ2)
    have hpt_b : ∀ i (hi : i < M - 1),
        2 + di_b[i]'(by simp [di_b, hdila]; omega) + (if i = u.val then de_b else 0) +
          ebi_b[i]'(by simp [ebi_b, hebla]; omega) = (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + di_b[i]'(by simp [di_b, hdila]; omega) + eci_b[i]'(by simp [eci_b, hecla]; omega) =
          (c_in[i + 1]'(by omega)).deg := fun i hi => by
      have hpti := h9a i hi
      by_cases hiu : i = u.val
      · subst hiu
        simp only [di_b, ebi_b, eci_b, List.getElem_set_self, Nat.add_sub_cancel, eq_self, ↓reduceIte] at hpti ⊢
        have hδ1_b : δ1 ≤ ebi_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        have hδ1_c : δ1 ≤ eci_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
        have hδ2_de : δ2 ≤ de_a := Nat.min_le_left _ _
        have hδ2_c : δ2 ≤ eci_a[u.val]'(by omega) - δ1 := Nat.min_le_right _ _
        dsimp only [de_b] at *
        rw [h4a]
        have harith : ∀ x y z a b c d1 d2 : ℕ,
            2 + x + a + b = y → 2 + x + c = z → d1 ≤ b → d1 ≤ c → d2 ≤ a → d2 ≤ c - d1 →
            2 + (x + d1 + d2) + (a - d2) + (b - d1) = y ∧ 2 + (x + d1 + d2) + (c - d1 - d2) = z := by clear * - ; omega
        exact harith _ _ _ _ _ _ δ1 δ2 hpti.1 hpti.2 hδ1_b hδ1_c hδ2_de hδ2_c
      · simp only [di_b, ebi_b, eci_b, List.getElem_set_ne (Ne.symm hiu), hiu, ↓reduceIte,
          show (i = u.val + 1 - 1) = False from by simp; omega] at hpti ⊢
        exact hpti
    have hδ1_d : δ1 ≤ d00_a := Nat.min_le_left _ _
    have hδ1_b : δ1 ≤ ebi_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have hδ1_c : δ1 ≤ eci_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hδ2_de : δ2 ≤ de_a := Nat.min_le_left _ _
    have hδ2_c : δ2 ≤ eci_a[u.val]'(by omega) - δ1 := Nat.min_le_right _ _
    have hxor_u_b : 0 < d00_b + de_b → ebi_b[u.val]'(by simp [ebi_b, hebla]) = 0 ∨
        eci_b[u.val]'(by simp [eci_b, hecla]) = 0 := fun hp => by
      simp only [ebi_b, eci_b, List.getElem_set_self]
      by_cases h1 : 0 < d00_b
      · dsimp only [d00_b, δ1] at h1 ⊢; clear * - h1; omega
      · have h2 : 0 < de_b := by omega
        dsimp only [de_b, δ2] at h2 ⊢; clear * - h2; omega
    by_cases hok_b : d00_b = 0 ∨ 1 ≤ eb0_b + ec0_b
    · exact ⟨d00_b, 0, de_b, u, u, di_b, ebi_b, eci_b, eb0_b, ec0_b,
        by simp [di_b, hdila], by simp [ebi_b, hebla], by simp [eci_b, hecla],
        h1a, h2a, h3a, h4a, h5a,
        (by clear * - ; intro a b c d e f g h1 h2 h3 h4; omega : ∀ a b c d e f g : ℕ,
          a + b + c = sr → d + e = c + (e + f + g) → f ≤ a → g ≤ b →
          a - f + 0 + (b - g) + d = sr) d00_a de_a di_a.sum di_b.sum (di_a[u.val]'(by omega)) δ1 δ2
          (by clear * - h6a; omega) hdi_s hδ1_d hδ2_de,
        (by clear * - ; intro a b f x h1 h2; omega : ∀ a b f x : ℕ,
          3 + a + b = x → f ≤ a → 3 + (a - f) + 0 + (b + f) = x) d00_a eb0_a δ1 _ h7a hδ1_d,
        (by clear * - ; intro a b c f g x h1 h2 h3; omega : ∀ a b c f g x : ℕ,
          3 + a + b + c = x → f ≤ a → g ≤ b → 3 + (a - f) + (b - g) + (c + f + g) = x) d00_a de_a ec0_a δ1 δ2 _ h8a hδ1_d hδ2_de,
        fun i hi => by simpa using hpt_b i hi,
        (by clear * - ; intro a b c e f h1 h2 h3; omega : ∀ a b c e f : ℕ,
          a + b = c₁ → c + e = b + (e - f) → f ≤ e → a + f + c = c₁) eb0_a ebi_a.sum ebi_b.sum (ebi_a[u.val]'(by omega)) δ1 h10a hebi_s hδ1_b,
        (by clear * - ; intro a b c e f g h1 h2 h3 h4; omega : ∀ a b c e f g : ℕ,
          a + b = b₁ → c + e = b + (e - f - g) → f ≤ e → g ≤ e - f → a + f + g + c = b₁) ec0_a eci_a.sum eci_b.sum (eci_a[u.val]'(by omega)) δ1 δ2 h11a heci_s hδ1_c hδ2_c,
        fun h => by omega, hok_b.imp id Or.inr, hxor_u_b, fun h => (hM3_eq h).elim⟩
    · have hd00b_p : 0 < d00_b := by omega
      have hec0b_z : ec0_b = 0 := by omega
      have hec_sum_pos : 0 < eci_b.sum :=
        (by clear * - ; intro a b c e f g h1 h2 h3 h4 h5 h6; omega : ∀ a b c e f g : ℕ,
          a + b = b₁ → c + e = b + (e - f - g) → a + f + g = 0 → 1 ≤ b₁ → f ≤ e → g ≤ e - f → 0 < c)
          ec0_a eci_a.sum eci_b.sum (eci_a[u.val]'(by omega)) δ1 δ2 h11a heci_s hec0b_z hb1 hδ1_c hδ2_c
      have hex_jc : ∃ jc : Fin (M - 1), 1 ≤ eci_b[jc.val]'(by simp [eci_b, hecla]) := by
        by_contra hall0; push Not at hall0
        have hz : eci_b.sum = 0 := List.sum_eq_zero (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have := hall0 ⟨i, by simp [eci_b, hecla] at hi; omega⟩; dsimp only at this; clear * - this; omega)
        omega
      rcases hex_jc with ⟨jc, hjc_pos⟩
      have hjc_ne : 0 < de_b → jc ≠ u := by
        intro hdep heq; subst heq
        have hz : eci_b[jc.val]'(by simp [eci_b, hecla]) = 0 := by
          simp only [eci_b, List.getElem_set_self]; clear * - hdep; dsimp only [de_b, δ2] at hdep ⊢; omega
        omega
      let eci_c := eci_b.set jc.val (eci_b[jc.val]'(by simp [eci_b, hecla]) - 1)
      have heci_cs := hsum_set eci_b jc.val (by simp [eci_b, hecla])
        (eci_b[jc.val]'(by simp [eci_b, hecla]) - 1)
      refine ⟨d00_b - 1, 1, de_b, jc, u, di_b, ebi_b, eci_c, eb0_b, ec0_b + 1,
        by simp [di_b, hdila], by simp [ebi_b, hebla], by simp [eci_c, eci_b, hecla],
        h1a, h2a, h3a, h4a, h5a,
        (by clear * - ; intro a b c d e f g h1 h2 h3 h4 h5; omega : ∀ a b c d e f g : ℕ,
          a + b + c = sr → d + e = c + (e + f + g) → 0 < a - f → f ≤ a → g ≤ b →
          a - f - 1 + 1 + (b - g) + d = sr) d00_a de_a di_a.sum di_b.sum (di_a[u.val]'(by omega)) δ1 δ2
          (by clear * - h6a; omega) hdi_s hd00b_p hδ1_d hδ2_de,
        (by clear * - ; intro a b f x h1 h2 h3; omega : ∀ a b f x : ℕ,
          3 + a + b = x → 0 < a - f → f ≤ a → 3 + (a - f - 1) + 1 + (b + f) = x) d00_a eb0_a δ1 _ h7a hd00b_p hδ1_d,
        (by clear * - ; intro a b c f g x h1 h2 h3 h4; omega : ∀ a b c f g x : ℕ,
          3 + a + b + c = x → 0 < a - f → f ≤ a → g ≤ b → 3 + (a - f - 1) + (b - g) + (c + f + g + 1) = x) d00_a de_a ec0_a δ1 δ2 _ h8a hd00b_p hδ1_d hδ2_de,
        fun i hi => ?_,
        (by clear * - ; intro a b c e f h1 h2 h3; omega : ∀ a b c e f : ℕ,
          a + b = c₁ → c + e = b + (e - f) → f ≤ e → a + f + c = c₁) eb0_a ebi_a.sum ebi_b.sum (ebi_a[u.val]'(by omega)) δ1 h10a hebi_s hδ1_b,
        (by clear * - ; intro a b c d e x f g h1 h2 h3 h4 h5 h6; omega : ∀ a b c d e x f g : ℕ,
          a + b = b₁ → c + e = b + (e - f - g) → d + x = c + (x - 1) → 1 ≤ x → f ≤ e → g ≤ e - f →
          a + f + g + 1 + d = b₁) ec0_a eci_a.sum eci_b.sum eci_c.sum (eci_a[u.val]'(by omega)) (eci_b[jc.val]'(by simp [eci_b, hecla])) δ1 δ2
          h11a heci_s heci_cs hjc_pos hδ1_c hδ2_c,
        fun _ hde => hjc_ne hde, Or.inr (Or.inr (by omega)), ?_, fun h => (hM3_eq h).elim⟩
      · have h := hpt_b i hi
        refine ⟨h.1, ?_⟩
        by_cases hij : i = jc.val
        · subst hij; simp only [eci_c, List.getElem_set_self, ↓reduceIte]; clear * - h hjc_pos; omega
        · simp only [eci_c, List.getElem_set_ne (Ne.symm hij), hij, ↓reduceIte]; exact h.2
      · intro _
        rcases hxor_u_b (by omega) with h1 | h2
        · exact Or.inl h1
        · right; by_cases hju : u.val = jc.val
          · have hju_f : u = jc := Fin.ext hju; subst hju_f
            simp only [eci_c, List.getElem_set_self]; clear * - h2; omega
          · simp only [eci_c, List.getElem_set_ne (Ne.symm hju)]; exact h2


private lemma s5_hub_swap_c_resat_W0 {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hc1 : 1 ≤ c₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(by omega)).deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
        (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg))
    (u : Fin (M - 1)) (hcu3 : 3 ≤ (c_in[u.val + 1]'(by clear * - hclen; omega)).deg)
    (hcu_le_0 : (c_in[u.val + 1]'(by clear * - hclen; omega)).deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg) :
    let c_sw := (c_in.set 0 (c_in[u.val + 1]'(by clear * - hclen; omega))).set (u.val + 1) (c_in[0]'(by clear * - hclen hM3; omega))
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      c_sw.length = M ∧ (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      c_sw[0]'(by simp [c_sw, hclen]; omega) = c_in[u.val + 1]'(by clear * - hclen; omega) ∧
      c_sw[u.val + 1]'(by simp [c_sw, hclen]; omega) = c_in[0]'(by clear * - hclen hM3; omega) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → c_sw[i]'(by simp [c_sw, hclen]; omega) = c_in[i]'(by omega)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(by simp [c_sw, hclen]; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
          (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
        2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
          (c_sw[i + 1]'(by simp [c_sw, hclen]; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0) ∧
      (0 < d_00 + d_start → eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0 ∨ ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0) ∧
      (M = 3 → 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) := by
  have hsr_sym : (sr ≤ s5DcapAll c_in b_cur ∨ M = 3) ∧
      (M = 3 → sr ≤ c₁ ∧ sr ≤ b₁ ∧
        (b_cur[1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg ∧
        (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg) := by
    refine ⟨?_, fun h3 => by rcases hsr.2 h3 with ⟨a, b, c, d⟩; exact ⟨b, a, c, d⟩⟩
    rcases hsr.1 with hall | h3
    · left
      have h1 := s5DcapAll_add_one_eq b_cur c_in (by omega) hblen hclen hb0 hc0
      have h2 := s5DcapAll_add_one_eq c_in b_cur (by omega) hclen hblen hc0 hb0
      have hzip_sym : ∀ (U V : List ℕ), U.length = V.length →
          ((U.zip V).map (fun p => min p.1 p.2)).sum = ((V.zip U).map (fun p => min p.1 p.2)).sum := by
        intro U; induction U with
        | nil => intro V h; cases V with | nil => simp | cons _ _ => simp at h
        | cons a r ih => intro V h; cases V with | nil => simp at h | cons b s =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih s (by simpa using h)]; omega
      have hz := hzip_sym (b_cur.map (fun it => it.deg - 2)) (c_in.map (fun it => it.deg - 2)) (by simp [hblen, hclen])
      omega
    · exact Or.inr h3
  rcases s5_hub_swap_b_resat_W0 (b₁ := c₁) (c₁ := b₁) c_in b_cur hM3 hc1 hclen hblen hc2 hc0 hb2 hb0
      (by omega) (by omega) hsr_sym u hcu3 hcu_le_0 with
    ⟨d00, de, ds, je, js, di, eci, ebi, ec0, eb0, hdil, hecl, hebl,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
    h1, h2, h3, h4, h5, by omega, h8, h7, fun i hi => ⟨(h9 i hi).2, (h9 i hi).1⟩,
    h11, h10, fun a b => (h12 b a).symm,
    by rcases h13 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega)),
    fun h => (h14 h).symm, fun h3 hp i hi => (h15 h3 (by omega) i hi).symm⟩


private lemma s5_dm2_swap_v_ne {M p q t b₁ c₁ D_tot Du Wu Dv Wv : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hsum_f : p + q + t = (2 * M + 1) + D_tot + b₁ + c₁)
    (hDu_fail : (1 + Du + Wu > (t - M) + q - 1 ∧ 2 * Wu ≤ b₁ + c₁ + 2) ∨ 2 * Du > D_tot + (b₁ + c₁))
    (hDv : Dv + Du ≤ D_tot) (hWv : Wv ≤ b₁ + c₁)
    (hM3_Wv : M = 3 → Wv ≤ b₁ + c₁ - 1 ∨ (b₁ = 1 ∧ c₁ = 1)) :
    1 + Dv + Wv ≤ (t - M) + q - 1 := by
  have _ := hp2
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by omega
  rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
  · by_cases hM4 : 4 ≤ M
    · clear * - hM4 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hgt hWu hDv hWv; omega
    · have hM3_eq : M = 3 := by omega
      rcases hM3_Wv hM3_eq with hlt | ⟨hb1_1, hc1_1⟩
      · clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hgt hWu hDv hlt; omega
      · clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1_1 hc1_1 hsum_f h3pq hgt hWu hDv hWv; omega
  · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f hbig hDv hWv; omega


private lemma s5_dm2_swap_u_or {M p q t b₁ c₁ Db Dc D_tot B0 Bu C0_d Cu Wu Wb Wc : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hsum_f : p + q + t = (2 * M + 1) + D_tot + b₁ + c₁) (hD_eq : Db + Dc = D_tot)
    (hB_le : B0 + Bu ≤ Db) (hC_le : C0_d + Cu ≤ Dc)
    (hDu_fail : (1 + (Bu + Cu) + Wu > (t - M) + q - 1 ∧ 2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * (Bu + Cu) > D_tot + (b₁ + c₁))
    (hWb : 2 * Wb ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2))
    (hWc : 2 * Wc ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2))
    (hM3_tight : M = 3 → 2 * Wu = b₁ + c₁ + 2 → 2 * Wb ≤ b₁ + c₁ + 2 ∧ 2 * Wc ≤ b₁ + c₁ + 2) :
    1 + (B0 + Cu) + Wb ≤ (t - M) + q - 1 ∨ 1 + (Bu + C0_d) + Wc ≤ (t - M) + q - 1 := by
  have _ := hp2
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by omega
  rcases le_max_iff.mp hWb with hWb1 | hWb2 <;> rcases le_max_iff.mp hWc with hWc1 | hWc2
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · by_cases hM3_eq : M = 3
      · by_cases htight : 2 * Wu = b₁ + c₁ + 2
        · rcases hM3_tight hM3_eq htight with ⟨hWb', hWc'⟩
          clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt htight hWb' hWc'; omega
        · clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu htight hWb1 hWc1; omega
      · clear * - hM3 hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb1 hWc1; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb1 hWc1; omega
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb1 hWc2; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb1 hWc2; omega
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb2 hWc1; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb2 hWc1; omega
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb2 hWc2; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb2 hWc2; omega


private lemma s5e1_dF_head_add_le {M : ℕ} (hM3 : 3 ≤ M) (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)) :
    (L[0]'(by clear * - hL hM3; omega)).dF + (L[i.val + 1]'(by clear * - hL; omega)).dF ≤ s5ItemsDF L := by
  have hsp := s5e1_itemsDF_split L hL (by clear * - hM3; omega)
  have hm := List.le_sum_of_mem (List.mem_map_of_mem (f := fun u : Fin (M - 1) => (L[u.val + 1]'(by clear * - hL; omega)).dF) (List.mem_finRange i))
  omega


private lemma s5e1_dF_pair_le {M : ℕ} (hM3 : 3 ≤ M) (L : List S5Item) (hL : L.length = M) (i j : Fin (M - 1)) (hij : i ≠ j) :
    (L[i.val + 1]'(by clear * - hL; omega)).dF + (L[j.val + 1]'(by clear * - hL; omega)).dF ≤ s5ItemsDF L := by
  have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - hL; omega)).dF := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
  dsimp only [s5ItemsDF]; rw [h1]
  have hne : (⟨i.val + 1, by clear * - hM3; omega⟩ : Fin M) ≠ ⟨j.val + 1, by clear * - hM3; omega⟩ :=
    fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - hL; omega)).dF)
    (Finset.subset_univ ({⟨i.val + 1, by clear * - hM3; omega⟩, ⟨j.val + 1, by clear * - hM3; omega⟩} : Finset (Fin M)))
  rw [Finset.sum_pair hne] at hle; exact hle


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


private def s5S1ToItem (it : ℕ × List (ℕ × ℕ)) : S5Item :=
  ⟨it.1, it.2.map (fun p => S5Op.partC p.1 p.2)⟩


private lemma s5S1ToItem_props (it : ℕ × List (ℕ × ℕ)) :
    (s5S1ToItem it).deg = it.1 ∧
    ((s5S1ToItem it).ops = [] ↔ it.2 = []) ∧
    ((s5S1ToItem it).valid true ↔ 2 ≤ it.1 ∧ attValid it.2) ∧
    (s5S1ToItem it).dF = attDF it.2 ∧
    (s5S1ToItem it).ds = attS it.2 ∧
    (s5S1ToItem it).dbw = attB it.2 ∧
    (s5S1ToItem it).dbc = 0 ∧
    (s5S1ToItem it).bExt = Multiset.replicate (attB1 it.2) 1 ∧
    (s5S1ToItem it).cExt = attC it.2 := by
  have hops : ∀ L : List (ℕ × ℕ),
      (s5OpsValid true (L.map (fun p => S5Op.partC p.1 p.2)) ↔ attValid L) ∧
      s5OpsDF (L.map (fun p => S5Op.partC p.1 p.2)) = attDF L ∧
      s5OpsDS (L.map (fun p => S5Op.partC p.1 p.2)) = attS L ∧
      s5OpsDBW (L.map (fun p => S5Op.partC p.1 p.2)) = attB L ∧
      s5OpsDBC (L.map (fun p => S5Op.partC p.1 p.2)) = 0 ∧
      s5OpsBExt (L.map (fun p => S5Op.partC p.1 p.2)) = Multiset.replicate (attB1 L) 1 ∧
      s5OpsCExt (L.map (fun p => S5Op.partC p.1 p.2)) = attC L := by
    intro L; induction L with
    | nil => simp [s5OpsValid, attValid, s5OpsDF, attDF, s5OpsDS, attS, s5OpsDBW, attB,
        s5OpsDBC, s5OpsBExt, attB1, s5OpsCExt, attC]
    | cons a r ih =>
      rcases ih with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, s5OpsValid, S5Op.isW, s5OpValid, true_and, hval, attValid,
          List.mem_cons, forall_eq_or_imp]
      · simp only [List.map_cons, s5OpsDF, s5OpDF, hdf, attDF, List.sum_cons]
      · simp only [List.map_cons, s5OpsDS, s5OpDS, hds, attS, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBW, s5OpDBW, hdbw, attB, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBC, s5OpDBC, hdbc, zero_add]
      · simp only [List.map_cons, s5OpsBExt, s5OpBExt, hbext, attB1, List.sum_cons, Multiset.replicate_add]
      · simp only [List.map_cons, s5OpsCExt, s5OpCExt, hcext, attC, Multiset.singleton_add]; rfl
  rcases hops it.2 with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext⟩
  exact ⟨rfl, by simp [s5S1ToItem], by simp only [S5Item.valid, s5S1ToItem, hval], hdf, hds, hdbw, hdbc, hbext, hcext⟩


private lemma s5S1ToItems_agg (L : List (ℕ × List (ℕ × ℕ))) :
    (L.map s5S1ToItem).length = L.length ∧
    ((L.map s5S1ToItem).map S5Item.deg) = L.map Prod.fst ∧
    s5ItemsDF (L.map s5S1ToItem) = (L.map (fun it => attDF it.2)).sum ∧
    s5ItemsDS (L.map s5S1ToItem) = (L.map (fun it => attS it.2)).sum ∧
    s5ItemsWMs (L.map s5S1ToItem) = (L.map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
    s5ItemsBExt (L.map s5S1ToItem) = Multiset.replicate ((L.map (fun it => attB1 it.2)).sum) 1 ∧
    s5ItemsCExt (L.map s5S1ToItem) = (L.map (fun it => attC it.2)).sum := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsWMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases ih with ⟨hlen, hdeg, hdf, hds, hwms, hbext, hcext⟩
    rcases s5S1ToItem_props a with ⟨ha_deg, _, _, ha_df, ha_ds, ha_dbw, _, ha_bext, ha_cext⟩
    refine ⟨by simp [hlen], by simp [ha_deg, hdeg], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, s5ItemsDF, List.sum_cons, ha_df]; dsimp only [s5ItemsDF] at hdf; rw [hdf]
    · simp only [List.map_cons, s5ItemsDS, List.sum_cons, ha_ds]; dsimp only [s5ItemsDS] at hds; rw [hds]
    · simp only [List.map_cons, s5ItemsWMs, ha_deg, ha_dbw, ← Multiset.cons_coe]; dsimp only [s5ItemsWMs] at hwms; rw [hwms]
    · simp only [List.map_cons, s5ItemsBExt, List.sum_cons, ha_bext, Multiset.replicate_add]; dsimp only [s5ItemsBExt] at hbext; rw [hbext]
    · simp only [List.map_cons, s5ItemsCExt, List.sum_cons, ha_cext]; dsimp only [s5ItemsCExt] at hcext; rw [hcext]


private lemma s5SortItems_agg_and_u0 (L : List S5Item) (hne : L ≠ [])
    (hdeg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    let Ls := s5SortItems L
    let d0 := (L.head hne).deg
    Ls.length = L.length ∧
    (Ls : Multiset S5Item) = (L : Multiset S5Item) ∧
    List.Pairwise s5LexItems Ls ∧
    (Ls.map S5Item.deg).sum = (L.map S5Item.deg).sum ∧
    s5ItemsDF Ls = s5ItemsDF L ∧
    s5ItemsDS Ls = s5ItemsDS L ∧
    s5ItemsWMs Ls = s5ItemsWMs L ∧
    s5ItemsCMs Ls = s5ItemsCMs L ∧
    s5ItemsBExt Ls = s5ItemsBExt L ∧
    s5ItemsCExt Ls = s5ItemsCExt L ∧
    (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).deg = d0 ∧
    (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).dF =
      (L.map (fun it => (it.deg, it.dF))).foldl (fun m x => if x.1 = d0 then max m x.2 else m) 0 := by
  rcases s5SortItems_props L with ⟨hlen, hms, _⟩
  have hlex := s5SortItems_lex_pw L
  have hpos : 0 < (s5SortItems L).length := by rw [hlen]; exact List.length_pos_of_ne_nil hne
  have hms_sum : ∀ f : S5Item → ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hms_map : ∀ f : S5Item → ℕ, ((s5SortItems L).map f : Multiset ℕ) = (L.map f : Multiset ℕ) := fun f => by
    have := congrArg (fun m : Multiset S5Item => m.map f) hms; simpa using this
  have hms_sumM : ∀ f : S5Item → Multiset ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hmem_L : ∀ x, x ∈ s5SortItems L ↔ x ∈ L := fun x => by
    rw [← Multiset.mem_coe, hms, Multiset.mem_coe]
  have hs0_mem : (s5SortItems L)[0]'hpos ∈ L := (hmem_L _).mp (List.getElem_mem hpos)
  have hle1 : ((s5SortItems L)[0]'hpos).deg ≤ (L.head hne).deg := by
    rcases list_head_rel_of_pairwise hdeg_pw hne hs0_mem with heq | hrel
    · rw [heq]
    · exact hrel
  have hge_all : ∀ x ∈ L, ((s5SortItems L)[0]'hpos).deg ≥ x.deg ∧
      (x.deg = ((s5SortItems L)[0]'hpos).deg → x.dF ≤ ((s5SortItems L)[0]'hpos).dF) := fun x hx => by
    have hx' : x ∈ s5SortItems L := (hmem_L x).mpr hx
    rcases list_head_rel_of_pairwise hlex (List.ne_nil_of_length_pos hpos) hx' with heq | hrel
    · rw [List.head_eq_getElem] at heq; rw [heq]; exact ⟨le_rfl, fun _ => le_rfl⟩
    · rw [List.head_eq_getElem] at hrel
      rcases hrel with hgt | ⟨heq, hle⟩
      · exact ⟨by omega, fun _ => by omega⟩
      · exact ⟨by omega, fun _ => by omega⟩
  have hhd_deg : ((s5SortItems L)[0]'hpos).deg = (L.head hne).deg :=
    le_antisymm hle1 (hge_all _ (List.head_mem hne)).1
  have hfold_props : ∀ (xs : List (ℕ × ℕ)) (init d0 : ℕ),
      init ≤ xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init ∧
      (∀ x ∈ xs, x.1 = d0 → x.2 ≤ xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init) ∧
      (xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init = init ∨
        ∃ x ∈ xs, x.1 = d0 ∧ xs.foldl (fun m x => if x.1 = d0 then max m x.2 else m) init = x.2) := by
    intro xs; induction xs with
    | nil => intro init d0; exact ⟨le_rfl, fun _ h => by simp at h, Or.inl rfl⟩
    | cons a r ih =>
      intro init d0
      simp only [List.foldl_cons]
      by_cases ha : a.1 = d0
      · rw [if_pos ha]
        rcases ih (max init a.2) d0 with ⟨h1, h2, h3⟩
        refine ⟨le_trans (le_max_left _ _) h1, fun x hx hx0 => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxr
          · exact le_trans (le_max_right _ _) h1
          · exact h2 x hxr hx0
        · rcases h3 with heq | ⟨x, hxr, hx0, heq⟩
          · rcases le_total init a.2 with hle | hle
            · exact Or.inr ⟨a, by simp, ha, by rw [heq, max_eq_right hle]⟩
            · exact Or.inl (by rw [heq, max_eq_left hle])
          · exact Or.inr ⟨x, by simp [hxr], hx0, heq⟩
      · rw [if_neg ha]
        rcases ih init d0 with ⟨h1, h2, h3⟩
        refine ⟨h1, fun x hx hx0 => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxr
          · exact absurd hx0 ha
          · exact h2 x hxr hx0
        · rcases h3 with heq | ⟨x, hxr, hx0, heq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨x, by simp [hxr], hx0, heq⟩
  have hu0_eq : ((s5SortItems L)[0]'hpos).dF =
      (L.map (fun it => (it.deg, it.dF))).foldl (fun m x => if x.1 = (L.head hne).deg then max m x.2 else m) 0 := by
    rcases hfold_props (L.map (fun it => (it.deg, it.dF))) 0 (L.head hne).deg with ⟨_, hge_f, hmem_f⟩
    apply le_antisymm
    · exact hge_f _ (List.mem_map_of_mem hs0_mem) hhd_deg
    · rcases hmem_f with h0 | ⟨p, hp, hp0, hfeq⟩
      · rw [h0]; exact Nat.zero_le _
      · rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        rw [hfeq]; exact (hge_all x hx).2 (hp0.trans hhd_deg.symm)
  exact ⟨hlen, hms, hlex, hms_sum S5Item.deg, hms_sum S5Item.dF, hms_sum S5Item.ds,
    hms_map (fun it => it.deg + it.dbw), hms_map (fun it => it.deg + it.dbc),
    hms_sumM S5Item.bExt, hms_sumM S5Item.cExt, hhd_deg, hu0_eq⟩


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


private lemma list_eq_of_pairwise_ge_of_coe_eq :
    ∀ (L1 L2 : List ℕ), List.Pairwise (· ≥ ·) L1 → List.Pairwise (· ≥ ·) L2 →
      (L1 : Multiset ℕ) = (L2 : Multiset ℕ) → L1 = L2 := by
  intro L1; induction L1 with
  | nil => intro L2 _ _ h; cases L2 with | nil => rfl | cons _ _ => exfalso; have := congrArg Multiset.card h; simp at this
  | cons a r1 ih =>
    intro L2 hp1 hp2 hms
    cases L2 with
    | nil => simp at hms
    | cons b r2 =>
      have ha_in : a ∈ b :: r2 := Multiset.mem_coe.mp (by rw [← hms]; simp)
      have hb_in : b ∈ a :: r1 := Multiset.mem_coe.mp (by rw [hms]; simp)
      have hab : b ≤ a := by
        rcases List.mem_cons.mp hb_in with rfl | hr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp1).1 b hr
      have hba : a ≤ b := by
        rcases List.mem_cons.mp ha_in with rfl | hr
        · exact le_rfl
        · exact (List.pairwise_cons.mp hp2).1 a hr
      have heq : a = b := le_antisymm hba hab
      subst heq
      have hms' : (r1 : Multiset ℕ) = (r2 : Multiset ℕ) := by
        rw [← Multiset.cons_coe, ← Multiset.cons_coe] at hms
        exact (Multiset.cons_inj_right a).mp hms
      exact congrArg (a :: ·) (ih r2 (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2 hms')


private lemma s5_attach_first_loop_sim4 :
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
        (∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 ≤ m_fin) ∧
        (m_fin = 0 ∨ ∃ it ∈ b_fin, ∃ p ∈ it.2, p.1 - p.2 = m_fin) ∧
        (1 ≤ b₁ → 1 ≤ b₁_fin) ∧
        co.foldl stage1Step4 (b_cur.map (fun r => (r.1, attDF r.2)), sr, 0, m) =
          (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length, m_fin) := by
  intro n; induction n with
  | zero =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr m hlen _ _ hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hm_le hm_ex
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    exact ⟨b_cur, [], b₁, sr, m, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, hm_le, hm_ex, id, rfl⟩
  | succ n ih =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr m hlen hM3 hc1 hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hm_le hm_ex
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
          hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, hm_le, hm_ex, id, hfold⟩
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
                hcopw, hco_bd, hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv,
                hdeg2_inv, hm_le, hm_ex, id, hfold⟩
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
                rcases (hmem_bn (b_next.head hne)).mp (List.head_mem hne) with heq | htl
                · rw [heq]; dsimp only [it0']; omega
                · exact h0_dom _ htl
              have hinv' := s5_attach_first_step_inv hM3 hy_bd hk1 hksr hneed_b1 hit1_eq2_sr
                h1_dom hhd_le0 (hinv (by simp)) rfl hbn_ms
              have hsrc' : (sr - k) + 3 ≤ M + co_tl.length + c₁ := by
                simp only [List.length_cons] at hsrc; clear * - hsrc hk1 hksr; omega
              have hY3' : Y_top ≤ 3 → (sr - k) + 3 ≤ M + (b₁ - (y - 1 - k)) := fun hY3le => by
                have h0 := hY3 hY3le; clear * - h0 hY3le hy_bd hk1 hksr hky hneed_b1; omega
              have hatt_inv' := s5_attach_first_step_att h0_ge4 hy_bd.2 h0_dom h1_dom rfl hbn_ms hatt_inv
              have hdeg2_inv' := s5_attach_first_step_deg2 h0_ge4 hbpw h0_dom hstop34 hkmk hbn_ms hdeg2_inv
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
                hsrc' hY3' hatt_inv' hdeg2_inv' hm_le' hm_ex' with
                ⟨b_fin, co_fin, b₁_fin, sr_fin, m_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                 hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2,
                 hf_mle, hf_mex, hf_b1pos, hf_fold⟩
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
                hf_c.trans hms_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2, hf_mle, hf_mex,
                fun hb1 => hf_b1pos (Nat.sub_pos_of_lt (hlt_b1 hb1)), hfold⟩


private lemma s5_exitA_not33_D0 {M : ℕ} {b c : Multiset ℕ} {bL cL : List ℕ}
    {b_fin_raw : List (ℕ × List (ℕ × ℕ))} {b1 c_in : List S5Item}
    (hM3 : 3 ≤ M) (hMcL : M ≤ cL.length)
    (hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y))
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hbL_len : bL.length = M) (hb1_len : b1.length = M) (hcin_len : c_in.length = M)
    (hcin_0_eq : (c_in[0]'(by clear * - hM3 hcin_len; omega)).deg = cL[0]'(by clear * - hM3 hMcL; omega))
    (hb1_lex : List.Pairwise s5LexItems b1)
    (hf_all : ∀ it ∈ b_fin_raw, 2 ≤ it.1 ∧ attValid it.2)
    (hb1_ms_deg : (b1.map S5Item.deg : Multiset ℕ) = (b_fin_raw.map Prod.fst : Multiset ℕ))
    (hf_b : (b_fin_raw.map (fun it => it.1 + attB it.2) : Multiset ℕ) = (bL : Multiset ℕ))
    (hraw_df_eq : s5ItemsDF b1 = (b_fin_raw.map (fun r => attDF r.2)).sum)
    (hcin_df0 : s5ItemsDF c_in = 0) :
    s5ItemsDF b1 + s5ItemsDF c_in = 0 →
      ¬ ((b1[0]'(by clear * - hM3 hb1_len; omega)).deg = 3 ∧ (c_in[0]'(by clear * - hM3 hcin_len; omega)).deg = 3) := by
  intro hD0 ⟨hb3, hc3⟩
  have hraw_df0 : (b_fin_raw.map (fun r => attDF r.2)).sum = 0 := by
    rw [hcin_df0, add_zero, hraw_df_eq] at hD0; exact hD0
  have hraw_nil : ∀ r ∈ b_fin_raw, r.2 = [] := fun r hr => by
    have h0 : attDF r.2 = 0 := Nat.eq_zero_of_le_zero (hraw_df0 ▸ List.le_sum_of_mem (List.mem_map_of_mem hr))
    cases h2 : r.2 with
    | nil => rfl
    | cons p rest =>
      have hp := (hf_all r hr).2 p (by simp [h2])
      simp only [h2, attDF, List.map_cons, List.sum_cons] at h0; clear * - hp h0; omega
  have hms_bL : (b1.map S5Item.deg : Multiset ℕ) = (bL : Multiset ℕ) := by
    have h2 : b_fin_raw.map Prod.fst = b_fin_raw.map (fun it => it.1 + attB it.2) :=
      List.map_congr_left (fun r hr => by simp [hraw_nil r hr, attB])
    rw [hb1_ms_deg, h2, hf_b]
  have hlist_bL : b1.map S5Item.deg = bL :=
    list_eq_of_pairwise_ge_of_coe_eq _ _
      (by rw [List.pairwise_map]; exact hb1_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega))
      hbL_pw hms_bL
  have hb1_ne : b1 ≠ [] := by intro h; rw [h] at hb1_len; simp at hb1_len; clear * - hb1_len hM3; omega
  have hbL_ne : bL ≠ [] := by intro h; rw [h] at hbL_len; simp at hbL_len; clear * - hbL_len hM3; omega
  have hbL0_eq : bL[0]'(by clear * - hM3 hbL_len; omega) = 3 := by
    have h0 := congrArg (fun L : List ℕ => L.headD 0) hlist_bL
    have hL1 : (b1.map S5Item.deg).headD 0 = (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by
      rcases List.exists_cons_of_ne_nil hb1_ne with ⟨a, tl, hb1e⟩; simp [hb1e]
    have hL2 : bL.headD 0 = bL[0]'(by clear * - hM3 hbL_len; omega) := by
      rcases List.exists_cons_of_ne_nil hbL_ne with ⟨a, tl, hbLe⟩; simp [hbLe]
    rw [← hL2, ← h0, hL1, hb3]
  have hcL0_eq : cL[0]'(by clear * - hM3 hMcL; omega) = 3 := by rw [← hcin_0_eq, hc3]
  rcases hge4 with ⟨x, hx, hx4⟩ | ⟨y, hy, hy4⟩
  · have hx_in : x ∈ bL := Multiset.mem_coe.mp (by rw [hbL_ms]; exact Multiset.mem_filter.mpr ⟨hx, by clear * - hx4; omega⟩)
    rcases List.getElem_of_mem hx_in with ⟨i, hi, rfl⟩
    have hle : bL[i]'hi ≤ bL[0]'(by clear * - hM3 hbL_len; omega) := by
      cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
    clear * - hle hx4 hbL0_eq; omega
  · have hy_in : y ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
    rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
    have hle : cL[i]'hi ≤ cL[0]'(by clear * - hM3 hMcL; omega) := by
      cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
    clear * - hle hy4 hcL0_eq; omega


private lemma s5_exitA_setup_light {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hbl3 : 3 ≤ bL.length) (hblc : bL.length ≤ cL.length)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hb_ge3 : ∃ x ∈ b, 3 ≤ x)
    (hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3)
    (hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y))
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hrem0 : ((cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)).2.2.1 = 0) :
    let M := bL.length
    let st := (cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)
    let dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
    ∃ (b1 c_in : List S5Item) (b₁_fin sr1 : ℕ)
      (hM3 : 3 ≤ M) (hb1l : b1.length = M) (hcinl : c_in.length = M),
      List.Pairwise s5LexItems b1 ∧ (∀ it ∈ b1, it.valid true) ∧
      3 ≤ (b1[0]'(by clear * - hM3 hb1l; omega)).deg ∧
      List.Pairwise s5LexItems c_in ∧ (∀ it ∈ c_in, it.valid false ∧ it.ops = []) ∧
      3 ≤ (c_in[0]'(by clear * - hM3 hcinl; omega)).deg ∧
      1 ≤ b₁_fin ∧ 1 ≤ c.count 1 ∧
      (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + c.count 1 ∧
      (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + c.count 1 ∧
      p + q + t = (2 * M + 1) + s5ItemsDF b1 + s5ItemsDF c_in + b₁_fin + c.count 1 ∧
      d = p + q + t + sr1 + s5ItemsDS b1 + s5ItemsDS c_in ∧
      sr1 + 3 ≤ M + c.count 1 ∧ sr1 + 3 ≤ M + b₁_fin ∧
      (s5ItemsDF b1 + s5ItemsDF c_in = 0 →
        ¬ ((b1[0]'(by clear * - hM3 hb1l; omega)).deg = 3 ∧ (c_in[0]'(by clear * - hM3 hcinl; omega)).deg = 3)) ∧
      (∀ it ∈ b1, ∀ op ∈ it.ops, (∃ y k, op = S5Op.partC y k) ∧ s5OpDF op ≤ st.2.2.2) ∧
      (st.2.2.2 = 0 ∨ ∃ it ∈ b1, ∃ op ∈ it.ops, s5OpDF op = st.2.2.2) ∧
      (∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨ ∃ op ∈ it.ops, 2 * it.dF ≤ s5ItemsDF b1 + s5OpDF op) ∧
      st.2.1 = sr1 ∧ dcap = s5DcapAll b1 c_in ∧
      ((∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr1 + s5ItemsDS b1 + s5ItemsDS c_in) 1 ∧
        fullCycleType y = s5ItemsWMs b1 + s5ItemsBExt b1 + s5ItemsBExt c_in + Multiset.replicate b₁_fin 1 ∧
        fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + Multiset.replicate (c.count 1) 1 ∧
        x * y * z = 1 ∧ Transitive x y z) →
       ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z) := by
  intro M st dcap
  rcases s5_desc_branch_facts hb hbL_ms with ⟨hbL_len, hbL_ge2, hb_split, hbL_sum, hb_card⟩
  rcases s5_desc_branch_facts hc hcL_ms with ⟨hcL_len, hcL_ge2, hc_split, hcL_sum, hc_card⟩
  have hM3 : 3 ≤ M := hbl3
  have hMcL : M ≤ cL.length := hblc
  set b₁ := b.count 1
  set c₁ := c.count 1
  have hb1 : 1 ≤ b₁ := Multiset.count_pos.mpr h1b
  have hc1 : 1 ≤ c₁ := Multiset.count_pos.mpr h1c
  have ha_card : a.card = s + 3 := by rw [ha_eq]; simp
  let c_in_nat := cL.take M
  let co_init := cL.drop M
  have hc_sp_list : c_in_nat ++ co_init = cL := List.take_append_drop M cL
  have hc_in_len : c_in_nat.length = M := by simp [c_in_nat, hMcL]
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
    clear * - heuler ha_card hb_card hc_card hc_len_sp hbL_sum; dsimp only [M] at hc_len_sp ⊢; omega
  have hsum2_init : bL.sum + b₁ = c_in_nat.sum + co_init.sum + c₁ := by
    clear * - hbL_sum hcL_sum hc_sum_sp; omega
  have hsum_f_init : p + q + t = (2 * M + 1) + b₁ + c₁ + co_init.length := by
    clear * - heuler ha_card hb_card hc_card hc_len_sp hdA; dsimp only [M] at hc_len_sp ⊢; omega
  have hsrb_init : s + 3 ≤ M + b₁ := by clear * - hab ha_card hb_card; dsimp only [M]; omega
  have hsrc_init : s + 3 ≤ M + co_init.length + c₁ := by clear * - hac ha_card hc_card hc_len_sp; omega
  have hbL0_ge3 : 3 ≤ bL[0]'(by clear * - hM3; exact Nat.lt_of_lt_of_le (by omega) hM3) := by
    rcases hb_ge3 with ⟨x, hx, hx3⟩
    have hx_in : x ∈ bL := Multiset.mem_coe.mp (by rw [hbL_ms]; exact Multiset.mem_filter.mpr ⟨hx, by clear * - hx3; omega⟩)
    rcases List.getElem_of_mem hx_in with ⟨i, hi, rfl⟩
    cases i with | zero => exact hx3 | succ m =>
      exact le_trans hx3 (list_pairwise_ge_getElem hbL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
  have hc_in0_ge3 : 3 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) := by
    have h0 : c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) = cL[0]'(by clear * - hM3 hMcL; omega) := by simp [c_in_nat]
    rw [h0]
    rcases hc_nu3 with ⟨y, hy, hy4⟩ | h3
    · have hy_in : y ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
      rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
      cases i with | zero => omega | succ m =>
        exact le_trans (by omega) (list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
    · have h3m : 3 ∈ c := Multiset.count_pos.mp (by clear * - h3; omega)
      have h3in : 3 ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨h3m, by omega⟩)
      rcases List.getElem_of_mem h3in with ⟨i, hi, heq⟩
      cases i with
      | zero => rw [heq]
      | succ m => rw [← heq]; exact list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  let b_s1_init : List (ℕ × List (ℕ × ℕ)) := bL.map (fun x => (x, []))
  have hbs1_len : b_s1_init.length = M := by simp [b_s1_init, M]
  have hbs1_pw : List.Pairwise s5LexStage1 b_s1_init := by
    dsimp only [b_s1_init]; rw [List.pairwise_map]
    exact hbL_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, attDF]; omega)
  have hbs1_map1 : b_s1_init.map Prod.fst = bL := by simp [b_s1_init, Function.comp_def]
  have hbs1_zero_att : ∀ it ∈ b_s1_init, it.2 = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, _, rfl⟩; rfl
  rcases s5_attach_first_loop_sim4 co_init.length (M := M) (c₁ := c₁) (Y_top := Y_top) (c_in_sum := c_in_nat.sum)
      b_s1_init co_init b₁ s 0 rfl hM3 hc1 hbs1_len hbs1_pw
      (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hbL_ge2 x hx, fun _ hp => by simp at hp⟩)
      (fun hne => by rw [List.head_eq_getElem hne]; simp only [b_s1_init, List.getElem_map]; exact hbL0_ge3)
      hco_pw hco_bd hcin_lb (by rw [hbs1_map1]; exact hsum1_init) (by rw [hbs1_map1]; exact hsum2_init)
      (fun _ => Or.inr hsrb_init) hsrc_init (fun _ => hsrb_init)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (fun it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF]))
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (Or.inl rfl) with
    ⟨b_fin_raw, co1, b₁_fin, sr1, m_fin, hf_len, hf_pw, hf_all, hf_hd, _, _,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, _, _, hf_d2, hf_mle, hf_mex, hf_b1pos, hf_fold⟩
  have hmap_init : b_s1_init.map (fun r => (r.1, attDF r.2)) = bL.map (·, 0) := by
    simp [b_s1_init, attDF]
  have hst_eq : st = (b_fin_raw.map (fun r => (r.1, attDF r.2)), sr1, co1.length, m_fin) := by
    dsimp only [st]; change co_init.foldl stage1Step4 (bL.map (·, 0), s, 0, 0) = _
    rw [← hmap_init]; exact hf_fold
  have hco1_nil : co1 = [] := by
    have hlen0 : co1.length = 0 := by
      have h := congrArg (fun x => x.2.2.1) hst_eq; exact h.symm.trans hrem0
    exact List.eq_nil_of_length_eq_zero hlen0
  subst hco1_nil
  simp only [List.length_nil, List.sum_nil, add_zero, Multiset.coe_nil, zero_add] at hf_s1 hf_s2 hf_c hf_src
  let c_in : List S5Item := c_in_nat.map (fun x => ⟨x, []⟩)
  let b1_unsort : List S5Item := b_fin_raw.map s5S1ToItem
  let b1 : List S5Item := s5SortItems b1_unsort
  have hcin_len : c_in.length = M := by simp [c_in, hc_in_len]
  have hcin_deg : c_in.map S5Item.deg = c_in_nat := by simp [c_in, Function.comp_def]
  have hcin_lex : List.Pairwise s5LexItems c_in := by
    dsimp only [c_in]; rw [List.pairwise_map]
    exact hc_in_pw.imp (fun {x y} h => by dsimp only [s5LexItems, S5Item.dF, s5OpsDF]; omega)
  have hcin_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
    have hx_in : x ∈ cL := by rw [← hc_sp_list]; exact List.mem_append_left _ hx
    exact ⟨⟨hcL_ge2 x hx_in, trivial⟩, rfl⟩
  have hcin0 : 3 ≤ (c_in[0]'(by clear * - hM3 hcin_len; omega)).deg := by simp [c_in]; exact hc_in0_ge3
  have hcin_df0 : s5ItemsDF c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hcin_all it hit).2, s5OpsDF])
  have hcin_ds0 : s5ItemsDS c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hcin_all it hit).2, s5OpsDS])
  have hcin_bext0 : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hcin_all it hit).2, s5OpsBExt])
  have hcin_cext0 : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hcin_all it hit).2, s5OpsCExt])
  have hcin_cms : s5ItemsCMs c_in = (c_in_nat : Multiset ℕ) := by
    dsimp only [s5ItemsCMs, c_in]; rw [List.map_map]; congr 1
    simp [Function.comp_def, S5Item.dbc, s5OpsDBC]
  have hbf_raw_ne : b_fin_raw ≠ [] := by intro h; rw [h] at hf_len; simp at hf_len; omega
  have hb1u_ne : b1_unsort ≠ [] := by simp [b1_unsort, hbf_raw_ne]
  have hb1u_deg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b1_unsort := by
    dsimp only [b1_unsort]; rw [List.pairwise_map]
    exact hf_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, s5S1ToItem] at h ⊢; omega)
  rcases s5S1ToItems_agg b_fin_raw with ⟨hb1u_len, hb1u_deg, hb1u_df, hb1u_ds, hb1u_wms, hb1u_bext, hb1u_cext⟩
  rcases s5SortItems_agg_and_u0 b1_unsort hb1u_ne hb1u_deg_pw with
    ⟨hb1_len_u, hb1_ms_u, hb1_lex, hb1_dsum, hb1_df, hb1_ds, hb1_wms, _, hb1_bext, hb1_cext, hb1_hd_deg, _⟩
  have hb1_len : b1.length = M := by dsimp only [b1]; rw [hb1_len_u, hb1u_len, hf_len]
  have hb1_ne : b1 ≠ [] := by intro h; rw [h] at hb1_len; simp at hb1_len; omega
  have hb1_mem : ∀ it, it ∈ b1 ↔ ∃ raw ∈ b_fin_raw, it = s5S1ToItem raw := fun it => by
    dsimp only [b1]; rw [← Multiset.mem_coe, hb1_ms_u, Multiset.mem_coe]
    simp only [b1_unsort, List.mem_map, eq_comm]
  have hb1_all : ∀ it ∈ b1, it.valid true := fun it hit => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩; exact (s5S1ToItem_props r).2.2.1.mpr (hf_all r hr)
  have hb1u_hd_eq : b1_unsort.head hb1u_ne = s5S1ToItem (b_fin_raw.head hbf_raw_ne) := by
    dsimp only [b1_unsort]; exact List.head_map hb1u_ne
  have hb1_hd_deg_raw : (b1[0]'(by clear * - hM3 hb1_len; omega)).deg = (b_fin_raw.head hbf_raw_ne).1 := by
    simpa [b1, hb1u_hd_eq, (s5S1ToItem_props _).1] using hb1_hd_deg
  have hb1_0 : 3 ≤ (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by
    rw [hb1_hd_deg_raw]; exact hf_hd hbf_raw_ne
  have hinit_b : (b_s1_init.map (fun it => it.1 + attB it.2) : Multiset ℕ) = (bL : Multiset ℕ) := by
    dsimp only [b_s1_init]; rw [List.map_map]; congr 1; simp [Function.comp_def, attB]
  have hinit_b1 : (b_s1_init.map (fun it => attB1 it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attB1])
  have hinit_s : (b_s1_init.map (fun it => attS it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attS])
  have hinit_c : (b_s1_init.map (fun it => attC it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attC])
  have hsr_ds_eq : sr1 + s5ItemsDS b1 = s := by
    rw [hb1_ds, hb1u_ds]; rw [hinit_s, add_zero] at hf_s; exact hf_s
  have hb_ms_back : s5ItemsWMs b1 + s5ItemsBExt b1 + s5ItemsBExt c_in + Multiset.replicate b₁_fin 1 = b := by
    rw [hb1_wms, hb1_bext, hb1u_wms, hb1u_bext, hcin_bext0, add_zero, hf_b, hinit_b, hb_split]
    rw [add_assoc, ← Multiset.replicate_add]
    have hb1_eq : (b_fin_raw.map (fun it => attB1 it.2)).sum + b₁_fin = b₁ := by
      rw [hinit_b1, add_zero] at hf_b1; clear * - hf_b1; omega
    rw [hb1_eq]
  have hc_ms_back : s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + Multiset.replicate c₁ 1 = c := by
    rw [hcin_cms, hb1_cext, hb1u_cext, hcin_cext0, add_zero, hc_split, ← hc_sp_list, ← Multiset.coe_add]
    rw [hinit_c, add_zero] at hf_c; rw [hf_c]
  have hsum1_1 : (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + c₁ := by
    rw [hb1_dsum, hb1u_deg]; exact hf_s1
  have hsum2_1 : (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + c₁ := by
    rw [hb1_dsum, hb1u_deg, hcin_deg]; exact hf_s2
  have hdf_b1_eq : s5ItemsDF b1 + b₁_fin = b₁ + co_init.length := by
    have haux_df : ∀ L : List (ℕ × ℕ), attValid L → attDF L = attB1 L + L.length := fun L hL => by
      induction L with | nil => simp [attDF, attB1] | cons p r ihr =>
        have hp := hL p (by simp); have hr := ihr (fun q hq => hL q (by simp [hq]))
        simp only [attDF, attB1, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢; clear * - hp hr; omega
    have hsum_df : (b_fin_raw.map (fun it => attDF it.2)).sum =
        (b_fin_raw.map (fun it => attB1 it.2)).sum + (b_fin_raw.map (fun it => it.2.length)).sum := by
      have h1 : ∀ it ∈ b_fin_raw, attDF it.2 = attB1 it.2 + it.2.length := fun it hit => haux_df it.2 (hf_all it hit).2
      clear * - h1; induction b_fin_raw with | nil => simp | cons a r ih =>
        have ha := h1 a (by simp); have hr := ih (fun x hx => h1 x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons]; clear * - ha hr; omega
    have hcard_c : (b_fin_raw.map (fun it => it.2.length)).sum = co_init.length := by
      have h1 := congrArg Multiset.card hf_c
      rw [hinit_c, add_zero, Multiset.coe_card] at h1
      have h2 : ((b_fin_raw.map (fun it => attC it.2)).sum).card = (b_fin_raw.map (fun it => it.2.length)).sum := by
        clear * - ; induction b_fin_raw with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]; simp [attC]
      rw [h2] at h1; exact h1
    rw [hb1_df, hb1u_df, hsum_df]; rw [hinit_b1, add_zero] at hf_b1; clear * - hf_b1 hcard_c; omega
  have hsum_f_1 : p + q + t = (2 * M + 1) + s5ItemsDF b1 + s5ItemsDF c_in + b₁_fin + c₁ := by
    rw [hcin_df0, add_zero]; clear * - hsum_f_init hdf_b1_eq; omega
  have hd_1 : d = p + q + t + sr1 + s5ItemsDS b1 + s5ItemsDS c_in := by
    rw [hcin_ds0, add_zero]; clear * - hdA hsr_ds_eq; omega
  have hsrb_1 : sr1 + 3 ≤ M + b₁_fin := by
    rcases hf_inv hbf_raw_ne with hleY | hok
    · have hb_leY : ∀ r ∈ b_fin_raw, r.1 ≤ Y_top := fun r hr => by
        rcases list_head_rel_of_pairwise hf_pw hbf_raw_ne hr with rfl | hrel
        · exact hleY
        · dsimp only [s5LexStage1] at hrel; omega
      have hb_sum_le : (b_fin_raw.map Prod.fst).sum ≤ M * Y_top := by
        have h1 : (b_fin_raw.map Prod.fst).sum ≤ (b_fin_raw.map Prod.fst).length * Y_top := by
          clear * - hb_leY; induction b_fin_raw with | nil => simp | cons a r ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have ha := hb_leY a (by simp); have hr := ih (fun z hz => hb_leY z (by simp [hz]))
            clear * - ha hr; omega
        simpa [hf_len] using h1
      have hc1_le : c₁ ≤ b₁_fin := by clear * - hb_sum_le hcin_lb hf_s2; omega
      clear * - hf_src hc1_le; omega
    · exact hok
  have hb1_ms_deg : (b1.map S5Item.deg : Multiset ℕ) = (b_fin_raw.map Prod.fst : Multiset ℕ) := by
    rw [← hb1u_deg, ← Multiset.map_coe, ← Multiset.map_coe]
    exact congrArg (Multiset.map S5Item.deg) hb1_ms_u
  have hdeg_list_eq : st.1.map Prod.fst = b1.map S5Item.deg := by
    have hst_fst : st.1.map Prod.fst = b_fin_raw.map Prod.fst := by
      rw [hst_eq]; simp [List.map_map, Function.comp_def]
    rw [hst_fst]
    apply list_eq_of_pairwise_ge_of_coe_eq
    · rw [List.pairwise_map]; exact hf_pw.imp (fun {x y} h => by dsimp only [s5LexStage1] at h; omega)
    · rw [List.pairwise_map]; exact hb1_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    · exact hb1_ms_deg.symm
  have hdcap_eq : dcap = s5DcapAll b1 c_in := by
    have h1 : st.1.map (fun x => x.1 - 2) = b1.map (fun it => it.deg - 2) := by
      have hL : st.1.map (fun x => x.1 - 2) = (st.1.map Prod.fst).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : b1.map (fun it => it.deg - 2) = (b1.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hdeg_list_eq]
    have h2 : (cL.take M).map (· - 2) = c_in.map (fun it => it.deg - 2) := by
      have hR : c_in.map (fun it => it.deg - 2) = (c_in.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hR, hcin_deg]
    dsimp only [dcap]; change (((st.1.map (fun x => x.1 - 2)).zip ((cL.take M).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1 = _
    rw [h1, h2, ← s5DcapAll_add_one_eq b1 c_in (by clear * - hM3; omega) hb1_len hcin_len hb1_0 hcin0]; omega
  have hnot33_D0 : s5ItemsDF b1 + s5ItemsDF c_in = 0 →
      ¬ ((b1[0]'(by clear * - hM3 hb1_len; omega)).deg = 3 ∧ (c_in[0]'(by clear * - hM3 hcin_len; omega)).deg = 3) :=
    s5_exitA_not33_D0 hM3 hMcL hge4 hbL_pw hbL_ms hcL_pw hcL_ms rfl hb1_len hcin_len
      (by simp [c_in, c_in_nat]) hb1_lex hf_all hb1_ms_deg (hf_b.trans hinit_b) (hb1_df.trans hb1u_df) hcin_df0
  have hops_max : ∀ it ∈ b1, ∀ op ∈ it.ops, (∃ y k, op = S5Op.partC y k) ∧ s5OpDF op ≤ st.2.2.2 := fun it hit op hop => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hop with ⟨p, hp, rfl⟩
    refine ⟨⟨p.1, p.2, rfl⟩, ?_⟩
    rw [hst_eq]; exact hf_mle r hr p hp
  have hm_ex_b1 : st.2.2.2 = 0 ∨ ∃ it ∈ b1, ∃ op ∈ it.ops, s5OpDF op = st.2.2.2 := by
    rw [hst_eq]
    rcases hf_mex with h0 | ⟨r, hr, p, hp, heq⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s5S1ToItem r, (hb1_mem _).mpr ⟨r, hr, rfl⟩, S5Op.partC p.1 p.2, List.mem_map_of_mem hp, heq⟩
  have hdeg2_b1 : ∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨ ∃ op ∈ it.ops, 2 * it.dF ≤ s5ItemsDF b1 + s5OpDF op := fun it hit hd2 => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    rw [(s5S1ToItem_props r).2.2.2.1, hb1_df, hb1u_df]
    rcases hf_d2 r hr hd2 with h0 | ⟨p, hp, hle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨S5Op.partC p.1 p.2, List.mem_map_of_mem hp, hle⟩
  refine ⟨b1, c_in, b₁_fin, sr1, hM3, hb1_len, hcin_len, hb1_lex, hb1_all, hb1_0,
    hcin_lex, hcin_all, hcin0, hf_b1pos hb1, hc1, hsum1_1, hsum2_1, hsum_f_1, hd_1,
    hf_src, hsrb_1, hnot33_D0, hops_max, hm_ex_b1, hdeg2_b1, by rw [hst_eq], hdcap_eq, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, by rw [hy, hb_ms_back], by rw [hz, hc_ms_back], hxyz, htr⟩
  rw [hcin_ds0, add_zero, hsr_ds_eq] at hx
  rw [hx, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]



private def s5OpToPair : S5Op → ℕ × ℕ
  | .partC y k => (y, k)
  | _ => (0, 0)

private lemma s5_partC_ops_eval (L : List S5Op)
    (hpC : ∀ op ∈ L, ∃ y k, op = S5Op.partC y k)
    (hv : s5OpsValid true L) :
    s5OpsDF L = ((L.map s5OpToPair).map (fun z => z.1 - z.2)).sum ∧
    s5OpsDS L = ((L.map s5OpToPair).map Prod.snd).sum ∧
    s5OpsDBW L = ((L.map s5OpToPair).map (fun z => z.2 + 1)).sum ∧
    s5OpsBExt L = Multiset.replicate (s5OpsDF L - L.length) 1 ∧
    s5OpsCExt L = ((L.map s5OpToPair).map Prod.fst : Multiset ℕ) ∧
    (L.filter (fun op => decide (s5OpDF op = 1))).length =
      ((L.map s5OpToPair).filter (fun z => decide (z.1 - z.2 = 1))).length ∧
    L.length ≤ s5OpsDF L := by
  induction L with
  | nil => simp [s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsBExt, s5OpsCExt]
  | cons op rest ih =>
    rcases hpC op (List.mem_cons_self ..) with ⟨y, k, rfl⟩
    have hvo : 1 ≤ k ∧ k ≤ y - 1 := hv.2.1
    rcases ih (fun o ho => hpC o (List.mem_cons_of_mem _ ho)) hv.2.2 with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s5OpsDF, s5OpDF, s5OpToPair, h1]
    · simp [s5OpsDS, s5OpDS, s5OpToPair, h2]
    · simp [s5OpsDBW, s5OpDBW, s5OpToPair, h3]
    · simp only [s5OpsBExt, s5OpBExt, h4, ← Multiset.replicate_add]
      congr 1; simp only [s5OpsDF, s5OpDF, List.length_cons]; clear * - hvo h7; omega
    · simp [s5OpsCExt, s5OpCExt, s5OpToPair, h5]
    · simp only [List.map_cons, List.filter_cons, s5OpDF, s5OpToPair]
      by_cases hc : y - k = 1 <;> simp [hc, h6]
    · simp only [s5OpsDF, s5OpDF, List.length_cons]; clear * - hvo h7; omega

private lemma s5_partC_ops_valid_to_pair (L : List S5Op)
    (hpC : ∀ op ∈ L, ∃ y k, op = S5Op.partC y k)
    (hv : s5OpsValid true L) (h2 : ∀ op ∈ L, s5OpDF op ≤ 2) :
    ∀ z ∈ L.map s5OpToPair, 1 ≤ z.2 ∧ z.2 ≤ z.1 - 1 ∧ z.1 - z.2 ≤ 2 := by
  intro z hz
  rcases List.mem_map.mp hz with ⟨op, hop, rfl⟩
  rcases hpC op hop with ⟨y, k, rfl⟩
  have hvo := ((s5e1_s5OpsValid_iff true L).mp hv (.partC y k) hop).2
  have h2o := h2 (.partC y k) hop
  simp only [s5OpValid] at hvo
  simp only [s5OpDF] at h2o
  simp only [s5OpToPair]
  exact ⟨hvo.1, hvo.2, h2o⟩

private lemma s5_partC_items_eval (B : List S5Item)
    (hpC : ∀ it ∈ B, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hv : ∀ it ∈ B, it.valid true) :
    let bS := B.map (fun it => (it.deg, it.ops.map s5OpToPair))
    s5ItemsDF B = (bS.map (fun u => (u.2.map (fun z => z.1 - z.2)).sum)).sum ∧
    s5ItemsDS B = (bS.map (fun u => (u.2.map Prod.snd).sum)).sum ∧
    s5ItemsBExt B = Multiset.replicate (s5ItemsDF B - (bS.map (fun u => u.2.length)).sum) 1 ∧
    s5ItemsWMs B = (bS.map (fun u => u.1 + (u.2.map (fun z => z.2 + 1)).sum) : Multiset ℕ) ∧
    s5ItemsCExt B = ((bS.map (fun u => u.2.map Prod.fst)).flatten : Multiset ℕ) ∧
    (bS.map (fun u => u.2.length)).sum ≤ s5ItemsDF B := by
  induction B with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsBExt, s5ItemsWMs, s5ItemsCExt]
  | cons it rest ih =>
    rcases s5_partC_ops_eval it.ops (hpC it (List.mem_cons_self ..)) (hv it (List.mem_cons_self ..)).2 with
      ⟨h1, h2, h3, h4, h5, _, h7⟩
    rcases ih (fun u hu => hpC u (List.mem_cons_of_mem _ hu)) (fun u hu => hv u (List.mem_cons_of_mem _ hu)) with
      ⟨i1, i2, i3, i4, i5, i6⟩
    dsimp only at i1 i2 i3 i4 i5 i6 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [s5ItemsDF, S5Item.dF, List.map_cons, List.sum_cons, h1] at i1 ⊢; exact congrArg (_ + ·) i1
    · simp only [s5ItemsDS, S5Item.ds, List.map_cons, List.sum_cons, h2] at i2 ⊢; exact congrArg (_ + ·) i2
    · have hhd_be : s5ItemsBExt (it :: rest) = it.bExt + s5ItemsBExt rest := rfl
      have hhd_df : s5ItemsDF (it :: rest) = s5OpsDF it.ops + s5ItemsDF rest := rfl
      have hlen : ((List.map (fun it => (it.deg, List.map s5OpToPair it.ops)) (it :: rest)).map (fun u => u.2.length)).sum =
          it.ops.length + ((rest.map (fun it => (it.deg, List.map s5OpToPair it.ops))).map (fun u => u.2.length)).sum := by
        simp [List.length_map]
      rw [hhd_be, show it.bExt = s5OpsBExt it.ops from rfl, h4, i3, ← Multiset.replicate_add, hhd_df, hlen]
      congr 1; clear * - h7 i6; omega
    · simp only [s5ItemsWMs, S5Item.dbw, List.map_cons, h3, ← Multiset.cons_coe] at i4 ⊢; exact congrArg _ i4
    · simp only [s5ItemsCExt, S5Item.cExt, List.map_cons, List.sum_cons, List.flatten_cons, h5] at i5 ⊢
      exact congrArg (_ + ·) i5
    · have hhd : s5ItemsDF (it :: rest) = s5OpsDF it.ops + s5ItemsDF rest := rfl
      have hlen : ((List.map (fun it => (it.deg, List.map s5OpToPair it.ops)) (it :: rest)).map (fun u => u.2.length)).sum =
          it.ops.length + ((rest.map (fun it => (it.deg, List.map s5OpToPair it.ops))).map (fun u => u.2.length)).sum := by
        simp [List.length_map]
      rw [hhd, hlen]; clear * - h7 i6; omega

private lemma s5_nil_items_eval (C : List S5Item) (hnil : ∀ it ∈ C, it.ops = []) :
    s5ItemsDF C = 0 ∧ s5ItemsDS C = 0 ∧ s5ItemsBExt C = 0 ∧ s5ItemsCExt C = 0 ∧
    s5ItemsCMs C = (C.map S5Item.deg : Multiset ℕ) := by
  induction C with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsBExt, s5ItemsCExt, s5ItemsCMs]
  | cons it rest ih =>
    have h0 := hnil it (List.mem_cons_self ..)
    rcases ih (fun u hu => hnil u (List.mem_cons_of_mem _ hu)) with ⟨i1, i2, i3, i4, i5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [s5ItemsDF, S5Item.dF, h0, s5OpsDF]; exact i1
    · simp [s5ItemsDS, S5Item.ds, h0, s5OpsDS]; exact i2
    · simp [s5ItemsBExt, S5Item.bExt, h0, s5OpsBExt]; exact i3
    · simp [s5ItemsCExt, S5Item.cExt, h0, s5OpsCExt]; exact i4
    · simp only [s5ItemsCMs, S5Item.dbc, h0, s5OpsDBC, add_zero, List.map_cons, ← Multiset.cons_coe] at i5 ⊢
      exact congrArg _ i5

private def s5_dm2_partC_alloc_prop : Prop :=
  ∀ {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M), 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
    ∀ (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M),
    (∀ it ∈ b_cur, it.valid true) → (∀ it ∈ c_in, it.valid false) →
    (∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2) →
    (∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2) →
    (∀ it ∈ c_in, it.ops = []) →
    (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) →
    ((∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)) →
    ∀ (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
    d_00 + d_start + d_end + d_int.sum = sr →
    3 + d_00 + d_start + eb0 = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
    3 + d_00 + d_end + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
    (∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg) →
    eb0 + eb_int.sum = c₁ → ec0 + ec_int.sum = b₁ →
    (0 < d_start → 0 < d_end → js ≠ je) →
    p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ →
    (∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1) →
    (∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) →
    (eb0 + ec0 = 0 →
      (∃ u0 : Fin (M - 1), ∀ v : Fin (M - 1), v ≠ u0 →
        eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0) →
      ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      2 + ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤ (t - M) + q - 1)) →
    (∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg = 3 →
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg = 3 →
      (b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).deg = 2 →
      (c_in[u0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u0.isLt)).deg = 2 + b₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).deg ≤ 3) →
      1 + ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF +
        (c_in[u0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1) →
    (∀ it ∈ c_in, it.deg = 2 → it.dF = 0) →
    (d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0) →
    ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur) →
    d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in →
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z


private lemma s5_originA1_Dm2_run_b_red {d M p q t sr b₁ c₁ Wu : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(hblen.symm ▸ hi)).deg = 2 →
      2 * (b_cur[i]'(hblen.symm ▸ hi)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (u : Fin (M - 1))
    (hu_fail : (1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) + Wu > (t - M) + q - 1 ∧
        2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu_big : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
      s5ItemsDF b_cur + s5ItemsDF c_in)
    (hsr_b : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (c_in[2]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg))
    (hbu3 : 3 ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg)
    (hneed : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      3 + d00' + ds' + eb0' = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      2 + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      (M = 3 → 0 < d00' + ds' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      1 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u : 2 * ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤
      s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hfrom : s5_dm2_partC_alloc_prop)
    (hcost_u : 2 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤ (t - M) + q - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hsum_dF := s5e1_dF_head_add_le hM3
  have hsum_dF2 := s5e1_dF_pair_le hM3
  have hB_le : (b_cur[0]'(by clear * - hblen hM3; omega)).dF + (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF ≤ s5ItemsDF b_cur :=
    hsum_dF b_cur hblen u
  have hC_le : (c_in[0]'(by clear * - hclen hM3; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF ≤ s5ItemsDF c_in :=
    hsum_dF c_in hclen u
  have hsum_f' : p + q + t = (2 * M + 1) + (s5ItemsDF b_cur + s5ItemsDF c_in) + b₁ + c₁ := by clear * - hsum_f; omega
  rcases s5_hub_swap_b_resat_W0 b_cur c_in hM3 hb1 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hsr_b u hbu3
      (by have h := List.pairwise_iff_getElem.mp hbpw_lex 0 (u.val + 1) (by omega) (by omega) (by omega); dsimp only [s5LexItems] at h; omega) with
    ⟨d00', ds', de', js', je', di', ebi', eci', eb0', ec0', hdil', hebl', hecl',
     hbswl, hbswms, hbsw0, hbswk, hbswo, hdt', hb0e', hc0e', hpt', hebt', hect', hne', hd00_W0', hxor_u', hM3_xor'⟩
  let b_sw := (b_cur.set 0 (b_cur[u.val + 1]'(by clear * - hblen; omega))).set (u.val + 1) (b_cur[0]'(by clear * - hblen hM3; omega))
  have hbswl' : b_sw.length = M := hbswl
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
    simpa only [s5ItemsWMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
    simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
    simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
    simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hcb_sw : ∀ v : Fin (M - 1),
      1 + ((b_sw[v.val + 1]'(by clear * - hbswl'; omega)).dF + (c_in[v.val + 1]'(by clear * - hclen; omega)).dF) +
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hbswk]
      have hptu := hpt' u.val u.isLt
      exact hneed d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' (by clear * - hdt'; omega) hc0e' (by clear * - hptu; omega) hebt' hect' hxor_u'
        (by rw [hbsw0] at hb0e'; exact hb0e') (by rw [hbswk] at hptu; clear * - hptu; omega) (fun h3 hdp => hM3_xor' h3 hdp u.val u.isLt)
    · rw [hbswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := v.val) (hebl'.symm ▸ v.isLt))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := v.val) (hecl'.symm ▸ v.isLt))
      exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' hu_fail (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt' hect'; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00' + ds' + de'
        · rcases hM3_xor' hM3_eq hdp v.val v.isLt with hz | hz
          · left; clear * - hz hecv hect' hc1; omega
          · left; clear * - hz hebv hebt' hb1; omega
        · by_cases hlt : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt) ≤ b₁ + c₁ - 1
          · exact Or.inl hlt
          · right
            have hptv := hpt' v.val v.isLt; have hptu := hpt' u.val u.isLt
            have hc_le : (c_in[v.val + 1]'(by clear * - hclen; omega)).deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg := hc_dom _ (List.getElem_mem _)
            have hb_le : (b_sw[v.val + 1]'(by clear * - hbswl'; omega)).deg ≤ (b_sw[u.val + 1]'(by clear * - hbswl'; omega)).deg := by
              rw [hbswk, hbswo (v.val + 1) (by clear * - hblen; omega) (by omega) (fun h => hvu (Fin.ext (by omega)))]
              exact hb_dom _ (List.getElem_mem _)
            have hebu0 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 := by
              have h2s : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ ebi'.sum := by
                have hof : ebi' = List.ofFn (fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn]
                have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt))
                  (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
                rw [Finset.sum_pair hvu] at hle; exact hle
              clear * - h2s hlt hebv hecv hebt' hect'; omega
            have hdi_u : di'[u.val]'(hdil'.symm ▸ u.isLt) ≤ sr := by
              have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := u.val) (hdil'.symm ▸ u.isLt)); clear * - this hdt'; omega
            have hd0' : d00' = 0 ∧ ds' = 0 ∧ de' = 0 := by clear * - hdp; omega
            rcases hd0' with ⟨hd00z, hdsz, hdez⟩
            simp only [hdsz, hdez, ite_self, add_zero] at hptv hptu
            dsimp only [b_sw] at hb_le
            clear * - hlt hebv hecv hebt' hect' hd00z hdsz hdez hptv hptu hc0e' hc_le hb_le hebu0 hdi_u hM3_eq hsrb hb1 hc1; omega)
  have h2D_sw : ∀ v : Fin (M - 1),
      2 * ((b_sw[v.val + 1]'(by clear * - hbswl'; omega)).dF + (c_in[v.val + 1]'(by clear * - hclen; omega)).dF) ≤
        s5ItemsDF b_sw + s5ItemsDF c_in + (b₁ + c₁) := fun v => by
    rw [hms_df]
    by_cases hvu : v = u
    · subst v; rw [hbswk]; exact h2D_u
    · rw [hbswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      clear * - hbv hcv hu_big; omega
  have hres := hfrom (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw c_in hbswl' hclen
    (fun it hit => hb_all it (Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit))) hc_all
    (fun it hit => h2_b it (Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit))) h2_c
    hc_nil (fun it hit => hb_pC it (Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)))
    (Or.inr hc_dom) js' je' di' ebi' eci' hdil' hebl' hecl' hdt' hb0e' hc0e' hpt'
    hebt' hect' hne' (by rw [hms_df]; exact hsum_f) hcb_sw h2D_sw
    (fun _ _ v _ => by
      by_cases hvu : v = u
      · subst v; rw [hbswk]; exact hcost_u
      · rw [hbswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
        have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
        have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
        exact ⟨by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
          fun h3 => by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 h3 hM3; omega⟩)
    (fun u0 v _ _ hc0_3 hbv2 _ hcu0 _ => by
      have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by clear * - hclen hM3; omega) (by clear * - hclen; omega) (by omega)
      dsimp only [s5LexItems] at hlex
      have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
      have hcu_le_c0 : (c_in[u0.val + 1]'(by clear * - hclen; omega)).dF ≤ (c_in[0]'(by clear * - hclen hM3; omega)).dF := by
        clear * - hlex hc0_3 hcu0 hb1_eq; omega
      have hc0_sum := hsum_dF c_in hclen u0
      have h2b : 2 * (b_sw[v.val + 1]'(by clear * - hbswl'; omega)).dF ≤ s5ItemsDF b_cur + 2 := by
        by_cases hik : v.val + 1 = u.val + 1
        · have hv_eq : v = u := Fin.ext (by omega)
          subst v; rw [hbswk] at hbv2; clear * - hbv2 hb0; omega
        · rw [hbswo (v.val + 1) (by clear * - hblen; omega) (by omega) hik] at hbv2 ⊢
          exact h2D_b2 (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) hbv2
      clear * - hcu_le_c0 hc0_sum h2b hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega)
    hc2_df0 hd00_W0'
    (fun ⟨hb3s, hc3s, hsre, hb1e, hc1e⟩ => by
      have hb3o : ∀ it ∈ b_cur, it.deg = 3 := fun it hit => hb3s it (Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit))
      rcases hcaseB_guard ⟨hb3o, hc3s, hsre, hb1e, hc1e⟩ with ⟨h1, _, h3, _⟩
      exfalso
      have hBu_le := h3 _ (List.getElem_mem (n := u.val + 1) (by clear * - hblen; omega))
      have hCu0 : (c_in[u.val + 1]'(by clear * - hclen; omega)).dF = 0 := by simp [S5Item.dF, h1 _ (List.getElem_mem _), s5OpsDF]
      clear * - hBu_le hCu0 hB_le hu_big; omega)
    (by rw [hms_ds]; exact hd)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩



private lemma s5_originA1_Dm2_run_c_red {d M p q t sr b₁ c₁ Wu : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(hblen.symm ▸ hi)).deg = 2 →
      2 * (b_cur[i]'(hblen.symm ▸ hi)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (u : Fin (M - 1))
    (hu_fail : (1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) + Wu > (t - M) + q - 1 ∧
        2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu_big : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
      s5ItemsDF b_cur + s5ItemsDF c_in)
    (hsr_c : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (b_cur[2]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg))
    (hcu3 : 3 ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg)
    (hneed : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1),
      d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + ebi''[u.val]'(hebl''.symm ▸ u.isLt) ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      3 + d00'' + de'' + ec0'' = (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      2 + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      (M = 3 → 0 < d00'' + ds'' + de'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) +
        (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ≤
      s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hfrom : s5_dm2_partC_alloc_prop)
    (hcost_u : 2 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ≤ (t - M) + q - 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hsum_dF := s5e1_dF_head_add_le hM3
  have hsum_dF2 := s5e1_dF_pair_le hM3
  have hB_le : (b_cur[0]'(by clear * - hblen hM3; omega)).dF + (b_cur[u.val + 1]'(by clear * - hblen; omega)).dF ≤ s5ItemsDF b_cur :=
    hsum_dF b_cur hblen u
  have hC_le : (c_in[0]'(by clear * - hclen hM3; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF ≤ s5ItemsDF c_in :=
    hsum_dF c_in hclen u
  have hsum_f' : p + q + t = (2 * M + 1) + (s5ItemsDF b_cur + s5ItemsDF c_in) + b₁ + c₁ := by clear * - hsum_f; omega
  rcases s5_hub_swap_c_resat_W0 b_cur c_in hM3 hc1 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hsr_c u hcu3
      (by have h := List.pairwise_iff_getElem.mp hcpw_lex 0 (u.val + 1) (by omega) (by omega) (by omega); dsimp only [s5LexItems] at h; omega) with
    ⟨d00'', ds'', de'', js'', je'', di'', ebi'', eci'', eb0'', ec0'', hdil'', hebl'', hecl'',
     hcswl, hcswms, hcsw0, hcswk, hcswo, hdt'', hb0e'', hc0e'', hpt'', hebt'', hect'', hne'', hd00_W0'', hxor_u'', hM3_xor''⟩
  let c_sw := (c_in.set 0 (c_in[u.val + 1]'(by clear * - hclen; omega))).set (u.val + 1) (c_in[0]'(by clear * - hclen hM3; omega))
  have hcswl' : c_sw.length = M := hcswl
  have hms_c : s5ItemsCMs c_sw = s5ItemsCMs c_in := by
    simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms
  have hms_be : s5ItemsBExt c_sw = s5ItemsBExt c_in := by
    simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
  have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt c_in := by
    simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
  have hms_df : s5ItemsDF c_sw = s5ItemsDF c_in := by
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
  have hms_ds : s5ItemsDS c_sw = s5ItemsDS c_in := by
    simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
  have hcb_sw : ∀ v : Fin (M - 1),
      1 + ((b_cur[v.val + 1]'(by clear * - hblen; omega)).dF + (c_sw[v.val + 1]'(by clear * - hcswl'; omega)).dF) +
        (ebi''[v.val]'(hebl''.symm ▸ v.isLt) + eci''[v.val]'(hecl''.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hcswk]
      have hptu := hpt'' u.val u.isLt
      exact hneed d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' (by clear * - hdt''; omega) hb0e'' (by clear * - hptu; omega) hebt'' hect'' hxor_u''
        (by rw [hcsw0] at hc0e''; exact hc0e'') (by rw [hcswk] at hptu; clear * - hptu; omega) (fun h3 hdp => hM3_xor'' h3 hdp u.val u.isLt)
    · rw [hcswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := v.val) (hebl''.symm ▸ v.isLt))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := v.val) (hecl''.symm ▸ v.isLt))
      exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' hu_fail (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt'' hect''; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00'' + ds'' + de''
        · rcases hM3_xor'' hM3_eq hdp v.val v.isLt with hz | hz
          · left; clear * - hz hecv hect'' hc1; omega
          · left; clear * - hz hebv hebt'' hb1; omega
        · by_cases hlt : ebi''[v.val]'(hebl''.symm ▸ v.isLt) + eci''[v.val]'(hecl''.symm ▸ v.isLt) ≤ b₁ + c₁ - 1
          · exact Or.inl hlt
          · right
            have hptv := hpt'' v.val v.isLt; have hptu := hpt'' u.val u.isLt
            have hb_le : (b_cur[v.val + 1]'(by clear * - hblen; omega)).deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg := hb_dom _ (List.getElem_mem _)
            have hc_le : (c_sw[v.val + 1]'(by clear * - hcswl'; omega)).deg ≤ (c_sw[u.val + 1]'(by clear * - hcswl'; omega)).deg := by
              rw [hcswk, hcswo (v.val + 1) (by clear * - hclen; omega) (by omega) (fun h => hvu (Fin.ext (by omega)))]
              exact hc_dom _ (List.getElem_mem _)
            have hecu0 : eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0 := by
              have h2s : eci''[v.val]'(hecl''.symm ▸ v.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ eci''.sum := by
                have hof : eci'' = List.ofFn (fun k : Fin (M - 1) => eci''[k.val]'(hecl''.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hecl'']); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn]
                have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci''[k.val]'(hecl''.symm ▸ k.isLt))
                  (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
                rw [Finset.sum_pair hvu] at hle; exact hle
              clear * - h2s hlt hebv hecv hebt'' hect''; omega
            have hdi_u : di''[u.val]'(hdil''.symm ▸ u.isLt) ≤ sr := by
              have := List.le_sum_of_mem (List.getElem_mem (l := di'') (n := u.val) (hdil''.symm ▸ u.isLt)); clear * - this hdt''; omega
            have hd0'' : d00'' = 0 ∧ ds'' = 0 ∧ de'' = 0 := by clear * - hdp; omega
            rcases hd0'' with ⟨hd00z, hdsz, hdez⟩
            simp only [hdsz, hdez, ite_self, add_zero] at hptv hptu
            dsimp only [c_sw] at hc_le
            clear * - hlt hebv hecv hebt'' hect'' hd00z hdsz hdez hptv hptu hb0e'' hb_le hc_le hecu0 hdi_u hM3_eq hsrc hb1 hc1; omega)
  have h2D_sw : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(by clear * - hblen; omega)).dF + (c_sw[v.val + 1]'(by clear * - hcswl'; omega)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_sw + (b₁ + c₁) := fun v => by
    rw [hms_df]
    by_cases hvu : v = u
    · subst v; rw [hcswk]; exact h2D_u
    · rw [hcswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      clear * - hbv hcv hu_big; omega
  have hres := hfrom (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_sw hblen hcswl'
    hb_all (fun it hit => hc_all it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)))
    h2_b (fun it hit => h2_c it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)))
    (fun it hit => hc_nil it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit))) hb_pC
    (Or.inl hb_dom) js'' je'' di'' ebi'' eci'' hdil'' hebl'' hecl'' hdt'' hb0e'' hc0e'' hpt''
    hebt'' hect'' hne'' (by rw [hms_df]; exact hsum_f) hcb_sw h2D_sw
    (fun _ _ v _ => by
      by_cases hvu : v = u
      · subst v; rw [hcswk]; exact hcost_u
      · rw [hcswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
        have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
        have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
        exact ⟨by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
          fun h3 => by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 h3 hM3; omega⟩)
    (fun u0 v hv_ne _ _ hbv2 _ hcu0 hc_le3 => by
      by_cases hu0u : u0 = u
      · subst u0; rw [hcswk]
        have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hv_ne)
        exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' hu_fail
          (by clear * - hbv hC_le; omega) (by clear * - hc1; omega) (fun _ => Or.inl (by clear * - hc1; omega))
      · have hu0_ne_k : u0.val + 1 ≠ u.val + 1 := fun h => hu0u (Fin.ext (Nat.succ.inj h))
        rw [hcswo (u0.val + 1) (Nat.add_lt_of_lt_sub u0.isLt) (Nat.succ_ne_zero _) hu0_ne_k] at hcu0 ⊢
        have hc0_le3 : (c_in[0]'(by clear * - hclen hM3; omega)).deg ≤ 3 := by
          have h := hc_le3 u (Ne.symm hu0u); rw [hcswk] at h; exact h
        have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by clear * - hclen hM3; omega) (by clear * - hclen; omega) (Nat.succ_pos _)
        dsimp only [s5LexItems] at hlex
        have hb1_eq : b₁ = 1 := by clear * - hlex hc0_le3 hcu0 hb1; omega
        have hcu_le_c0 : (c_in[u0.val + 1]'(by clear * - hclen; omega)).dF ≤ (c_in[0]'(by clear * - hclen hM3; omega)).dF := by
          clear * - hlex hc0_le3 hcu0 hb1_eq; omega
        have hc0_sum : (c_in[0]'(by clear * - hclen hM3; omega)).dF + (c_in[u0.val + 1]'(by clear * - hclen; omega)).dF ≤ s5ItemsDF c_in := hsum_dF c_in hclen u0
        have h2b := h2D_b2 (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) hbv2
        clear * - hcu_le_c0 hc0_sum h2b hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega)
    (fun it hit => hc2_df0 it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit))) hd00_W0''
    (fun ⟨hb3s, hc3s, hsre, hb1e, hc1e⟩ => by
      have hc3o : ∀ it ∈ c_in, it.deg = 3 := fun it hit => hc3s it (Multiset.mem_coe.mp (hcswms.symm ▸ Multiset.mem_coe.mpr hit))
      rcases hcaseB_guard ⟨hb3s, hc3o, hsre, hb1e, hc1e⟩ with ⟨h1, _, h3, _⟩
      exfalso
      have hBu_le := h3 _ (List.getElem_mem (n := u.val + 1) (by clear * - hblen; omega))
      have hCu0 : (c_in[u.val + 1]'(by clear * - hclen; omega)).dF = 0 := by simp [S5Item.dF, h1 _ (List.getElem_mem _), s5OpsDF]
      clear * - hBu_le hCu0 hB_le hu_big; omega)
    (by rw [hms_ds]; exact hd)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_be], by rw [hz, hms_c, hms_ce], hxyz, htr⟩



private lemma s5_originA1_Dm2_swap_dispatch_red {d M p q t sr b₁ c₁ Wu : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(hblen.symm ▸ hi)).deg = 2 →
      2 * (b_cur[i]'(hblen.symm ▸ hi)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (u : Fin (M - 1))
    (hu_fail : (1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) + Wu > (t - M) + q - 1 ∧
        2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu_big : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
      s5ItemsDF b_cur + s5ItemsDF c_in)
    (hsr_sw : sr ≤ s5DcapAll b_cur c_in ∨ M = 3)
    (hWu_b2 : (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 →
      ((c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 → Wu = 0) ∧
      (M = 3 → 2 * Wu ≤ b₁ + c₁) ∧ (M = 4 → 2 * Wu ≤ b₁ + c₁ + 1) ∧ Wu ≤ b₁)
    (hfrom : s5_dm2_partC_alloc_prop)
    (hM3_deg_eq : M = 3 → 2 * Wu = b₁ + c₁ + 2 →
      (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg =
        (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg =
        (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hsum_dF := s5e1_dF_head_add_le hM3
  have hsr_b : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (c_in[2]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) :=
    ⟨hsr_sw, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hc_dom _ (List.getElem_mem _), hc_dom _ (List.getElem_mem _)⟩⟩
  have hsr_c : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (b_cur[2]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) :=
    ⟨hsr_sw, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
  let Bu := (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF
  let B0 := (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF
  let Cu := (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF
  let C0_d := (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF
  have hB_le : B0 + Bu ≤ s5ItemsDF b_cur := hsum_dF b_cur hblen u
  have hC_le : C0_d + Cu ≤ s5ItemsDF c_in := hsum_dF c_in hclen u
  have hrun_b := fun hbu3 hneed h2D_u hcost_u => s5_originA1_Dm2_run_b_red hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
    hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hc_nil hb_pC hsum1 hsum2 hsum_f hsrb h2D_b2 hc2_df0 hcaseB_guard hd u
    hu_fail hu_big hsr_b hbu3 hneed h2D_u hfrom hcost_u
  have hrun_c := fun hcu3 hneed h2D_u hcost_u => s5_originA1_Dm2_run_c_red hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
    hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hc_nil hb_pC hsum1 hsum2 hsum_f hsrc h2D_b2 hc2_df0 hcaseB_guard hd u
    hu_fail hu_big hsr_c hcu3 hneed h2D_u hfrom hcost_u
  have hWb_max : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1), d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
    intro d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
    have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
    have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (hecl'.symm ▸ u.isLt))
    have hc_le : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg :=
      hc_dom _ (List.getElem_mem _)
    by_cases hdp : 0 < d00' + de'
    · rcases hxor_u' hdp with hz | hz
      · apply le_max_of_le_right; clear * - hz hcle hsr_le hc0e' hpt_c hc_le hect' hsrc hM3; omega
      · apply le_max_of_le_left; clear * - hz hble hebt'; omega
    · apply le_max_of_le_left; clear * - hdp hble hcle hc0e' hpt_c hc_le hebt' hect'; omega
  have hWc_max : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1), d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + ebi''[u.val]'(hebl''.symm ▸ u.isLt) ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      2 * (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
    intro d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
    have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (hebl''.symm ▸ u.isLt))
    have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
    have hb_le : (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg :=
      hb_dom _ (List.getElem_mem _)
    by_cases hdp : 0 < d00'' + ds''
    · rcases hxor_u'' hdp with hz | hz
      · apply le_max_of_le_left; clear * - hz hcle hect''; omega
      · apply le_max_of_le_right; clear * - hz hble hsr_le hb0e'' hpt_b hb_le hebt'' hsrb hM3; omega
    · apply le_max_of_le_left; clear * - hdp hble hcle hb0e'' hpt_b hb_le hebt'' hect''; omega
  have hsum_f' : p + q + t = (2 * M + 1) + (s5ItemsDF b_cur + s5ItemsDF c_in) + b₁ + c₁ := by clear * - hsum_f; omega
  by_cases hbu2 : (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2
  · have hB2_u := h2D_b2 (u.val + 1) (Nat.add_lt_of_lt_sub u.isLt) hbu2
    rcases hWu_b2 hbu2 with ⟨hWu0_of, hWu_M3, hWu_M4, hWu_leb1⟩
    have h3pq : 3 * (t + q) ≥ 2 * (p + q + t) := by clear * - hpq hqt; omega
    have hcu3 : 3 ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
      by_contra hlt
      have hc2u : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 := by
        have := hc2 _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        clear * - this hlt; omega
      have hCu0 : Cu = 0 := hc2_df0 _ (List.getElem_mem _) hc2u
      have hWu0 : Wu = 0 := hWu0_of hc2u
      rcases hu_fail with ⟨hgt, _⟩ | hbig
      · clear * - hgt hWu0 hB2_u hCu0 hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega
      · clear * - hbig hB2_u hCu0 hb1 hc1; omega
    have h2D_b2_u : 2 * (Bu + C0_d) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := by
      rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
      · by_cases hM3_eq : M = 3
        · have hWu := hWu_M3 hM3_eq
          clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3_eq; omega
        · by_cases hM4_eq : M = 4
          · have hWu := hWu_M4 hM4_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM4_eq; omega
          · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
            clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM5; omega
      · clear * - hB2_u hB_le hC_le hbig hu_big hb1 hc1; omega
    have hcost_b2_u : 2 + (Bu + C0_d) ≤ (t - M) + q - 1 ∧
        (3 ≤ b₁ + c₁ → 3 + (Bu + C0_d) ≤ (t - M) + q - 1) := by
      refine ⟨?_, fun h3 => ?_⟩
      · rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
        · by_cases hM3_eq : M = 3
          · have hWu := hWu_M3 hM3_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3_eq; omega
          · by_cases hM4_eq : M = 4
            · have hWu := hWu_M4 hM4_eq
              clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM4_eq; omega
            · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
              clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM5; omega
        · clear * - hB2_u hB_le hC_le hbig hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega
      · rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
        · by_cases hM3_eq : M = 3
          · have hWu := hWu_M3 hM3_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM3_eq; omega
          · by_cases hM4_eq : M = 4
            · have hWu := hWu_M4 hM4_eq
              clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM4_eq; omega
            · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
              clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM5; omega
        · clear * - hB2_u hB_le hC_le hbig hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM3; omega
    exact hrun_c hcu3 (fun _ _ _ _ _ ebi'' eci'' hebl'' hecl'' _ _ hpt_b _ hect'' _ _ _ _ => by
      have heb0' : ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 := by clear * - hpt_b hbu2; omega
      have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
      have hWc_le : ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ b₁ := by
        clear * - heb0' hcle hect''; omega
      rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
      · by_cases hM3_eq : M = 3
        · have hWu := hWu_M3 hM3_eq
          clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hWc_le hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3_eq; omega
        · by_cases hM4_eq : M = 4
          · have hWu := hWu_M4 hM4_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hWc_le hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM4_eq; omega
          · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
            clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hWc_le hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM5; omega
      · clear * - hB2_u hB_le hC_le hbig hWc_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega)
      h2D_b2_u hcost_b2_u
  · have hbu3 : 3 ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
      have := hb2 _ (List.getElem_mem (l := b_cur) (n := u.val + 1) (hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
      clear * - this hbu2; omega
    by_cases hcu2 : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2
    · have hCu0 : Cu = 0 := hc2_df0 _ (List.getElem_mem _) hcu2
      have h3pq : 3 * (t + q) ≥ 2 * (p + q + t) := by clear * - hpq hqt; omega
      exact hrun_b hbu3 (fun _ _ _ _ _ ebi' eci' hebl' hecl' _ _ hpt_c hebt' _ _ _ _ _ => by
        have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by clear * - hpt_c hcu2; omega
        have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
        have hWb_le : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ c₁ := by
          clear * - hec0' hble hebt'; omega
        rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
        · clear * - hB_le hCu0 hgt hWu_le hWb_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega
        · clear * - hB_le hCu0 hbig hWb_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega)
        (by clear * - hB_le hCu0 hu_big hb1 hc1; omega)
        ⟨by clear * - hB_le hCu0 hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
         fun h3 => by clear * - hB_le hCu0 hu_big hsum_f hp2 hpq hq3 hqt hMt1 h3 hM3; omega⟩
    · have hcu3 : 3 ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
        have := hc2 _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        clear * - this hcu2; omega
      let Wb_cap := if M = 3 ∧ 2 * Wu = b₁ + c₁ + 2 then (b₁ + c₁ + 2) / 2
        else (max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2)) / 2
      let Wc_cap := if M = 3 ∧ 2 * Wu = b₁ + c₁ + 2 then (b₁ + c₁ + 2) / 2
        else (max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2)) / 2
      have hWb_cap_ge2 : 2 ≤ Wb_cap := by dsimp only [Wb_cap]; split_ifs <;> (clear * - hb1 hc1; omega)
      have hWc_cap_ge2 : 2 ≤ Wc_cap := by dsimp only [Wc_cap]; split_ifs <;> (clear * - hb1 hc1; omega)
      by_cases hb_fits : 1 + (B0 + Cu) + Wb_cap ≤ (t - M) + q - 1 ∧
          2 * (B0 + Cu) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)
      · exact hrun_b hbu3 (fun d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u' hb0e' hpt_b hM3_x => by
          by_cases ht3 : M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
          · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (hecl'.symm ▸ u.isLt))
            have hdeq := hM3_deg_eq ht3.1 ht3.2
            have h2le : 2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
              by_cases hdp : 0 < d00' + ds' + de'
              · rcases hM3_x ht3.1 hdp with hz | hz
                · clear * - hz hcle hsr_le hc0e' hpt_c hdeq hect' hsrc ht3; omega
                · clear * - hz hble hsr_le hb0e' hpt_b hdeq hebt' hsrb ht3; omega
              · clear * - hdp hble hcle hb0e' hc0e' hpt_b hpt_c hdeq hebt' hect'; omega
            dsimp only [Wb_cap] at hb_fits; rw [if_pos ht3] at hb_fits; clear * - hb_fits h2le; omega
          · have hM := hWb_max d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
            dsimp only [Wb_cap] at hb_fits; rw [if_neg ht3] at hb_fits; clear * - hb_fits hM; omega)
          hb_fits.2
          ⟨by clear * - hb_fits hWb_cap_ge2; omega, fun _ => by clear * - hb_fits hWb_cap_ge2; omega⟩
      · have hc_both : 1 + (Bu + C0_d) + Wc_cap ≤ (t - M) + q - 1 ∧
            2 * (Bu + C0_d) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := by
          by_cases hb_f : 1 + (B0 + Cu) + Wb_cap ≤ (t - M) + q - 1
          · have h2D_gt : ¬ (2 * (B0 + Cu) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) := fun h => hb_fits ⟨hb_f, h⟩
            have hWc_ub : 2 * Wc_cap ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
              dsimp only [Wc_cap]; split_ifs with ht3
              · apply le_max_of_le_left; clear * - hb1 hc1; omega
              · exact Nat.mul_div_le _ 2
            exact ⟨by clear * - h2D_gt hWc_ub hB_le hC_le hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
              by clear * - h2D_gt hB_le hC_le; omega⟩
          · have hWb_ub : 2 * Wb_cap ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
              dsimp only [Wb_cap]; split_ifs with ht3
              · apply le_max_of_le_left; clear * - hb1 hc1; omega
              · exact Nat.mul_div_le _ 2
            have hWc_ub : 2 * Wc_cap ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
              dsimp only [Wc_cap]; split_ifs with ht3
              · apply le_max_of_le_left; clear * - hb1 hc1; omega
              · exact Nat.mul_div_le _ 2
            have hor := s5_dm2_swap_u_or hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' rfl hB_le hC_le hu_fail
              hWb_ub hWc_ub
              (fun h3 htight => by
                simp only [Wb_cap, Wc_cap, h3, htight, and_self, ↓reduceIte]
                exact Nat.mul_div_le _ 2)
            exact ⟨hor.resolve_left hb_f, by clear * - hb_f hWb_ub hB_le hC_le hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega⟩
        exact hrun_c hcu3 (fun d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u'' hc0e'' hpt_c hM3_x => by
          by_cases ht3 : M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
          · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (hebl''.symm ▸ u.isLt))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
            have hdeq := hM3_deg_eq ht3.1 ht3.2
            have h2le : 2 * (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
              by_cases hdp : 0 < d00'' + ds'' + de''
              · rcases hM3_x ht3.1 hdp with hz | hz
                · clear * - hz hcle hsr_le hc0e'' hpt_c hdeq hect'' hsrc ht3; omega
                · clear * - hz hble hsr_le hb0e'' hpt_b hdeq hebt'' hsrb ht3; omega
              · clear * - hdp hble hcle hb0e'' hc0e'' hpt_b hpt_c hdeq hebt'' hect''; omega
            dsimp only [Wc_cap] at hc_both; rw [if_pos ht3] at hc_both; clear * - hc_both h2le; omega
          · have hM := hWc_max d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
            dsimp only [Wc_cap] at hc_both; rw [if_neg ht3] at hc_both; clear * - hc_both hM; omega)
          hc_both.2
          ⟨by clear * - hc_both hWc_cap_ge2; omega, fun _ => by clear * - hc_both hWc_cap_ge2; omega⟩



private lemma s5_originA1_Dm2_posD_red {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(by omega)).deg = 2 →
      2 * (b_cur[i]'(by omega)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨ M = 3)
    (hD0 : ¬ s5ItemsDF b_cur + s5ItemsDF c_in = 0)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hfrom : s5_dm2_partC_alloc_prop) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact le_rfl
    | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(by clear * - hclen hM3; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact le_rfl
    | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hswap_v_lex_c : ∀ (b_in : List S5Item) (hbin : b_in.length = M)
      (h2D_in : ∀ i (hi : i < M), (b_in[i]'(by omega)).deg = 2 → 2 * (b_in[i]'(by omega)).dF ≤ s5ItemsDF b_in + 2)
      (hdf_in : s5ItemsDF b_in = s5ItemsDF b_cur),
      ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
        (b_in[0]'(by clear * - hbin hM3; omega)).deg = 3 →
        (c_in[0]'(by clear * - hclen hM3; omega)).deg = 3 →
        (b_in[v.val + 1]'(by clear * - hbin; omega)).deg = 2 →
        (c_in[v.val + 1]'(by clear * - hclen; omega)).deg = 2 →
        (c_in[u0.val + 1]'(by clear * - hclen; omega)).deg = 2 + b₁ →
        (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(by clear * - hclen; omega)).deg ≤ 3) →
        1 + ((b_in[v.val + 1]'(by clear * - hbin; omega)).dF +
          (c_in[u0.val + 1]'(by clear * - hclen; omega)).dF) + b₁ ≤ (t - M) + q - 1 := by
    intro b_in hbin h2D_in hdf_in u0 v _ _ hc0_3 hbv2 _ hcu0 _
    have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by omega) (by omega) (by omega)
    dsimp only [s5LexItems] at hlex
    have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
    have hcu_le_c0 : (c_in[u0.val + 1]'(by clear * - hclen; omega)).dF ≤ (c_in[0]'(by clear * - hclen hM3; omega)).dF := by
      clear * - hlex hc0_3 hcu0 hb1_eq; omega
    have hc0_sum : (c_in[0]'(by clear * - hclen hM3; omega)).dF + (c_in[u0.val + 1]'(by clear * - hclen; omega)).dF ≤ s5ItemsDF c_in :=
      s5e1_dF_head_add_le hM3 c_in hclen u0
    have h2b := h2D_in (v.val + 1) (by omega) hbv2
    clear * - hcu_le_c0 hc0_sum h2b hdf_in hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega
  rcases s5_diag_originA1_dom b_cur c_in hM3 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hsum1 hsum2
      (by rcases hsr with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h, by omega, by omega⟩)) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
       hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hdom_d00, hW_le2, _⟩
  have hd00_W0 : d00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0 := by
    by_cases h0 : d00 = 0; · exact Or.inl h0
    right; right
    by_contra hW0z
    have hsum_e : ebi.sum + eci.sum = 0 := by
      have h1 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hdom_d00 (by omega) i (by omega); omega)
      have h2 : eci.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hdom_d00 (by omega) i (by omega); omega)
      omega
    clear * - hsum_e hebt hect hW0z hb1 hc1; omega
  by_cases hid_ok : (∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF) +
        (ebi[u.val]'(by omega) + eci[u.val]'(by omega)) ≤ (t - M) + q - 1) ∧
      (∀ u : Fin (M - 1),
        2 * ((b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF) ≤
          s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
  · exact hfrom hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c hc_nil hb_pC (Or.inl hb_dom) js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt
      hebt hect hne hsum_f hid_ok.1 hid_ok.2
      (fun hW0z ⟨u0, hu0_uniq⟩ v _ => by
        have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
            (∀ w : Fin (M - 1), w ≠ u0 → L[w.val]'(by omega) = 0) → L.sum = L[u0.val]'(by omega) := fun L hL hz => by
          have hof : L = List.ofFn (fun x : Fin (M - 1) => L[x.val]'(by omega)) := by
            apply List.ext_getElem (by simp [hL]); intro i hi _; simp
          rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
          simp [Finset.sum_eq_zero (fun w hw => hz w (Finset.ne_of_mem_erase hw))]
        have hebu : ebi.sum = ebi[u0.val]'(by omega) := hsum_only ebi hebl (fun w hw => by have := hu0_uniq w hw; omega)
        have hecu : eci.sum = eci[u0.val]'(by omega) := hsum_only eci hecl (fun w hw => by have := hu0_uniq w hw; omega)
        have hle2 := hW_le2 u0.val u0.isLt
        have hE2 : b₁ + c₁ = 2 := by clear * - hebu hecu hle2 hebt hect hW0z hb1 hc1; omega
        have h2 := hid_ok.2 v
        exact ⟨by clear * - h2 hE2 hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega, fun h3 => by omega⟩)
      (hswap_v_lex_c b_cur hblen h2D_b2 rfl) hc2_df0 hd00_W0 hcaseB_guard hd
  · have hbad_ex : ∃ u : Fin (M - 1),
        1 + ((b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF) +
          (ebi[u.val]'(by omega) + eci[u.val]'(by omega)) > (t - M) + q - 1 ∨
        2 * ((b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF) >
          s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := by
      by_contra h; push Not at h
      exact hid_ok ⟨fun u => (h u).1, fun u => (h u).2⟩
    rcases hbad_ex with ⟨u, hu_fail_raw⟩
    have hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
      have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (hebl.symm ▸ u.isLt))
      have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
      have h3 := hW_le2 u.val u.isLt; clear * - h1 h2 h3 hebt hect; omega
    have hu_fail : (1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) +
          (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) > (t - M) + q - 1 ∧
          2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2) ∨
        2 * ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) >
          s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) :=
      hu_fail_raw.imp (fun h => ⟨h, hWu_le⟩) id
    have hu_big : 2 * ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in := by
      rcases hu_fail with ⟨hgt, hWu⟩ | hbig
      · by_cases hq4 : 4 ≤ q
        · clear * - hgt hWu hsum_f hp2 hpq hq4 hqt hMt1 hM3; omega
        · by_cases ht5 : 5 ≤ t
          · clear * - hgt hWu hsum_f hp2 hpq hq3 ht5 hMt1 hM3; omega
          · have hD_le1 : s5ItemsDF b_cur + s5ItemsDF c_in ≤ 1 := by clear * - hsum_f hp2 hpq hq3 hq4 ht5 hMt1 hM3 hb1 hc1; omega
            have hW_le2' : ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 2 := by
              have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (hebl.symm ▸ u.isLt))
              have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
              clear * - h1 h2 hebt hect hsum_f hp2 hpq hq3 hq4 ht5 hMt1 hM3 hD0; omega
            clear * - hgt hD_le1 hW_le2' hq3 hq4 ht5 hMt1 hM3; omega
      · clear * - hbig hb1 hc1; omega
    exact s5_originA1_Dm2_swap_dispatch_red hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hc_nil hb_pC hsum1 hsum2 hsum_f hsrc hsrb h2D_b2 hc2_df0
      hcaseB_guard hd u hu_fail hu_big hsr
      (fun hbu2 => by
        have hptu := hpt u.val u.isLt
        have hebi_u0 : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
        have h1 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
        have hc_le := hc_dom _ (List.getElem_mem (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        have hde_pos : d00 = 0 → 0 < de →
            je ≠ u ∧ je.val < u.val ∧
            (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤
              (c_in[je.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub je.isLt)).deg ∧
            (if je.val = js.val then ds else 0) = 0 ∧
            eci[je.val]'(hecl.symm ▸ je.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ eci.sum := by
          intro _ hde
          have hje_ne_u : je ≠ u := fun h => by subst h; simp only [↓reduceIte] at hptu; clear * - hptu hbu2 hde; omega
          have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje
          have hje_lt_u : je.val < u.val := by
            by_contra hle
            have hge := list_pairwise_ge_getElem hbpw (i := u.val + 1) (j := je.val + 1)
              (by have : u.val ≠ je.val := fun h => hje_ne_u (Fin.ext h.symm); clear * - hle this; omega)
              (hblen.symm ▸ Nat.add_lt_of_lt_sub je.isLt)
            clear * - hge hptje hbu2 hde; omega
          have hc_u_le_je : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤
              (c_in[je.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub je.isLt)).deg :=
            list_pairwise_ge_getElem hcpw (i := je.val + 1) (j := u.val + 1)
              (by clear * - hje_lt_u; omega) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)
          have hje_ds0 : (if je.val = js.val then ds else 0) = 0 := by
            by_cases hds0 : ds = 0
            · simp [hds0]
            · have hne' := hne (by clear * - hds0; omega) hde
              rw [if_neg (fun h => hne' (Fin.ext h.symm))]
          have heci_pair : eci[je.val]'(hecl.symm ▸ je.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ eci.sum := by
            have hof : eci = List.ofFn (fun k : Fin (M - 1) => eci[k.val]'(hecl.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn]
            have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci[k.val]'(hecl.symm ▸ k.isLt))
              (Finset.subset_univ ({je, u} : Finset (Fin (M - 1))))
            rw [Finset.sum_pair hje_ne_u] at hle; exact hle
          exact ⟨hje_ne_u, hje_lt_u, hc_u_le_je, hje_ds0, heci_pair⟩
        refine ⟨fun hcu2 => by clear * - hptu hbu2 hcu2; omega, fun hM3_eq => ?_, fun hM4_eq => ?_, by clear * - hebi_u0 h1 hect; omega⟩
        · by_cases hd00_p : 0 < d00
          · have h2 := hdom_d00 hd00_p u.val u.isLt; clear * - h1 h2 hebi_u0 hebt hect; omega
          · have hd00 : d00 = 0 := by clear * - hd00_p; omega
            by_cases hde_p : 0 < de
            · rcases hde_pos hd00 hde_p with ⟨hje_ne_u, _, hc_u_le_je, hje_ds0, heci_pair⟩
              have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje; rw [hje_ds0] at hptje
              have hb_je_le := hb_dom _ (List.getElem_mem (l := b_cur) (n := je.val + 1) (hblen.symm ▸ Nat.add_lt_of_lt_sub je.isLt))
              have hu_ds : (if u.val = js.val then ds else 0) = ds := by
                by_cases hds0 : ds = 0
                · simp [hds0]
                · have hne' := hne (by clear * - hds0; omega) hde_p
                  rw [if_pos (by have h1u := u.isLt; have h2j := je.isLt; have h3s := js.isLt; have h4 : js.val ≠ je.val := fun h => hne' (Fin.ext h); have h5 : je.val ≠ u.val := fun h => hje_ne_u (Fin.ext h); clear * - hM3_eq h1u h2j h3s h4 h5; omega)]
              rw [hu_ds] at hptu
              clear * - hd00 hde_p hbu2 hebi_u0 hptu hptje hb0e hc0e hb_je_le hc_le hc_u_le_je heci_pair hebt hect hb1 hc1; omega
            · have hde0 : de = 0 := by clear * - hde_p; omega
              simp only [hd00, hde0, ite_self, add_zero] at hptu hc0e
              clear * - h1 hebi_u0 hect hptu hc0e hc_le hb1 hc1; omega
        · by_cases hd00_p : 0 < d00
          · have h2 := hdom_d00 hd00_p u.val u.isLt; clear * - h1 h2 hebi_u0 hebt hect; omega
          · have hd00 : d00 = 0 := by clear * - hd00_p; omega
            by_cases hde_p : 0 < de
            · rcases hde_pos hd00 hde_p with ⟨_, _, hc_u_le_je, hje_ds0, heci_pair⟩
              have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje; rw [hje_ds0] at hptje
              have hW2 := hW_le2 u.val u.isLt
              have hdi_je := List.le_sum_of_mem (List.getElem_mem (l := di) (n := je.val) (hdil.symm ▸ je.isLt))
              clear * - hd00 hde_p hbu2 hebi_u0 hptu hptje hc0e hc_le hc_u_le_je heci_pair hdi_je hW2 hdt hebt hect hsrc hM4_eq hb1 hc1; omega
            · have hde0 : de = 0 := by clear * - hde_p; omega
              simp only [hd00, hde0, ite_self, add_zero] at hptu hc0e
              clear * - h1 hebi_u0 hect hptu hc0e hc_le hb1 hc1; omega)
      hfrom
      (fun hM3_eq htight => by
        have hptu := hpt u.val u.isLt
        have hW2 := hW_le2 u.val u.isLt
        have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (hebl.symm ▸ u.isLt))
        have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
        have hd00 : d00 = 0 := by
          by_contra hne0
          have hdom := hdom_d00 (by clear * - hne0; omega) u.val u.isLt
          clear * - hdom h1 h2 hebt hect htight; omega
        have hb_le := hb_dom _ (List.getElem_mem (l := b_cur) (n := u.val + 1) (hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        have hc_le := hc_dom _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        have hdsde0 : ds = 0 ∧ de = 0 := by
          by_contra hne0
          rcases hxor (by clear * - hne0; omega) u.val u.isLt with hz | hz
          · clear * - hd00 hz hW2 h1 h2 hebt hect htight hptu hc0e hc_le hdt hsrc hM3_eq; omega
          · clear * - hd00 hz hW2 h1 h2 hebt hect htight hptu hb0e hb_le hdt hsrb hM3_eq; omega
        rcases hdsde0 with ⟨hds0, hde0⟩
        simp only [hd00, hds0, hde0, ite_self, add_zero] at hptu hb0e hc0e
        exact ⟨by clear * - hW2 h1 h2 hebt hect htight hptu hb0e hc0e hb_le hc_le; omega,
          by clear * - hW2 h1 h2 hebt hect htight hptu hb0e hc0e hb_le hc_le; omega⟩)


/-- Exit A OA-0 Dm2 allocation with positive hub weight or hub 1-op (`W0 + u1(hub) >= 1`). -/
def H1 : Prop :=
  ∀ (d M p q t sr b₁ c₁ d0 ds de eb0 ec0 js je : ℕ) (bS : List (ℕ × List (ℕ × ℕ))) (cD di ebi eci : List ℕ),
    let df : List (ℕ × ℕ) → ℕ := fun L => (L.map (fun z => z.1 - z.2)).sum
    let dS : List (ℕ × ℕ) → ℕ := fun L => (L.map Prod.snd).sum
    let Df := (bS.map (fun u => df u.2)).sum
    let Ds := (bS.map (fun u => dS u.2)).sum
    3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
    bS.length = M → cD.length = M → js < M - 1 → je < M - 1 →
    (∀ u ∈ bS, 2 ≤ u.1 ∧ ∀ z ∈ u.2, 1 ≤ z.2 ∧ z.2 ≤ z.1 - 1 ∧ z.1 - z.2 ≤ 2) → (∀ x ∈ cD, 2 ≤ x) →
    di.length = M - 1 → ebi.length = M - 1 → eci.length = M - 1 → d0 + ds + de + di.sum = sr →
    3 + d0 + ds + eb0 = bS[0]!.1 → 3 + d0 + de + ec0 = cD[0]! →
    (∀ i < M - 1, 2 + di[i]! + (if i = je then de else 0) + ebi[i]! = bS[i + 1]!.1 ∧
      2 + di[i]! + (if i = js then ds else 0) + eci[i]! = cD[i + 1]!) →
    eb0 + ebi.sum = c₁ → ec0 + eci.sum = b₁ → (0 < ds → 0 < de → js ≠ je) →
    p + q + t = 2 * M + 1 + Df + b₁ + c₁ →
    (∀ i < M - 1, 1 + df bS[i + 1]!.2 + (ebi[i]! + eci[i]!) ≤ t - M + q - 1) →
    (∀ i < M - 1, 2 * df bS[i + 1]!.2 ≤ Df + b₁ + c₁) →
    (d0 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0) →
    1 ≤ eb0 + ec0 + (bS[0]!.2.filter (fun z => decide (z.1 - z.2 = 1))).length →
    d = p + q + t + sr + Ds →
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + Ds) 1 ∧
      fullCycleType y = (bS.map (fun u => u.1 + (u.2.map (fun z => z.2 + 1)).sum) : Multiset ℕ) +
        Multiset.replicate (b₁ + Df - (bS.map (fun u => u.2.length)).sum) 1 ∧
      fullCycleType z = (cD : Multiset ℕ) + ((bS.map (fun u => u.2.map Prod.fst)).flatten : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A OA-0 Dm2 allocation with zero hub weight/1-op and two separated active tail slots. -/
def H2 : Prop :=
  ∀ (d M p q t sr b₁ c₁ d0 ds de js je u1 u2 : ℕ) (bS : List (ℕ × List (ℕ × ℕ))) (cD di ebi eci : List ℕ),
    let df : List (ℕ × ℕ) → ℕ := fun L => (L.map (fun z => z.1 - z.2)).sum
    let dS : List (ℕ × ℕ) → ℕ := fun L => (L.map Prod.snd).sum
    let u1f : List (ℕ × ℕ) → ℕ := fun L => (L.filter (fun z => decide (z.1 - z.2 = 1))).length
    let Df := (bS.map (fun u => df u.2)).sum
    let Ds := (bS.map (fun u => dS u.2)).sum
    3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
    bS.length = M → cD.length = M → js < M - 1 → je < M - 1 → u1 < M - 1 → u2 < M - 1 →
    (∀ u ∈ bS, 2 ≤ u.1 ∧ ∀ z ∈ u.2, 1 ≤ z.2 ∧ z.2 ≤ z.1 - 1 ∧ z.1 - z.2 ≤ 2) → (∀ x ∈ cD, 2 ≤ x) →
    di.length = M - 1 → ebi.length = M - 1 → eci.length = M - 1 → d0 + ds + de + di.sum = sr →
    3 + d0 + ds = bS[0]!.1 → 3 + d0 + de = cD[0]! →
    (∀ i < M - 1, 2 + di[i]! + (if i = je then de else 0) + ebi[i]! = bS[i + 1]!.1 ∧
      2 + di[i]! + (if i = js then ds else 0) + eci[i]! = cD[i + 1]!) →
    ebi.sum = c₁ → eci.sum = b₁ → (0 < ds → 0 < de → js ≠ je) →
    p + q + t = 2 * M + 1 + Df + b₁ + c₁ →
    (∀ i < M - 1, 1 + df bS[i + 1]!.2 + (ebi[i]! + eci[i]!) ≤ t - M + q - 1) →
    (d0 = 0 ∨ M = 3) → u1f bS[0]!.2 = 0 → u1 ≠ u2 →
    1 ≤ ebi[u1]! + eci[u1]! + u1f bS[u1 + 1]!.2 → 1 ≤ ebi[u2]! + eci[u2]! + u1f bS[u2 + 1]!.2 →
    d = p + q + t + sr + Ds →
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + Ds) 1 ∧
      fullCycleType y = (bS.map (fun u => u.1 + (u.2.map (fun z => z.2 + 1)).sum) : Multiset ℕ) +
        Multiset.replicate (b₁ + Df - (bS.map (fun u => u.2.length)).sum) 1 ∧
      fullCycleType z = (cD : Multiset ℕ) + ((bS.map (fun u => u.2.map Prod.fst)).flatten : Multiset ℕ) + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Exit A OA-0 Dm2 allocation with single concentrated tail slot (non-Case-B repair). -/
def H3 : Prop :=
  ∀ (d M p q t sr b c d0 ds de js je u0 : ℕ) (bS : List (ℕ × List (ℕ × ℕ))) (cD di : List ℕ),
  let df := fun L : List (ℕ × ℕ) => (L.map fun z => z.1 - z.2).sum
  let dS := fun L : List (ℕ × ℕ) => (L.map Prod.snd).sum
  let Df := (bS.map fun u => df u.2).sum
  let Ds := (bS.map fun u => dS u.2).sum
  let R := t - M + q - 1
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b → 1 ≤ c →
  bS.length = M → cD.length = M → js < M - 1 → je < M - 1 → u0 < M - 1 →
  (∀ u ∈ bS, 2 ≤ u.1 ∧ ∀ z ∈ u.2, 1 ≤ z.2 ∧ z.2 ≤ z.1 - 1 ∧ z.1 - z.2 ≤ 2) → (∀ x ∈ cD, 2 ≤ x) →
  ((∀ u ∈ bS, u.1 ≤ bS[0]!.1) ∨ (∀ x ∈ cD, x ≤ cD[0]!)) →
  di.length = M - 1 → d0 + ds + de + di.sum = sr → 3 + d0 + ds = bS[0]!.1 → 3 + d0 + de = cD[0]! →
  (∀ i < M - 1, 2 + di[i]! + (if i = je then de else 0) + (if i = u0 then c else 0) = bS[i+1]!.1 ∧
   2 + di[i]! + (if i = js then ds else 0) + (if i = u0 then b else 0) = cD[i+1]!) →
  (0 < ds → 0 < de → js ≠ je) → p + q + t = 2 * M + 1 + Df + b + c →
  (∀ i < M - 1, 1 + df bS[i+1]!.2 + (if i = u0 then b + c else 0) ≤ R) →
  (∀ i < M - 1, 2 * df bS[i+1]!.2 ≤ Df + b + c) →
  (∀ v < M - 1, v ≠ u0 → (if 3 ≤ b + c then 3 else 2) + df bS[v+1]!.2 ≤ R) →
  (∀ v < M - 1, v ≠ u0 → bS[0]!.1 = 3 → cD[0]! = 3 → bS[v+1]!.1 = 2 → cD[v+1]! = 2 →
   cD[u0+1]! = 2 + b → (∀ w < M - 1, w ≠ u0 → cD[w+1]! ≤ 3) → 1 + df bS[v+1]!.2 + b ≤ R) →
  ¬ ((∀ u ∈ bS, u.1 = 3) ∧ (∀ x ∈ cD, x = 3) ∧ sr = M - 2 ∧ b = 1 ∧ c = 1) →
  d = p + q + t + sr + Ds →
  ∃ x y z : Perm (Fin d),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + Ds) 1 ∧
    fullCycleType y = (bS.map fun u => u.1 + (u.2.map fun z => z.2 + 1).sum : Multiset ℕ) +
      Multiset.replicate (b + Df - (bS.map fun u => u.2.length).sum) 1 ∧
    fullCycleType z = (cD : Multiset ℕ) + ((bS.map fun u => u.2.map Prod.fst).flatten : Multiset ℕ) + Multiset.replicate c 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- Exit A OA-0 Dm2 Case B: all degrees equal 3, all ops have dF = 2, sr = M - 2, b1 = c1 = 1. -/
def H4 : Prop :=
  ∀ (d M p q t : ℕ) (bS : List (List (ℕ × ℕ))),
    let df : List (ℕ × ℕ) → ℕ := fun L => (L.map (fun z => z.1 - z.2)).sum
    let dS : List (ℕ × ℕ) → ℕ := fun L => (L.map Prod.snd).sum
    let Df := (bS.map df).sum
    let Ds := (bS.map dS).sum
    3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → bS.length = M →
    (∀ L ∈ bS, ∀ z ∈ L, 1 ≤ z.2 ∧ z.2 ≤ z.1 - 1 ∧ z.1 - z.2 = 2) →
    (∀ L ∈ bS, df L ≤ df bS[0]!) → p + q + t = 2 * M + 3 + Df → d = p + q + t + (M - 2) + Ds →
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (M - 2 + Ds) 1 ∧
      fullCycleType y = (bS.map (fun L => 3 + (L.map (fun z => z.2 + 1)).sum) : Multiset ℕ) +
        Multiset.replicate (1 + (bS.map List.length).sum) 1 ∧
      fullCycleType z = Multiset.replicate M 3 + ((bS.map (fun L => L.map Prod.fst)).flatten : Multiset ℕ) + {1} ∧
      x * y * z = 1 ∧ Transitive x y z

section

private lemma h3_h4_h2_h2_call_H1 (hH1 : H1) {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_all : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd00_W0 : d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0)
    (hW0p : 1 ≤ eb0 + ec0 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bS := b_cur.map (fun it => (it.deg, it.ops.map s5OpToPair))
  let cD := c_in.map S5Item.deg
  rcases s5_partC_items_eval b_cur hb_pC hb_all with ⟨hbDF, hbDS, hbBExt, hbWMs, hbCExt, hbLe⟩
  rcases s5_nil_items_eval c_in hc_nil with ⟨hcDF, hcDS, hcBExt, hcCExt, hcCMs⟩
  have hbSl : bS.length = M := by simp [bS, hblen]
  have hcDl : cD.length = M := by simp [cD, hclen]
  have hbS_get : ∀ i (hi : i < M), bS[i]! = ((b_cur[i]'(hblen.symm ▸ hi)).deg, (b_cur[i]'(hblen.symm ▸ hi)).ops.map s5OpToPair) := fun i hi => by
    rw [getElem!_pos bS i (by omega)]; simp [bS]
  have hcD_get : ∀ i (hi : i < M), cD[i]! = (c_in[i]'(hclen.symm ▸ hi)).deg := fun i hi => by
    rw [getElem!_pos cD i (by omega)]; simp [cD]
  have hdi_get : ∀ i (hi : i < M - 1), d_int[i]! = d_int[i]'(hdil.symm ▸ hi) := fun i hi => getElem!_pos d_int i (by omega)
  have heb_get : ∀ i (hi : i < M - 1), eb_int[i]! = eb_int[i]'(hebl.symm ▸ hi) := fun i hi => getElem!_pos eb_int i (by omega)
  have hec_get : ∀ i (hi : i < M - 1), ec_int[i]! = ec_int[i]'(hecl.symm ▸ hi) := fun i hi => getElem!_pos ec_int i (by omega)
  have hb_df_at : ∀ i (hi : i < M), ((bS[i]!.2).map (fun z => z.1 - z.2)).sum = (b_cur[i]'(hblen.symm ▸ hi)).dF := fun i hi => by
    rw [hbS_get i hi]; exact (s5_partC_ops_eval _ (hb_pC _ (List.getElem_mem _)) (hb_all _ (List.getElem_mem _)).2).1.symm
  have hb_u1_at : ∀ i (hi : i < M), ((bS[i]!.2).filter (fun z => decide (z.1 - z.2 = 1))).length =
      ((b_cur[i]'(hblen.symm ▸ hi)).ops.filter (fun op => decide (s5OpDF op = 1))).length := fun i hi => by
    rw [hbS_get i hi]; exact (s5_partC_ops_eval _ (hb_pC _ (List.getElem_mem _)) (hb_all _ (List.getElem_mem _)).2).2.2.2.2.2.1.symm
  have hc_df_at : ∀ i (hi : i < M), (c_in[i]'(hclen.symm ▸ hi)).dF = 0 := fun i hi => by
    simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
  have hres := hH1 d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 js.val je.val bS cD d_int eb_int ec_int
    hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcDl js.isLt je.isLt
    (fun u hu => by
      rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩
      exact ⟨(hb_all it hit).1, s5_partC_ops_valid_to_pair it.ops (hb_pC it hit) (hb_all it hit).2 (h2_b it hit)⟩)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact (hc_all it hit).1)
    hdil hebl hecl hd_tot
    (by rw [hbS_get 0 (by omega)]; exact hb0_eq)
    (by rw [hcD_get 0 (by omega)]; exact hc0_eq)
    (fun i hi => by
      rw [hdi_get i hi, heb_get i hi, hec_get i hi, hbS_get (i + 1) (by omega), hcD_get (i + 1) (by omega)]
      exact hpt i hi)
    heb_tot hec_tot (fun h1 h2 h => hjs_ne h1 h2 (Fin.ext h))
    (by dsimp only; rw [← hbDF]; rw [hcDF, add_zero] at hsum_f; exact hsum_f)
    (fun i hi => by
      dsimp only; rw [hb_df_at (i + 1) (by omega), heb_get i hi, hec_get i hi]
      have := hcost_leB ⟨i, hi⟩; rw [hc_df_at (i + 1) (by omega), add_zero] at this; exact this)
    (fun i hi => by
      dsimp only; rw [hb_df_at (i + 1) (by omega), ← hbDF]
      have := h2D_all ⟨i, hi⟩; dsimp only at this
      rw [hc_df_at (i + 1) (by omega), hcDF, add_zero, add_zero] at this; clear * - this; omega)
    hd00_W0
    (by rw [hb_u1_at 0 (by omega)]; exact hW0p)
    (by dsimp only; rw [← hbDS]; rw [hcDS, add_zero] at hd; exact hd)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hcDS, add_zero, hbDS]
  · rw [hy, hbBExt, hcBExt, add_zero, add_assoc, ← Multiset.replicate_add, hbWMs]
    congr 2
    have hbLe' : (bS.map (fun u => u.2.length)).sum ≤ s5ItemsDF b_cur := hbLe
    rw [← hbDF]
    change b₁ + s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum =
      (s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum) + b₁
    clear * - hbLe'; omega
  · rw [hz, hcCExt, add_zero, hcCMs, hbCExt]

private lemma h3_h4_h2_h2_call_H2 (hH2 : H2) {d M p q t sr b₁ c₁ d_00 d_start d_end : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb_int.sum = c₁) (hec_tot : ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd00 : d_00 = 0 ∨ M = 3)
    (hu0z : ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0)
    (u1 u2 : Fin (M - 1)) (hne : u1 ≠ u2)
    (h1p : 1 ≤ eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt) +
      ((b_cur[u1.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u1.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)
    (h2p : 1 ≤ eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt) +
      ((b_cur[u2.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u2.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bS := b_cur.map (fun it => (it.deg, it.ops.map s5OpToPair))
  let cD := c_in.map S5Item.deg
  rcases s5_partC_items_eval b_cur hb_pC hb_all with ⟨hbDF, hbDS, hbBExt, hbWMs, hbCExt, hbLe⟩
  rcases s5_nil_items_eval c_in hc_nil with ⟨hcDF, hcDS, hcBExt, hcCExt, hcCMs⟩
  have hbSl : bS.length = M := by simp [bS, hblen]
  have hcDl : cD.length = M := by simp [cD, hclen]
  have hbS_get : ∀ i (hi : i < M), bS[i]! = ((b_cur[i]'(hblen.symm ▸ hi)).deg, (b_cur[i]'(hblen.symm ▸ hi)).ops.map s5OpToPair) := fun i hi => by
    rw [getElem!_pos bS i (by omega)]; simp [bS]
  have hcD_get : ∀ i (hi : i < M), cD[i]! = (c_in[i]'(hclen.symm ▸ hi)).deg := fun i hi => by
    rw [getElem!_pos cD i (by omega)]; simp [cD]
  have hdi_get : ∀ i (hi : i < M - 1), d_int[i]! = d_int[i]'(hdil.symm ▸ hi) := fun i hi => getElem!_pos d_int i (by omega)
  have heb_get : ∀ i (hi : i < M - 1), eb_int[i]! = eb_int[i]'(hebl.symm ▸ hi) := fun i hi => getElem!_pos eb_int i (by omega)
  have hec_get : ∀ i (hi : i < M - 1), ec_int[i]! = ec_int[i]'(hecl.symm ▸ hi) := fun i hi => getElem!_pos ec_int i (by omega)
  have hb_df_at : ∀ i (hi : i < M), ((bS[i]!.2).map (fun z => z.1 - z.2)).sum = (b_cur[i]'(hblen.symm ▸ hi)).dF := fun i hi => by
    rw [hbS_get i hi]; exact (s5_partC_ops_eval _ (hb_pC _ (List.getElem_mem _)) (hb_all _ (List.getElem_mem _)).2).1.symm
  have hb_u1_at : ∀ i (hi : i < M), ((bS[i]!.2).filter (fun z => decide (z.1 - z.2 = 1))).length =
      ((b_cur[i]'(hblen.symm ▸ hi)).ops.filter (fun op => decide (s5OpDF op = 1))).length := fun i hi => by
    rw [hbS_get i hi]; exact (s5_partC_ops_eval _ (hb_pC _ (List.getElem_mem _)) (hb_all _ (List.getElem_mem _)).2).2.2.2.2.2.1.symm
  have hc_df_at : ∀ i (hi : i < M), (c_in[i]'(hclen.symm ▸ hi)).dF = 0 := fun i hi => by
    simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
  have hres := hH2 d M p q t sr b₁ c₁ d_00 d_start d_end js.val je.val u1.val u2.val bS cD d_int eb_int ec_int
    hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcDl js.isLt je.isLt u1.isLt u2.isLt
    (fun u hu => by
      rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩
      exact ⟨(hb_all it hit).1, s5_partC_ops_valid_to_pair it.ops (hb_pC it hit) (hb_all it hit).2 (h2_b it hit)⟩)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact (hc_all it hit).1)
    hdil hebl hecl hd_tot
    (by rw [hbS_get 0 (by omega)]; exact hb0_eq)
    (by rw [hcD_get 0 (by omega)]; exact hc0_eq)
    (fun i hi => by
      rw [hdi_get i hi, heb_get i hi, hec_get i hi, hbS_get (i + 1) (by omega), hcD_get (i + 1) (by omega)]
      exact hpt i hi)
    heb_tot hec_tot (fun h1 h2 h => hjs_ne h1 h2 (Fin.ext h))
    (by dsimp only; rw [← hbDF]; rw [hcDF, add_zero] at hsum_f; exact hsum_f)
    (fun i hi => by
      dsimp only; rw [hb_df_at (i + 1) (by omega), heb_get i hi, hec_get i hi]
      have := hcost_leB ⟨i, hi⟩; rw [hc_df_at (i + 1) (by omega), add_zero] at this; exact this)
    hd00 (by dsimp only; rw [hb_u1_at 0 (by omega)]; exact hu0z)
    (fun h => hne (Fin.ext h))
    (by dsimp only; rw [heb_get u1.val u1.isLt, hec_get u1.val u1.isLt, hb_u1_at (u1.val + 1) (by omega)]; exact h1p)
    (by dsimp only; rw [heb_get u2.val u2.isLt, hec_get u2.val u2.isLt, hb_u1_at (u2.val + 1) (by omega)]; exact h2p)
    (by dsimp only; rw [← hbDS]; rw [hcDS, add_zero] at hd; exact hd)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hcDS, add_zero, hbDS]
  · rw [hy, hbBExt, hcBExt, add_zero, add_assoc, ← Multiset.replicate_add, hbWMs]
    congr 2
    have hbLe' : (bS.map (fun u => u.2.length)).sum ≤ s5ItemsDF b_cur := hbLe
    rw [← hbDF]
    change b₁ + s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum =
      (s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum) + b₁
    clear * - hbLe'; omega
  · rw [hz, hcCExt, add_zero, hcCMs, hbCExt]

private lemma h3_h4_h2_h2_call_H3 (hH3 : H3) {d M p q t sr b₁ c₁ d_00 d_start d_end : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hhead_dom : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg))
    (js je u0 : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb_int.sum = c₁) (hec_tot : ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_all : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 → eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0)
    (hcost_add : ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      2 + ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF + (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF) ≤ (t - M) + q - 1))
    (hswap_v_ok : ∀ (v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg = 3 →
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg = 3 →
      (b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).deg = 2 →
      (c_in[u0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u0.isLt)).deg = 2 + b₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).deg ≤ 3) →
      1 + ((b_cur[v.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub v.isLt)).dF +
        (c_in[u0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1)
    (hncb : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bS := b_cur.map (fun it => (it.deg, it.ops.map s5OpToPair))
  let cD := c_in.map S5Item.deg
  rcases s5_partC_items_eval b_cur hb_pC hb_all with ⟨hbDF, hbDS, hbBExt, hbWMs, hbCExt, hbLe⟩
  rcases s5_nil_items_eval c_in hc_nil with ⟨hcDF, hcDS, hcBExt, hcCExt, hcCMs⟩
  have hbSl : bS.length = M := by simp [bS, hblen]
  have hcDl : cD.length = M := by simp [cD, hclen]
  have hbS_get : ∀ i (hi : i < M), bS[i]! = ((b_cur[i]'(hblen.symm ▸ hi)).deg, (b_cur[i]'(hblen.symm ▸ hi)).ops.map s5OpToPair) := fun i hi => by
    rw [getElem!_pos bS i (by omega)]; simp [bS]
  have hcD_get : ∀ i (hi : i < M), cD[i]! = (c_in[i]'(hclen.symm ▸ hi)).deg := fun i hi => by
    rw [getElem!_pos cD i (by omega)]; simp [cD]
  have hdi_get : ∀ i (hi : i < M - 1), d_int[i]! = d_int[i]'(hdil.symm ▸ hi) := fun i hi => getElem!_pos d_int i (by omega)
  have hb_df_at : ∀ i (hi : i < M), ((bS[i]!.2).map (fun z => z.1 - z.2)).sum = (b_cur[i]'(hblen.symm ▸ hi)).dF := fun i hi => by
    rw [hbS_get i hi]; exact (s5_partC_ops_eval _ (hb_pC _ (List.getElem_mem _)) (hb_all _ (List.getElem_mem _)).2).1.symm
  have hc_df_at : ∀ i (hi : i < M), (c_in[i]'(hclen.symm ▸ hi)).dF = 0 := fun i hi => by
    simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
  have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
      (∀ w : Fin (M - 1), w ≠ u0 → L[w.val]'(hL.symm ▸ w.isLt) = 0) →
      L.sum = L[u0.val]'(hL.symm ▸ u0.isLt) := fun L hL hz => by
    have hof : L = List.ofFn (fun x : Fin (M - 1) => L[x.val]'(hL.symm ▸ x.isLt)) := by
      apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
    simp [Finset.sum_eq_zero (fun w hw => hz w (Finset.ne_of_mem_erase hw))]
  have hebu : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁ := by
    have := hsum_only eb_int hebl (fun w hw => by have h0 := hu0_uniq w hw; clear * - h0; omega)
    clear * - this heb_tot; omega
  have hecu : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁ := by
    have := hsum_only ec_int hecl (fun w hw => by have h0 := hu0_uniq w hw; clear * - h0; omega)
    clear * - this hec_tot; omega
  have heb_at : ∀ i (hi : i < M - 1), eb_int[i]'(hebl.symm ▸ hi) = if i = u0.val then c₁ else 0 := fun i hi => by
    split_ifs with h
    · subst h; exact hebu
    · have h0 := hu0_uniq ⟨i, hi⟩ (fun heq => h (congrArg Fin.val heq)); dsimp only at h0; clear * - h0; omega
  have hec_at : ∀ i (hi : i < M - 1), ec_int[i]'(hecl.symm ▸ hi) = if i = u0.val then b₁ else 0 := fun i hi => by
    split_ifs with h
    · subst h; exact hecu
    · have h0 := hu0_uniq ⟨i, hi⟩ (fun heq => h (congrArg Fin.val heq)); dsimp only at h0; clear * - h0; omega
  have hres := hH3 d M p q t sr b₁ c₁ d_00 d_start d_end js.val je.val u0.val bS cD d_int
    hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcDl js.isLt je.isLt u0.isLt
    (fun u hu => by
      rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩
      exact ⟨(hb_all it hit).1, s5_partC_ops_valid_to_pair it.ops (hb_pC it hit) (hb_all it hit).2 (h2_b it hit)⟩)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact (hc_all it hit).1)
    (by
      rcases hhead_dom with h | h
      · left; intro u hu; rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩
        rw [hbS_get 0 (by omega)]; exact h it hit
      · right; intro x hx; rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
        rw [hcD_get 0 (by omega)]; exact h it hit)
    hdil hd_tot
    (by rw [hbS_get 0 (by omega)]; exact hb0_eq)
    (by rw [hcD_get 0 (by omega)]; exact hc0_eq)
    (fun i hi => by
      rw [hdi_get i hi, hbS_get (i + 1) (by omega), hcD_get (i + 1) (by omega), ← heb_at i hi, ← hec_at i hi]
      exact hpt i hi)
    (fun h1 h2 h => hjs_ne h1 h2 (Fin.ext h))
    (by dsimp only; rw [← hbDF]; rw [hcDF, add_zero] at hsum_f; exact hsum_f)
    (fun i hi => by
      dsimp only; rw [hb_df_at (i + 1) (by omega)]
      have := hcost_leB ⟨i, hi⟩; dsimp only at this
      rw [hc_df_at (i + 1) (by omega), add_zero, heb_at i hi, hec_at i hi] at this
      split_ifs at this ⊢ <;> clear * - this <;> omega)
    (fun i hi => by
      dsimp only; rw [hb_df_at (i + 1) (by omega), ← hbDF]
      have := h2D_all ⟨i, hi⟩; dsimp only at this
      rw [hc_df_at (i + 1) (by omega), hcDF, add_zero, add_zero] at this; clear * - this; omega)
    (fun v hv hne => by
      dsimp only; rw [hb_df_at (v + 1) (by omega)]
      have := hcost_add ⟨v, hv⟩ (hu0_uniq ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h)))
      rw [hc_df_at (v + 1) (by omega), add_zero] at this
      split_ifs with h3
      · exact this.2 h3
      · exact this.1)
    (fun v hv hne hb03 hc03 hbv2 hcv2 hcu0 hw3 => by
      dsimp only; rw [hb_df_at (v + 1) (by omega)]
      rw [hbS_get 0 (by omega)] at hb03; rw [hcD_get 0 (by omega)] at hc03
      rw [hbS_get (v + 1) (by omega)] at hbv2; rw [hcD_get (v + 1) (by omega)] at hcv2
      rw [hcD_get (u0.val + 1) (by omega)] at hcu0
      have := hswap_v_ok ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h)) hb03 hc03 hbv2 hcv2 hcu0
        (fun w hw => by
          have h := hw3 w.val w.isLt (fun heq => hw (Fin.ext heq))
          rw [hcD_get (w.val + 1) (by omega)] at h; exact h)
      rw [hc_df_at (u0.val + 1) (by omega), add_zero] at this; exact this)
    (fun ⟨h1, h2, h3, h4, h5⟩ => hncb ⟨fun it hit => h1 _ (List.mem_map_of_mem hit),
      fun it hit => h2 _ (List.mem_map_of_mem hit), h3, h4, h5⟩)
    (by dsimp only; rw [← hbDS]; rw [hcDS, add_zero] at hd; exact hd)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hcDS, add_zero, hbDS]
  · rw [hy, hbBExt, hcBExt, add_zero, add_assoc, ← Multiset.replicate_add, hbWMs]
    congr 2
    have hbLe' : (bS.map (fun u => u.2.length)).sum ≤ s5ItemsDF b_cur := hbLe
    rw [← hbDF]
    change b₁ + s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum =
      (s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum) + b₁
    clear * - hbLe'; omega
  · rw [hz, hcCExt, add_zero, hcCMs, hbCExt]

private lemma h3_h4_h2_h2_call_H4 (hH4 : H4) {d M p q t : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_pC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (hb3 : ∀ it ∈ b_cur, it.deg = 3) (hc3 : ∀ it ∈ c_in, it.deg = 3)
    (h2_eq : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 2)
    (hb0_max : ∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + 1 + 1)
    (hd : d = p + q + t + (M - 2) + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate ((M - 2) + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate 1 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bS := b_cur.map (fun it => (it.deg, it.ops.map s5OpToPair))
  rcases s5_partC_items_eval b_cur hb_pC hb_all with ⟨hbDF, hbDS, hbBExt, hbWMs, hbCExt, _⟩
  rcases s5_nil_items_eval c_in hc_nil with ⟨hcDF, hcDS, hcBExt, hcCExt, hcCMs⟩
  let bS4 := b_cur.map (fun it => it.ops.map s5OpToPair)
  have hbS4_l : bS4.length = M := by simp [bS4, hblen]
  have hbS4_0 : bS4[0]! = (b_cur[0]'(by omega)).ops.map s5OpToPair := by
    rw [getElem!_pos bS4 0 (by omega)]; simp [bS4]
  have hbS4_df : (bS4.map (fun L => (L.map (fun z => z.1 - z.2)).sum)).sum = s5ItemsDF b_cur := by
    rw [hbDF]; simp [bS4, List.map_map, Function.comp_def]
  have hbS4_ds : (bS4.map (fun L => (L.map Prod.snd).sum)).sum = s5ItemsDS b_cur := by
    rw [hbDS]; simp [bS4, List.map_map, Function.comp_def]
  have hbS4_len_eq : (bS4.map List.length).sum = (bS.map (fun u => u.2.length)).sum := by
    simp [bS4, bS, List.map_map, Function.comp_def]
  have hbS4_df_2l : s5ItemsDF b_cur = 2 * (bS4.map List.length).sum := by
    have haux : ∀ L : List S5Op, (∀ op ∈ L, s5OpDF op = 2) → s5OpsDF L = 2 * L.length := fun L hL => by
      induction L with | nil => simp [s5OpsDF] | cons o r ih =>
        simp only [s5OpsDF, hL o (List.mem_cons_self ..), List.length_cons, ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]; omega
    have haux2 : ∀ B : List S5Item, (∀ it ∈ B, ∀ op ∈ it.ops, s5OpDF op = 2) →
        s5ItemsDF B = 2 * (B.map (fun it => it.ops.length)).sum := fun B hB => by
      induction B with | nil => simp [s5ItemsDF] | cons it r ih =>
        have hhd : s5ItemsDF (it :: r) = s5OpsDF it.ops + s5ItemsDF r := rfl
        rw [hhd, haux it.ops (hB it (List.mem_cons_self ..)), ih (fun u hu => hB u (List.mem_cons_of_mem _ hu))]
        simp only [List.map_cons, List.sum_cons]; omega
    rw [haux2 b_cur h2_eq]; congr 1; simp [bS4, List.map_map, Function.comp_def]
  have hbS4_w : (bS4.map (fun L => 3 + (L.map (fun z => z.2 + 1)).sum) : Multiset ℕ) = s5ItemsWMs b_cur := by
    rw [hbWMs]; congr 1
    apply List.ext_getElem (by simp [bS4]); intro i hi _
    simp only [List.getElem_map, bS4]
    rw [hb3 _ (List.getElem_mem _)]
  have hbS4_c : ((bS4.map (fun L => L.map Prod.fst)).flatten : Multiset ℕ) = s5ItemsCExt b_cur := by
    rw [hbCExt]; simp [bS4, List.map_map, Function.comp_def]
  have hc_rep3 : Multiset.replicate M 3 = s5ItemsCMs c_in := by
    rw [hcCMs]
    have h1 : c_in.map S5Item.deg = List.replicate M 3 := by
      apply List.ext_getElem (by simp [hclen]); intro i hi _
      simp only [List.getElem_map, List.getElem_replicate]
      exact hc3 _ (List.getElem_mem _)
    rw [h1, Multiset.coe_replicate]
  have hres := hH4 d M p q t bS4 hM3 hp2 hpq hq3 hqt hMt1 hMpq hbS4_l
    (fun L hL z hz => by
      rcases List.mem_map.mp hL with ⟨it, hit, rfl⟩
      rcases List.mem_map.mp hz with ⟨op, hop, rfl⟩
      rcases hb_pC it hit op hop with ⟨y, k, rfl⟩
      have hvo := ((s5e1_s5OpsValid_iff true it.ops).mp (hb_all it hit).2 (.partC y k) hop).2
      have h2o := h2_eq it hit (.partC y k) hop
      simp only [s5OpValid] at hvo; simp only [s5OpDF] at h2o; simp only [s5OpToPair]
      exact ⟨hvo.1, hvo.2, h2o⟩)
    (fun L hL => by
      dsimp only
      rcases List.mem_map.mp hL with ⟨it, hit, rfl⟩
      rw [hbS4_0, ← (s5_partC_ops_eval it.ops (hb_pC it hit) (hb_all it hit).2).1,
        ← (s5_partC_ops_eval _ (hb_pC _ (List.getElem_mem _)) (hb_all _ (List.getElem_mem _)).2).1]
      exact hb0_max it hit)
    (by rw [hbS4_df]; clear * - hsum_f hcDF; omega)
    (by rw [hbS4_ds]; clear * - hd hcDS; omega)
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hbS4_ds, hcDS, add_zero]
  · rw [hy, hbS4_w, hbBExt, hcBExt, add_zero, add_assoc, ← Multiset.replicate_add]
    congr 2; change 1 + (bS4.map List.length).sum = (s5ItemsDF b_cur - (bS.map (fun u => u.2.length)).sum) + 1
    rw [← hbS4_len_eq, hbS4_df_2l]; omega
  · rw [hz, hc_rep3, hbS4_c, hcCExt, add_zero]; simp

private lemma h3_h4_h2_h2_from_alloc (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) :
    s5_dm2_partC_alloc_prop := by
  intro d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1
    b_cur c_in hblen hclen hb_all hc_all h2_b _ hc_nil hb_pC hhead_dom js je d_int eb_int ec_int
    hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f hcost_leB h2D_all
    hcost_add hswap_v_ok _ hd00_W0 hcaseB_guard hd
  by_cases hW0p : 1 ≤ eb0 + ec0 + ((b_cur[0]'(by clear * - hblen hM3; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length
  · exact h3_h4_h2_h2_call_H1 hH1 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b hc_nil hb_pC js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq
      hpt heb_tot hec_tot hjs_ne hsum_f hcost_leB h2D_all hd00_W0 hW0p hd
  · have hW0z : eb0 + ec0 = 0 := by clear * - hW0p; omega
    have heb0z : eb0 = 0 := by clear * - hW0z; omega
    have hec0z : ec0 = 0 := by clear * - hW0z; omega
    have hu0z : ((b_cur[0]'(by clear * - hblen hM3; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
      clear * - hW0p; omega
    have hd00 : d_00 = 0 ∨ M = 3 := by
      rcases hd00_W0 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; clear * - h hW0z; omega
    by_cases hsep2 : ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt) +
          ((b_cur[u1.val + 1]'(by clear * - hblen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length ∧
        1 ≤ eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt) +
          ((b_cur[u2.val + 1]'(by clear * - hblen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length
    · rcases hsep2 with ⟨u1, u2, hne, h1p, h2p⟩
      exact h3_h4_h2_h2_call_H2 hH2 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all
        h2_b hc_nil hb_pC js je d_int eb_int ec_int hdil hebl hecl hd_tot
        (by clear * - hb0_eq heb0z; omega) (by clear * - hc0_eq hec0z; omega) hpt
        (by clear * - heb_tot heb0z; omega) (by clear * - hec_tot hec0z; omega) hjs_ne
        hsum_f hcost_leB hd00 hu0z u1 u2 hne h1p h2p hd
    · push Not at hsep2
      have hex_u0 : ∃ u0 : Fin (M - 1), 1 ≤ eb_int[u0.val]'(hebl.symm ▸ u0.isLt) + ec_int[u0.val]'(hecl.symm ▸ u0.isLt) := by
        by_contra hall0; push Not at hall0
        have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have := hall0 ⟨i, by omega⟩; dsimp only at this; omega)
        clear * - hz heb_tot hW0z hc1; omega
      rcases hex_u0 with ⟨u0, hu0_pos⟩
      have hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 → eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
        have := hsep2 u0 v hv.symm (by clear * - hu0_pos; omega); omega
      by_cases hcb : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1
      · rcases hcaseB_guard hcb with ⟨_, _, hb0_max, _⟩
        rcases hcb with ⟨hb3, hc3, hsr_eq, hb1_1, hc1_1⟩
        by_cases hu0_has1 : 1 ≤ ((b_cur[u0.val + 1]'(by clear * - hblen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length
        · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
          have hv_ne : v ≠ u0 := by
            intro h; have := congrArg Fin.val h; dsimp only [v] at this; split_ifs at this <;> simp at this <;> omega
          let b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
          have hbsw_len : b_sw.length = M := by simp [b_sw, hblen]
          have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) :=
            Multiset.coe_eq_coe.mpr (List.swap_perm b_cur (u0.val + 1) (v.val + 1))
          have hms_w : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
            simpa only [s5ItemsWMs, Multiset.map_coe] using
              congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbsw_ms
          have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
            simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using
              congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbsw_ms
          have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
            simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using
              congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbsw_ms
          have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
            simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using
              congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbsw_ms
          have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
            simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using
              congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbsw_ms
          have hd00_z : d_00 = 0 := by
            have := hb3 (b_cur[0]'(by clear * - hblen hM3; omega)) (List.getElem_mem _)
            clear * - this hb0_eq; omega
          have hb_sw0 : b_sw[0]'(by clear * - hbsw_len hM3; omega) = b_cur[0]'(by clear * - hblen hM3; omega) := by
            dsimp only [b_sw]; exact List.getElem_swap_of_ne (by omega) (by omega) _
          have hcDF : s5ItemsDF c_in = 0 := (s5_nil_items_eval c_in hc_nil).1
          have hres := h3_h4_h2_h2_call_H2 (d := d) hH2 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw c_in hbsw_len hclen
            (fun it hit => hb_all it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) hc_all
            (fun it hit => h2_b it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) hc_nil
            (fun it hit => hb_pC it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit)))
            js je d_int eb_int ec_int hdil hebl hecl hd_tot
            (by rw [hb_sw0]; clear * - hb0_eq heb0z; omega)
            (by clear * - hc0_eq hec0z; omega)
            (fun i hi => by
              have h := hpt i hi
              have hb3_s := hb3 (b_sw[i + 1]'(by clear * - hbsw_len hi; omega))
                (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem _)))
              have hb3_o := hb3 (b_cur[i + 1]'(by clear * - hblen hi; omega)) (List.getElem_mem _)
              exact ⟨by clear * - h hb3_s hb3_o; omega, h.2⟩)
            (by clear * - heb_tot heb0z; omega) (by clear * - hec_tot hec0z; omega) hjs_ne
            (by rw [hms_df]; exact hsum_f)
            (fun u => by
              have hcu0 : (c_in[u.val + 1]'(by clear * - hclen; omega)).dF = 0 := by
                simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
              have hdu_le : (b_sw[u.val + 1]'(by clear * - hbsw_len; omega)).dF ≤ (b_cur[0]'(by clear * - hblen hM3; omega)).dF :=
                hb0_max _ (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem _)))
              have h2d : 2 * (b_sw[u.val + 1]'(by clear * - hbsw_len; omega)).dF ≤ s5ItemsDF b_sw := by
                have h0u : (b_sw[0]'(by clear * - hbsw_len hM3; omega)).dF + (b_sw[u.val + 1]'(by clear * - hbsw_len; omega)).dF ≤ s5ItemsDF b_sw := by
                  have hsp := s5e1_itemsDF_split b_sw hbsw_len (by clear * - hM3; omega)
                  have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Fin (M - 1) => (b_sw[x.val + 1]'(by clear * - hbsw_len; omega)).dF) (List.mem_finRange u))
                  clear * - hsp hmem; omega
                rw [hb_sw0] at h0u; clear * - h0u hdu_le; omega
              have hwu_le : eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) ≤ 2 := by
                have h1 := List.le_sum_of_mem (List.getElem_mem (l := eb_int) (n := u.val) (hebl.symm ▸ u.isLt))
                have h2 := List.le_sum_of_mem (List.getElem_mem (l := ec_int) (n := u.val) (hecl.symm ▸ u.isLt))
                clear * - h1 h2 heb_tot hec_tot hb1_1 hc1_1; omega
              by_cases hq4 : 4 ≤ q
              · clear * - h2d hcu0 hwu_le hsum_f hms_df hcDF hp2 hpq hq4 hqt hMt1 hM3 hb1_1 hc1_1; omega
              · have hq3_eq : q = 3 := by clear * - hq3 hq4; omega
                by_cases hD1 : s5ItemsDF b_cur ≤ 1
                · clear * - h2d hms_df hD1 hcu0 hwu_le hq3_eq hMt1; omega
                · clear * - h2d hms_df hD1 hcu0 hwu_le hsum_f hcDF hp2 hpq hq3_eq hqt hMt1 hM3 hb1_1 hc1_1; omega)
            (Or.inl hd00_z) (by rw [hb_sw0]; exact hu0z) u0 v hv_ne.symm
            (by clear * - hu0_pos; omega)
            (by
              have hbv : b_sw[v.val + 1]'(by clear * - hbsw_len; omega) = b_cur[u0.val + 1]'(by clear * - hblen; omega) := by
                dsimp only [b_sw]; rw [List.getElem_swap_right]
                exact dif_pos (hblen.symm ▸ Nat.add_lt_of_lt_sub u0.isLt)
              rw [hbv]; clear * - hu0_has1; omega)
            (by rw [hms_ds]; exact hd)
          rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
          exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩
        · have h2_eq : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 2 := fun it hit op hop => by
            have hle := h2_b it hit op hop
            have hge1 : 1 ≤ s5OpDF op := by
              rcases hb_pC it hit op hop with ⟨y, k, rfl⟩
              have hv := ((s5e1_s5OpsValid_iff true it.ops).mp (hb_all it hit).2 (.partC y k) hop).2
              simp [s5OpValid] at hv; simp [s5OpDF]; omega
            by_contra hne2
            have h1 : s5OpDF op = 1 := by omega
            rcases List.getElem_of_mem hit with ⟨idx, hidx, rfl⟩
            cases idx with
            | zero =>
              have hmem : op ∈ (b_cur[0]'(by omega)).ops.filter (fun op => decide (s5OpDF op = 1)) :=
                List.mem_filter.mpr ⟨hop, by simp [h1]⟩
              have := List.length_pos_of_mem hmem; omega
            | succ j =>
              by_cases hju : j = u0.val
              · subst hju
                have hmem : op ∈ (b_cur[u0.val + 1]'(by omega)).ops.filter (fun op => decide (s5OpDF op = 1)) :=
                  List.mem_filter.mpr ⟨hop, by simp [h1]⟩
                have := List.length_pos_of_mem hmem; omega
              · have hv_u0 := hsep2 u0 ⟨j, by clear * - hidx hblen; omega⟩ (fun h => hju (congrArg Fin.val h).symm) (by clear * - hu0_pos; omega)
                dsimp only at hv_u0
                have hmem : op ∈ (b_cur[j + 1]'(by clear * - hidx hblen; omega)).ops.filter (fun op => decide (s5OpDF op = 1)) :=
                  List.mem_filter.mpr ⟨hop, by simp [h1]⟩
                have hpos := List.length_pos_of_mem hmem; clear * - hpos hv_u0; omega
          subst hsr_eq hb1_1 hc1_1
          exact h3_h4_h2_h2_call_H4 hH4 hM3 hp2 hpq hq3 hqt hMt1 hMpq b_cur c_in hblen hclen
            hb_all hc_nil hb_pC hb3 hc3 h2_eq hb0_max hsum_f hd
      · exact h3_h4_h2_h2_call_H3 hH3 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
          hb_all hc_all h2_b hc_nil hb_pC hhead_dom js je u0 d_int eb_int ec_int hdil hebl hecl hd_tot
          (by clear * - hb0_eq heb0z; omega) (by clear * - hc0_eq hec0z; omega) hpt
          (by clear * - heb_tot heb0z; omega) (by clear * - hec_tot hec0z; omega) hjs_ne
          hsum_f hcost_leB h2D_all hu0_uniq (hcost_add hW0z ⟨u0, hu0_uniq⟩) (hswap_v_ok u0) hcb hd

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  have _ := ha; have _ := hs1
  dsimp only at hcond
  set st := (cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)
  set dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
  change st.2.2.1 = 0 ∧ (st.2.1 ≤ dcap ∨ bL.length = 3) ∧ bL.length + 1 ≤ t ∧ bL.length ≤ p + q - 2 ∧ 1 ≤ st.2.2.2 ∧ st.2.2.2 ≤ 2 at hcond
  rcases hcond with ⟨hrem0, hterm_st, hMt1, hMpq, hm1, hdm2_st⟩
  rcases s5_exitA_setup_light hb hc heuler hab hac ha_eq hdA hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4
      hbL_pw hbL_ms hcL_pw hcL_ms hrem0 with
    ⟨b1, c_in, b₁_fin, sr1, hM3, hb1_len, hcin_len, hb1_lex, hb1_all, hb1_0,
     hcin_lex, hcin_all, hcin0, hb1_pos, hc1, hs1, hs2, hsum_f, hd_eq, hsrc, hsrb,
     _, hops_max, hm_ex, hdeg2_b1, hst_sr, hdcap_eq, hwrap⟩
  change st.2.2.2 = 0 ∨ ∃ it ∈ b1, ∃ op ∈ it.ops, s5OpDF op = st.2.2.2 at hm_ex
  have hterm : sr1 ≤ s5DcapAll b1 c_in ∨ bL.length = 3 := by
    rw [← hst_sr, ← hdcap_eq]; exact hterm_st
  have h2_b : ∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop =>
    le_trans (hops_max it hit op hop).2 hdm2_st
  have h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
    rw [(hcin_all it hit).2] at hop; simp at hop
  have h2D_b2 : ∀ i (hi : i < bL.length), (b1[i]'(by clear * - hi hb1_len; omega)).deg = 2 →
      2 * (b1[i]'(by clear * - hi hb1_len; omega)).dF ≤ s5ItemsDF b1 + 2 := fun i hi hd2 => by
    rcases hdeg2_b1 _ (List.getElem_mem _) hd2 with h0 | ⟨op, hop, hle⟩
    · clear * - h0; omega
    · have hop2 := h2_b _ (List.getElem_mem _) op hop; clear * - hle hop2; omega
  have hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0 := fun it hit _ => by
    simp [S5Item.dF, (hcin_all it hit).2, s5OpsDF]
  have hD_pos : 0 < s5ItemsDF b1 := by
    rcases hm_ex with h0 | ⟨it, hit, op, hop, heq⟩
    · exfalso; clear * - h0 hm1; omega
    · have hle1 : s5OpDF op ≤ it.dF := by
        dsimp only [S5Item.dF]; rw [s5OpsDF_eq_sum]; exact List.le_sum_of_mem (List.mem_map_of_mem hop)
      have hle2 : it.dF ≤ s5ItemsDF b1 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit)
      clear * - heq hm1 hle1 hle2; omega
  have hcaseB_guard : (∀ it ∈ b1, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr1 = bL.length - 2 ∧ b₁_fin = 1 ∧ c.count 1 = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b1, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b1, it.dF ≤ (b1[0]'(by clear * - hb1_len hM3; omega)).dF) ∧
      0 < s5ItemsDF b1 := fun ⟨hb3, _, _, _, _⟩ =>
    ⟨fun it hit => (hcin_all it hit).2,
     fun it hit op hop => (hops_max it hit op hop).1,
     fun it hit => by
       rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
       cases i with
       | zero => exact le_rfl
       | succ m =>
         have hlex := list_pairwise_ge_getElem (r := s5LexItems) hb1_lex (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
         have h0 := hb3 _ (List.getElem_mem (l := b1) (n := 0) (by clear * - hM3 hb1_len; omega))
         have hm := hb3 _ (List.getElem_mem hi)
         dsimp only [s5LexItems] at hlex; clear * - hlex h0 hm; omega,
     hD_pos⟩
  apply hwrap
  exact s5_originA1_Dm2_posD_red hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1_pos hc1 b1 c_in hb1_len hcin_len
    hb1_lex hcin_lex hb1_all hb1_0 (fun it hit => (hcin_all it hit).1) hcin0 h2_b h2_c
    (fun it hit => (hcin_all it hit).2) (fun it hit op hop => (hops_max it hit op hop).1)
    hs1 hs2 hsum_f hsrc hsrb h2D_b2 hc2_df0 hcaseB_guard hterm (by clear * - hD_pos; omega) hd_eq
    (h3_h4_h2_h2_from_alloc hH1 hH2 hH3 hH4)

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
