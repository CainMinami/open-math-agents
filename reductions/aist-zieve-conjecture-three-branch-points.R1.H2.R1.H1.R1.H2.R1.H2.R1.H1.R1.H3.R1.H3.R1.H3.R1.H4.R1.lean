import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H4.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H3.R1.H3.R1.H4.R1 for Exit C2 (1 <= u0, dirty c_fin)

Runs Stage 1, loop12, and Phase 1 pairC setup on the Y_top = 2 dirty c_fin branch, serializes
the exact pure-(partC 2 1, loop12, pairC 3 2) state (bS, cS), and splits into four subcases:
- H1: 2 <= u0.
- H2: u0 = 1, all loop12 ops have dF = 3 (h = 0).
- H3: u0 = 1, some loop12 op has dF >= 4 (h >= 1), and no loop12 op has dF = 3.
- H4: u0 = 1, some loop12 op has dF >= 4 (h >= 1), and some loop12 op has dF = 3.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1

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


private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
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


private def listPopAt {α : Type*} (L : List α) (j : ℕ) : List α :=
  L.take j ++ L.drop (j + 1)


private lemma listPopAt_props {α : Type*} (L : List α) {j : ℕ} (hj : j < L.length) :
    (listPopAt L j).length = L.length - 1 ∧
    ((L[j] :: listPopAt L j : List α) : Multiset α) = (L : Multiset α) := by
  have hsplit : L = L.take j ++ L[j] :: L.drop (j + 1) := by
    have h1 : L.drop j = L[j] :: L.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h1, List.take_append_drop]
  refine ⟨?_, ?_⟩
  · simp [listPopAt]; omega
  · conv_rhs => rw [hsplit]
    simp only [listPopAt, ← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]


private lemma list_set_pop_ms {α : Type*} (L : List α) {jh jp : ℕ} (hjh : jh < L.length)
    (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
    let Lrep := L.set jh x'
    let Lpop := listPopAt Lrep jp
    Lpop.length = L.length - 1 ∧
    ((L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (Lpop : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
  dsimp only
  have hrep_len : (L.set jh x').length = L.length := by simp
  have hrep_jp : (L.set jh x')[jp]'(by omega) = L[jp]'hjp := List.getElem_set_ne (Ne.symm hne) (by omega)
  rcases listPopAt_props (L.set jh x') (j := jp) (by omega) with ⟨hpl, hpms⟩
  have hrep_ms : ((L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α)) = (x' ::ₘ (L : Multiset α)) := by
    have h1 : L = L.take jh ++ (L[jh]'hjh) :: L.drop (jh + 1) := by
      rw [← List.drop_eq_getElem_cons hjh, List.take_append_drop]
    have h2 : L.set jh x' = L.take jh ++ x' :: L.drop (jh + 1) := List.set_eq_take_cons_drop _ hjh
    conv_lhs => rw [h2]
    conv_rhs => rw [h1]
    simp only [← Multiset.cons_coe, ← Multiset.coe_add, Multiset.add_cons]
    exact Multiset.cons_swap _ _ _
  refine ⟨by omega, ?_⟩
  have h1 : ((L[jp]'hjp) ::ₘ (listPopAt (L.set jh x') jp : Multiset α)) =
      ((L.set jh x') : Multiset α) := by
    rw [← hrep_jp]; simpa [← Multiset.cons_coe] using hpms
  calc (L[jp]'hjp) ::ₘ (L[jh]'hjh) ::ₘ (listPopAt (L.set jh x') jp : Multiset α)
      = (L[jh]'hjh) ::ₘ (L[jp]'hjp) ::ₘ (listPopAt (L.set jh x') jp : Multiset α) := Multiset.cons_swap _ _ _
    _ = (L[jh]'hjh) ::ₘ ((L.set jh x') : Multiset α) := by rw [h1]
    _ = x' ::ₘ (L : Multiset α) := hrep_ms


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum


private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in


private lemma list_sum_sub2_items (L : List S5Item) (h2 : ∀ it ∈ L, 2 ≤ it.deg) :
    (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu := h2 u (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega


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


private lemma s5e1_list_head_rel_of_pairwise {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) (hne : L ≠ []) {z : α} (hz : z ∈ L) :
    z = L.head hne ∨ r (L.head hne) z := by
  cases L with
  | nil => exact (hne rfl).elim
  | cons hd tl =>
    rcases List.mem_cons.mp hz with rfl | htl
    · exact Or.inl rfl
    · exact Or.inr ((List.pairwise_cons.mp hpw).1 z htl)


private lemma s5e1_list_zip_min_items_left :
    ∀ (L1 L2 : List S5Item) (hlen : L1.length = L2.length),
      (∀ i (hi : i < L1.length), (L1[i]'hi).deg ≤ (L2[i]'(by omega)).deg) →
      ((L1.zip L2).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum =
      (L1.map (fun it : S5Item => it.deg - 2)).sum
  | [], [], _, _ => by simp
  | a :: r1, b :: r2, hlen, hle => by
    have h0 : a.deg ≤ b.deg := hle 0 (by simp)
    have hr := s5e1_list_zip_min_items_left r1 r2 (by simp at hlen; omega)
      (fun i hi => hle (i + 1) (by simp; omega))
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hr]
    rw [Nat.min_eq_left (by omega)]


private lemma s5e1_list_zip_min_items_right :
    ∀ (L1 L2 : List S5Item) (hlen : L1.length = L2.length),
      (∀ i (hi : i < L1.length), (L2[i]'(by omega)).deg ≤ (L1[i]'hi).deg) →
      ((L1.zip L2).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum =
      (L2.map (fun it : S5Item => it.deg - 2)).sum
  | [], [], _, _ => by simp
  | a :: r1, b :: r2, hlen, hle => by
    have h0 : b.deg ≤ a.deg := hle 0 (by simp)
    have hr := s5e1_list_zip_min_items_right r1 r2 (by simp at hlen; omega)
      (fun i hi => hle (i + 1) (by simp; omega))
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, hr]
    rw [Nat.min_eq_right (by omega)]


private lemma s5e1_pk1_exists_pair {M c₁ b₁ sr : ℕ}
    (b_cur c_in : List S5Item)
    (hM2 : 2 ≤ M) (hc1 : 1 ≤ c₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr_gt : s5DcapAll b_cur c_in < sr) :
    let b0 := (b_cur[0]'(by omega)).deg
    let c0 := (c_in[0]'(by omega)).deg
    (c0 ≤ b0 →
      (∃ j, 1 ≤ j ∧ ∃ hjM : j < M, (b_cur[j]'(by omega)).deg < (c_in[j]'(by omega)).deg) ∧
      (∀ j (_ : 1 ≤ j) (hjM : j < M), (b_cur[j]'(by omega)).deg < (c_in[j]'(by omega)).deg →
        (c_in[j]'(by omega)).deg - (b_cur[j]'(by omega)).deg ≤ b0 - 3 ∧
        (c_in[j]'(by omega)).deg - 2 ≤ sr)) ∧
    (b0 < c0 →
      (∃ j, 1 ≤ j ∧ ∃ hjM : j < M, (c_in[j]'(by omega)).deg < (b_cur[j]'(by omega)).deg) ∧
      (∀ j (_ : 1 ≤ j) (hjM : j < M), (c_in[j]'(by omega)).deg < (b_cur[j]'(by omega)).deg →
        (b_cur[j]'(by omega)).deg - (c_in[j]'(by omega)).deg ≤ c0 - 3 ∧
        (b_cur[j]'(by omega)).deg - 2 ≤ sr)) := by
  have hb_cons : b_cur = (b_cur[0]'(by omega)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(by omega)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hbt_sum : (b_cur.tail.map (fun it => it.deg - 2)).sum + ((b_cur[0]'(by omega)).deg - 3) =
      sr + c₁ := by
    have h1 := list_sum_sub2_items b_cur.tail
      (fun it hit => hb2 it (by rw [hb_cons]; exact List.mem_cons_of_mem _ hit))
    have h2 : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have htl : b_cur.tail.length = M - 1 := by simp [hblen]
    omega
  have hct_sum : (c_in.tail.map (fun it => it.deg - 2)).sum + ((c_in[0]'(by omega)).deg - 3) =
      sr + b₁ := by
    have h1 := list_sum_sub2_items c_in.tail
      (fun it hit => hc2 it (by rw [hc_cons]; exact List.mem_cons_of_mem _ hit))
    have h2 : (c_in.map S5Item.deg).sum =
        (c_in[0]'(by omega)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have htl : c_in.tail.length = M - 1 := by simp [hclen]
    omega
  have hdcap_eq : s5DcapAll b_cur c_in =
      min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) + s5DcapInt b_cur c_in := by
    simp only [s5DcapAll, hhd_b, hhd_c]
  refine ⟨fun hcb => ⟨?_, ?_⟩, fun hbc => ⟨?_, ?_⟩⟩
  · by_contra hno; push Not at hno
    have hle : ∀ i (hi : i < b_cur.tail.length),
        (c_in.tail[i]'(by simp [hblen, hclen] at hi ⊢; omega)).deg ≤ (b_cur.tail[i]'hi).deg := by
      intro i hi
      have h1 := hno (i + 1) (by omega) (by simp [hblen] at hi; omega)
      simpa [List.getElem_tail] using h1
    have hmin_int := s5e1_list_zip_min_items_right b_cur.tail c_in.tail (by simp [hblen, hclen]) hle
    have hmin0 : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) =
        (c_in[0]'(by omega)).deg - 3 := Nat.min_eq_right (by omega)
    dsimp only [s5DcapInt] at hdcap_eq
    rw [hdcap_eq, hmin0, hmin_int] at hsr_gt; omega
  · intro j hj1 hjM hlt
    have hcj_le : (c_in[j]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg :=
      list_pairwise_ge_getElem hcpw (by omega) (by omega)
    have hbj_ge2 : 2 ≤ (b_cur[j]'(by omega)).deg := hb2 _ (List.getElem_mem _)
    have hsr_ge : (c_in[j]'(by omega)).deg - 2 ≤ sr := by
      have hmin0 : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) =
          (c_in[0]'(by omega)).deg - 3 := Nat.min_eq_right (by omega)
      rw [hdcap_eq, hmin0] at hsr_gt; omega
    refine ⟨?_, hsr_ge⟩
    by_contra hgt
    have heq_b0c0 : (b_cur[0]'(by omega)).deg = (c_in[0]'(by omega)).deg := by omega
    have hcj_eq : (c_in[j]'(by omega)).deg = (c_in[0]'(by omega)).deg := by omega
    have hbj_eq : (b_cur[j]'(by omega)).deg = 2 := by omega
    have hall_le : ∀ i (hi : i < b_cur.tail.length),
        (b_cur.tail[i]'hi).deg ≤ (c_in.tail[i]'(by simp [hblen, hclen] at hi ⊢; omega)).deg := by
      intro i hi
      simp only [List.getElem_tail]
      by_cases hij : i + 1 < j
      · have h1 := list_pairwise_ge_getElem hcpw (i := i + 1) (j := j) hij (by omega)
        have h2 := list_pairwise_ge_getElem hbpw (i := 0) (j := i + 1) (by omega) (by simp [hblen] at hi; omega)
        omega
      · by_cases heq : i + 1 = j
        · simp only [heq]; omega
        · have h1 := list_pairwise_ge_getElem hbpw (i := j) (j := i + 1) (by omega) (by simp [hblen] at hi; omega)
          have h2 : 2 ≤ (c_in[i + 1]'(by simp [hblen] at hi; omega)).deg := hc2 _ (List.getElem_mem _)
          omega
    have hmin_int := s5e1_list_zip_min_items_left b_cur.tail c_in.tail (by simp [hblen, hclen]) hall_le
    have hmin0 : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) =
        (b_cur[0]'(by omega)).deg - 3 := by omega
    dsimp only [s5DcapInt] at hdcap_eq
    rw [hdcap_eq, hmin0, hmin_int] at hsr_gt; omega
  · by_contra hno; push Not at hno
    have hle : ∀ i (hi : i < b_cur.tail.length),
        (b_cur.tail[i]'hi).deg ≤ (c_in.tail[i]'(by simp [hblen, hclen] at hi ⊢; omega)).deg := by
      intro i hi
      have h1 := hno (i + 1) (by omega) (by simp [hblen] at hi; omega)
      simpa [List.getElem_tail] using h1
    have hmin_int := s5e1_list_zip_min_items_left b_cur.tail c_in.tail (by simp [hblen, hclen]) hle
    have hmin0 : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) =
        (b_cur[0]'(by omega)).deg - 3 := Nat.min_eq_left (by omega)
    dsimp only [s5DcapInt] at hdcap_eq
    rw [hdcap_eq, hmin0, hmin_int] at hsr_gt; omega
  · intro j hj1 hjM hlt
    have hbj_le : (b_cur[j]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg :=
      list_pairwise_ge_getElem hbpw (by omega) (by omega)
    have hcj_ge2 : 2 ≤ (c_in[j]'(by omega)).deg := hc2 _ (List.getElem_mem _)
    have hmin0 : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) =
        (b_cur[0]'(by omega)).deg - 3 := Nat.min_eq_left (by omega)
    rw [hdcap_eq, hmin0] at hsr_gt
    exact ⟨by omega, by omega⟩


private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)


private lemma s5InsertItem_pairwise_lex (x : S5Item) (L : List S5Item)
    (hpw : List.Pairwise s5LexItems L) :
    List.Pairwise s5LexItems (s5InsertItem x L) := by
  induction L with
  | nil => simp [s5InsertItem]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    have hpw' := ih htl
    simp only [s5InsertItem]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · have h1 := hhd z hzt
        dsimp only [s5LexItems] at h h1 ⊢
        omega
    · refine List.pairwise_cons.mpr ⟨?_, hpw'⟩
      intro z hz
      have hm : z ∈ (s5InsertItem x tl : Multiset S5Item) := Multiset.mem_coe.mpr hz
      have hpw_deg : List.Pairwise (fun a b => a.deg ≥ b.deg) tl :=
        htl.imp (fun {a b} hab => by dsimp only [s5LexItems] at hab; omega)
      rw [(s5InsertItem_props x tl hpw_deg).2.1] at hm
      rcases Multiset.mem_cons.mp hm with rfl | hzt
      · dsimp only [s5LexItems] at h ⊢; omega
      · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortItems_pairwise_lex (L : List S5Item) :
    List.Pairwise s5LexItems (s5SortItems L) := by
  induction L with
  | nil => simp [s5SortItems]
  | cons x rest ih => exact s5InsertItem_pairwise_lex x (s5SortItems rest) ih


private lemma list_count_pos_le_min :
    ∀ (U V : List ℕ), U.length = V.length →
      ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum ≤
        min (U.countP (fun x => decide (0 < x))) (V.countP (fun x => decide (0 < x))) := by
  intro U
  induction U with
  | nil => intro V hlen; cases V with | nil => simp | cons _ _ => simp at hlen
  | cons a U ih =>
    intro V hlen
    cases V with
    | nil => simp at hlen
    | cons b V =>
      have ih' := ih V (by simpa using hlen)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.countP_cons]
      by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> simp [ha, hb] <;> omega


private lemma list_count_pos_eq_min_desc :
    ∀ (U V : List ℕ), U.length = V.length →
      List.Pairwise (· ≥ ·) U → List.Pairwise (· ≥ ·) V →
      ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum =
        min (U.countP (fun x => decide (0 < x))) (V.countP (fun x => decide (0 < x))) := by
  intro U
  induction U with
  | nil => intro V hlen _ _; cases V with | nil => simp | cons _ _ => simp at hlen
  | cons a U ih =>
    intro V hlen hUp hVp
    cases V with
    | nil => simp at hlen
    | cons b V =>
      have ih' := ih V (by simpa using hlen) (List.pairwise_cons.mp hUp).2 (List.pairwise_cons.mp hVp).2
      have hUz : a = 0 → U.countP (fun x => decide (0 < x)) = 0 := fun ha0 => by
        rw [List.countP_eq_zero]; intro z hz
        have hle := (List.pairwise_cons.mp hUp).1 z hz
        simp; omega
      have hVz : b = 0 → V.countP (fun x => decide (0 < x)) = 0 := fun hb0 => by
        rw [List.countP_eq_zero]; intro z hz
        have hle := (List.pairwise_cons.mp hVp).1 z hz
        simp; omega
      have hzip_z : (a = 0 ∨ b = 0) →
          ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum = 0 := by
        intro h0
        have hle := list_count_pos_le_min U V (by simpa using hlen)
        rcases h0 with ha0 | hb0
        · rw [hUz ha0] at hle; omega
        · rw [hVz hb0] at hle; omega
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.countP_cons]
      by_cases ha : 0 < a <;> by_cases hb : 0 < b
      · simp [ha, hb, ih']; omega
      · have hb0 : b = 0 := by omega
        simp [ha, hb, hVz hb0, hzip_z (Or.inr hb0)]
      · have ha0 : a = 0 := by omega
        simp [ha, hb, hUz ha0, hzip_z (Or.inl ha0)]
      · have ha0 : a = 0 := by omega
        have hb0 : b = 0 := by omega
        simp [ha, hb, hUz ha0, hVz hb0, hzip_z (Or.inl ha0)]


private lemma list_zip_min_sub1 :
    ∀ (U V : List ℕ), U.length = V.length →
      ((U.zip V).map (fun p => min p.1 p.2)).sum =
        ((U.zip V).map (fun p => if 0 < p.1 ∧ 0 < p.2 then 1 else 0)).sum +
        (((U.map (· - 1)).zip (V.map (· - 1))).map (fun p => min p.1 p.2)).sum := by
  intro U
  induction U with
  | nil => intro V hlen; cases V with | nil => simp | cons _ _ => simp at hlen
  | cons a U ih =>
    intro V hlen
    cases V with
    | nil => simp at hlen
    | cons b V =>
      have ih' := ih V (by simpa using hlen)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      split_ifs <;> omega


private lemma list_sum_map_sub1_lt :
    ∀ (U : List ℕ), 0 < U.sum → (U.map (· - 1)).sum < U.sum := by
  intro U
  induction U with
  | nil => intro h; simp at h
  | cons a U ih =>
    intro h
    simp only [List.map_cons, List.sum_cons] at h ⊢
    by_cases ha : 0 < a
    · have hle : (U.map (· - 1)).sum ≤ U.sum := by
        clear * - ; induction U with | nil => simp | cons x r ihr => simp; omega
      omega
    · have hpos : 0 < U.sum := by omega
      have := ih hpos
      omega


private lemma list_zip_min_sort_le :
    ∀ (S : ℕ) (U V U' V' : List ℕ), U.sum ≤ S →
      U.Perm U' → V.Perm V' → U.length = V.length →
      List.Pairwise (· ≥ ·) U' → List.Pairwise (· ≥ ·) V' →
      ((U.zip V).map (fun p => min p.1 p.2)).sum ≤
        ((U'.zip V').map (fun p => min p.1 p.2)).sum := by
  intro S
  induction S with
  | zero =>
    intro U V U' V' hS _ _ _ _ _
    have hUz : ∀ x ∈ U, x = 0 := fun x hx => by
      have := List.le_sum_of_mem hx; omega
    have h0 : ((U.zip V).map (fun p => min p.1 p.2)).sum = 0 := by
      apply List.sum_eq_zero; intro z hz
      rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
      have ha : a = 0 := hUz a (List.of_mem_zip hab).1
      simp [ha]
    omega
  | succ S ih =>
    intro U V U' V' hS hUp hVp hlen hU'p hV'p
    by_cases hU0 : U.sum = 0
    · have hUz : ∀ x ∈ U, x = 0 := fun x hx => by
        have := List.le_sum_of_mem hx; omega
      have h0 : ((U.zip V).map (fun p => min p.1 p.2)).sum = 0 := by
        apply List.sum_eq_zero; intro z hz
        rcases List.mem_map.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
        have ha : a = 0 := hUz a (List.of_mem_zip hab).1
        simp [ha]
      omega
    · have hlen' : U'.length = V'.length := by rw [← hUp.length_eq, ← hVp.length_eq, hlen]
      rw [list_zip_min_sub1 U V hlen, list_zip_min_sub1 U' V' hlen']
      have h1 := list_count_pos_le_min U V hlen
      have h2 := list_count_pos_eq_min_desc U' V' hlen' hU'p hV'p
      have hcU : U.countP (fun x => decide (0 < x)) = U'.countP (fun x => decide (0 < x)) :=
        hUp.countP_eq _
      have hcV : V.countP (fun x => decide (0 < x)) = V'.countP (fun x => decide (0 < x)) :=
        hVp.countP_eq _
      have hsub_lt := list_sum_map_sub1_lt U (by omega)
      have h3 := ih (U.map (· - 1)) (V.map (· - 1)) (U'.map (· - 1)) (V'.map (· - 1))
        (by omega) (hUp.map _) (hVp.map _) (by simp [hlen])
        (List.pairwise_map.mpr (hU'p.imp (fun {a b} h => by omega)))
        (List.pairwise_map.mpr (hV'p.imp (fun {a b} h => by omega)))
      omega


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


private lemma s5DcapAll_sort_ge {M : ℕ} (b c : List S5Item) (hM1 : 1 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0_s : 3 ≤ ((s5SortItems b)[0]'(by rw [(s5SortItems_props b).1]; omega)).deg)
    (hc0_s : 3 ≤ ((s5SortItems c)[0]'(by rw [(s5SortItems_props c).1]; omega)).deg) :
    (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum ≤ s5DcapAll (s5SortItems b) (s5SortItems c) + 1 := by
  have hbp := s5SortItems_props b
  have hcp := s5SortItems_props c
  rw [s5DcapAll_add_one_eq (s5SortItems b) (s5SortItems c) hM1 (by omega) (by omega) hb0_s hc0_s]
  have hUp : (b.map (fun it => it.deg - 2)).Perm ((s5SortItems b).map (fun it => it.deg - 2)) :=
    (Multiset.coe_eq_coe.mp hbp.2.1.symm).map _
  have hVp : (c.map (fun it => it.deg - 2)).Perm ((s5SortItems c).map (fun it => it.deg - 2)) :=
    (Multiset.coe_eq_coe.mp hcp.2.1.symm).map _
  exact list_zip_min_sort_le _ _ _ _ _ le_rfl hUp hVp (by simp [hb, hc])
    (List.pairwise_map.mpr (hbp.2.2.imp (fun {x y} h => by omega)))
    (List.pairwise_map.mpr (hcp.2.2.imp (fun {x y} h => by omega)))


private lemma s5e1_map_deg_sum_cons (L : List S5Item) (hpos : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hpos).deg + (L.tail.map S5Item.deg).sum := by
  cases L with
  | nil => simp at hpos
  | cons a r => simp


private lemma s5e1_listPopAt_getElem {α : Type*} (L : List α) {j i : ℕ}
    (hj : j < L.length) (hi : i < (listPopAt L j).length) :
    (listPopAt L j)[i]'hi = if i < j then L[i]'(by
      have := (listPopAt_props L hj).1; omega) else L[i + 1]'(by
      have := (listPopAt_props L hj).1; omega) := by
  have h1 : (listPopAt L j)[i]'hi = (L.take j ++ L.drop (j + 1))[i]'(by
      simpa [listPopAt] using hi) := rfl
  rw [h1]
  by_cases hlt : i < j
  · rw [if_pos hlt, List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [if_neg hlt, List.getElem_append_right (by simp; omega), List.getElem_drop]
    congr 1; simp; omega


private lemma list_zip_min_pop_at {M j : ℕ} (b c : List S5Item) (b0' c0' : S5Item)
    (hblen : b.length = M) (hclen : c.length = M) (hj1 : 1 ≤ j) (hjM : j < M) :
    (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum ≤
    ((((listPopAt (b.set 0 b0') j).map (fun it : S5Item => it.deg - 2)).zip
      ((listPopAt (c.set 0 c0') j).map (fun it : S5Item => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum +
      ((b[0]'(by omega)).deg - b0'.deg) + (((c)[0]'(by omega)).deg - c0'.deg) +
      min ((b[j]'(by omega)).deg - 2) (((c)[j]'(by omega)).deg - 2) := by
  let f : Fin M → ℕ := fun i => min ((b[i.val]'(by omega)).deg - 2) (((c)[i.val]'(by omega)).deg - 2)
  let b1 := listPopAt (b.set 0 b0') j
  let c1 := listPopAt (c.set 0 c0') j
  have hb1l : b1.length = M - 1 := by
    have := (listPopAt_props (b.set 0 b0') (j := j) (by simp [hblen]; omega)).1
    simp [hblen] at this; exact this
  have hc1l : c1.length = M - 1 := by
    have := (listPopAt_props (c.set 0 c0') (j := j) (by simp [hclen]; omega)).1
    simp [hclen] at this; exact this
  let g : Fin (M - 1) → ℕ := fun i => min ((b1[i.val]'(by omega)).deg - 2) ((c1[i.val]'(by omega)).deg - 2)
  have hLHS : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum = ∑ i : Fin M, f i := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hblen, hclen])
    intro i hi _; simp [f]
  have hRHS : (((b1.map (fun it => it.deg - 2)).zip (c1.map (fun it => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum = ∑ i : Fin (M - 1), g i := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hb1l, hc1l])
    intro i hi _; simp [g]
  rw [hLHS, hRHS]
  have hb1_get : ∀ i (hi : i < M - 1),
      b1[i]'(by omega) = if i = 0 then b0' else if i < j then b[i]'(by omega) else b[i + 1]'(by omega) := by
    intro i hi
    have h1 := s5e1_listPopAt_getElem (b.set 0 b0') (j := j) (i := i) (by simp [hblen]; omega)
      (by change i < b1.length; omega)
    change b1[i]'(by omega) = _ at h1; rw [h1]
    by_cases hlt : i < j
    · rw [if_pos hlt]
      by_cases hi0 : i = 0
      · subst hi0; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm hi0)]; simp [hi0, hlt]
    · rw [if_neg hlt, List.getElem_set_ne (by omega)]
      simp [show i ≠ 0 by omega, hlt]
  have hc1_get : ∀ i (hi : i < M - 1),
      c1[i]'(by omega) = if i = 0 then c0' else if i < j then (c)[i]'(by omega) else (c)[i + 1]'(by omega) := by
    intro i hi
    have h1 := s5e1_listPopAt_getElem (c.set 0 c0') (j := j) (i := i) (by simp [hclen]; omega)
      (by change i < c1.length; omega)
    change c1[i]'(by omega) = _ at h1; rw [h1]
    by_cases hlt : i < j
    · rw [if_pos hlt]
      by_cases hi0 : i = 0
      · subst hi0; rw [List.getElem_set_self]; simp
      · rw [List.getElem_set_ne (Ne.symm hi0)]; simp [hi0, hlt]
    · rw [if_neg hlt, List.getElem_set_ne (by omega)]
      simp [show i ≠ 0 by omega, hlt]
  let emb : Fin (M - 1) ↪ Fin M :=
    ⟨fun i => if i.val < j then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩, by
      intro x y hxy; ext
      by_cases hx : x.val < j <;> by_cases hy : y.val < j <;> simp [hx, hy, Fin.ext_iff] at hxy ⊢ <;> omega⟩
  have hemb : ∀ i : Fin (M - 1), emb i = if i.val < j then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩ :=
    fun _ => rfl
  have hdisj : (⟨j, hjM⟩ : Fin M) ∉ Finset.univ.map emb := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro x hx; rw [hemb] at hx
    split_ifs at hx <;> simp [Fin.ext_iff] at hx <;> omega
  have hcard : (insert (⟨j, hjM⟩ : Fin M) (Finset.univ.map emb)).card = M := by
    rw [Finset.card_insert_of_notMem hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  have huniv : Finset.univ = insert (⟨j, hjM⟩ : Fin M) (Finset.univ.map emb) :=
    (Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)).symm
  have hsum_f : ∑ i : Fin M, f i = f ⟨j, hjM⟩ + ∑ i : Fin (M - 1), f (emb i) := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert hdisj, Finset.sum_map]
  rw [hsum_f]
  have h0_mem : (⟨0, by omega⟩ : Fin (M - 1)) ∈ (Finset.univ : Finset (Fin (M - 1))) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ g h0_mem]
  have hrest_eq : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (M - 1)), f (emb i) =
      ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (M - 1)), g i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi0 : i.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    rw [hemb]; dsimp only [f, g]
    rw [hb1_get i.val i.isLt, hc1_get i.val i.isLt]
    by_cases hlt : i.val < j <;> simp [hi0, hlt]
  rw [hrest_eq]
  have h0_le : f (emb ⟨0, by omega⟩) ≤ g ⟨0, by omega⟩ +
      ((b[0]'(by omega)).deg - b0'.deg) + (((c)[0]'(by omega)).deg - c0'.deg) := by
    have hlt0 : (0 : ℕ) < j := by omega
    rw [hemb]; dsimp only [f, g]
    rw [hb1_get 0 (by omega), hc1_get 0 (by omega)]
    simp only [hlt0, ↓reduceIte]
    omega
  dsimp only [f] at h0_le ⊢
  clear * - h0_le; omega


private lemma s5DcapAll_pop_step {M j sr delta : ℕ} (b c : List S5Item) (b0' c0' : S5Item)
    (hM2 : 2 ≤ M) (hblen : b.length = M) (hclen : c.length = M)
    (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (hb0_s : 3 ≤ ((s5SortItems (listPopAt (b.set 0 b0') j))[0]'(by
      rw [(s5SortItems_props _).1, (listPopAt_props _ (j := j) (by simp [hblen]; omega)).1]; simp [hblen]; omega)).deg)
    (hc0_s : 3 ≤ ((s5SortItems (listPopAt (c.set 0 c0') j))[0]'(by
      rw [(s5SortItems_props _).1, (listPopAt_props _ (j := j) (by simp [hclen]; omega)).1]; simp [hclen]; omega)).deg)
    (hall : sr ≤ s5DcapAll b c)
    (hdrop : ((b[0]'(by omega)).deg - b0'.deg) + (((c)[0]'(by omega)).deg - c0'.deg) +
      min ((b[j]'(by omega)).deg - 2) (((c)[j]'(by omega)).deg - 2) ≤ delta) :
    sr - delta ≤ s5DcapAll (s5SortItems (listPopAt (b.set 0 b0') j))
      (s5SortItems (listPopAt (c.set 0 c0') j)) := by
  have h1 := s5DcapAll_add_one_eq b c (by omega) hblen hclen hb0 hc0
  have h2 := list_zip_min_pop_at b c b0' c0' hblen hclen hj1 hjM
  have hb1l : (listPopAt (b.set 0 b0') j).length = M - 1 := by
    have := (listPopAt_props (b.set 0 b0') (j := j) (by simp [hblen]; omega)).1; simp [hblen] at this; exact this
  have hc1l : (listPopAt (c.set 0 c0') j).length = M - 1 := by
    have := (listPopAt_props (c.set 0 c0') (j := j) (by simp [hclen]; omega)).1; simp [hclen] at this; exact this
  have h3 := s5DcapAll_sort_ge (listPopAt (b.set 0 b0') j) (listPopAt (c.set 0 c0') j)
    (by omega) hb1l hc1l hb0_s hc0_s
  clear * - h1 h2 h3 hall hdrop; omega


private lemma s5_pk_step_pairC_lex {M c₁ b₁ sr Y_top jb jc : ℕ}
    (b_cur c_in : List S5Item)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hjbM : jb < M) (hjc1 : 1 ≤ jc) (hjcM : jc < M)
    (hb_keep3 : ∃ k, ∃ hkM : k < M, k ≠ jb ∧ 3 ≤ (b_cur[k]'(by omega)).deg)
    (hlt : (c_in[jc]'(by omega)).deg < (b_cur[jb]'(by omega)).deg)
    (he : (b_cur[jb]'(by omega)).deg - (c_in[jc]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg - 3)
    (hsr_ge : (b_cur[jb]'(by omega)).deg - 2 ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hY3 : Y_top ≤ 3 → sr + 3 ≤ M + b₁)
    (hfilt : 2 * (c_in.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_cur + s5ItemsDF c_in) :
    let c0 := c_in[0]'(by omega)
    let itj := b_cur[jb]'(by omega)
    let cj := c_in[jc]'(by omega)
    let op : S5Op := S5Op.pairC itj.deg cj.deg itj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (itj.deg - cj.deg), op :: c0.ops⟩
    ∃ (b_next c_next : List S5Item),
      b_next.length = M - 1 ∧ c_next.length = M - 1 ∧
      List.Pairwise s5LexItems b_next ∧
      (∀ it ∈ b_next, it.valid true) ∧ (∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg) ∧
      List.Pairwise s5LexItems c_next ∧
      (∀ it ∈ c_next, it.valid false) ∧ (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      (itj ::ₘ (b_next : Multiset S5Item)) = (b_cur : Multiset S5Item) ∧
      (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (itj.deg - 2)) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - (itj.deg - 2)) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - (itj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
      (Y_top ≤ 3 → (sr - (itj.deg - 2)) + 3 ≤ (M - 1) + b₁) ∧
      (sr + 3 ≤ M + b₁ → (sr - (itj.deg - 2)) + 3 ≤ (M - 1) + b₁) ∧
      2 * (c_next.filter (fun it : S5Item => it.deg < Y_top)).length ≤ s5ItemsDF b_next + s5ItemsDF c_next ∧
      (jb = jc → 3 ≤ (b_cur[0]'(by omega)).deg → 3 ≤ (c_in[0]'(by omega)).deg →
        sr ≤ s5DcapAll b_cur c_in → sr - (itj.deg - 2) ≤ s5DcapAll b_next c_next) := by
  intro c0 itj cj op c0'
  have hy2 : 2 ≤ cj.deg := (hc_all cj (List.getElem_mem _)).1
  have hx3 : 3 ≤ itj.deg := by dsimp only [itj, cj] at hy2 ⊢; omega
  have hc0'_val : c0'.valid false :=
    ⟨by dsimp only [c0', c0, itj, cj]; omega, rfl,
      ⟨hy2, hlt, (hb_all itj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
      (hc_all c0 (List.getElem_mem _)).2⟩
  rcases listPopAt_props b_cur (j := jb) (by omega) with ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt b_cur jb)
  rcases s5SortItems_props (listPopAt b_cur jb) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt b_cur jb)
  change b_next.length = _ at hbnl
  have hbn_eq : (itj ::ₘ (b_next : Multiset S5Item)) = (b_cur : Multiset S5Item) := by
    rw [hbnms]; simpa [← Multiset.cons_coe] using hbpms
  rcases list_set_pop_ms c_in (jh := 0) (jp := jc) (by omega) (by omega) (by omega) c0' with
    ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt (c_in.set 0 c0') jc)
  rcases s5SortItems_props (listPopAt (c_in.set 0 c0') jc) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt (c_in.set 0 c0') jc)
  change c_next.length = _ at hcnl
  have hcn_eq : (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) := by
    rw [hcnms]; exact hcpms
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (itj ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; exact hb_all it (Multiset.mem_coe.mp hm)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm
    rcases Multiset.mem_cons.mp hm with rfl | hcur
    · exact hc0'_val
    · exact hc_all it (Multiset.mem_coe.mp hcur)
  rcases hb_keep3 with ⟨kb, hkbM, hkb_ne, hkb3⟩
  have hbk_in : (b_cur[kb]'(by omega)) ∈ b_next := by
    have h1 : b_cur[kb]'(by omega) ∈ listPopAt b_cur jb := by
      dsimp only [listPopAt]
      by_cases hlt_k : kb < jb
      · apply List.mem_append_left
        exact List.mem_iff_getElem.mpr ⟨kb, by simp [hblen]; omega, by simp⟩
      · apply List.mem_append_right
        exact List.mem_iff_getElem.mpr ⟨kb - (jb + 1), by simp [hblen]; omega,
          by simp only [List.getElem_drop]; congr 1; omega⟩
    exact Multiset.mem_coe.mp (by rw [hbnms]; exact Multiset.mem_coe.mpr h1)
  have hc0'_in : c0' ∈ c_next := by
    have h1 : c0' ∈ listPopAt (c_in.set 0 c0') jc := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_self]⟩
    exact Multiset.mem_coe.mp (by rw [hcnms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).deg := fun hne => by
    have hge : (b_next.head hne).deg ≥ (b_cur[kb]'(by omega)).deg := by
      rcases s5e1_list_head_rel_of_pairwise hbnpw hne hbk_in with heq | hrel
      · rw [heq]
      · exact hrel
    omega
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    have hge : (c_next.head hne).deg ≥ c0'.deg := by
      rcases s5e1_list_head_rel_of_pairwise hcnpw hne hc0'_in with heq | hrel
      · rw [heq]
      · exact hrel
    dsimp only [c0', c0, itj, cj] at hge; omega
  have hb_dsum : (b_next.map S5Item.deg).sum + itj.deg = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [itj] at h1 ⊢; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + itj.deg = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
    dsimp only [c0, itj, cj] at h1 ⊢; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hc0'_dF : c0'.dF = 2 + itj.dF + cj.dF + c0.dF := by
    simp only [c0', op, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hc0'_ds : c0'.ds = (itj.deg - 2) + itj.ds + cj.ds + c0.ds := by
    simp only [c0', op, S5Item.ds, s5OpsDS, s5OpDS]
  have hsr_ge' : itj.deg - 2 ≤ sr := hsr_ge
  refine ⟨b_next, c_next, by omega, by omega, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd,
    hbn_eq, hcn_eq,
    by clear * - hb_dsum hsum1 hsr_ge' hx3 hM2; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS]; clear * - hds_b hds_c hc0'_ds hsr_ge'; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hc0'_dF hM2; omega,
    by clear * - hsrc hsr_ge' hx3 hM2; omega,
    fun h => by have := hY3 h; clear * - this hsr_ge' hx3 hM2; omega,
    fun h => by clear * - h hsr_ge' hx3 hM2; omega, ?_, ?_⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have hb'_eq : c0'.bExt = (itj.deg + itj.dbw) ::ₘ (itj.bExt + cj.bExt) + c0.bExt := by
      simp only [c0', op, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h3
    have h23 : (itj.bExt + cj.bExt + c0.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (itj.bExt + cj.bExt + c0.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {itj.deg + itj.dbw}) := by
      dsimp only [s5ItemsBExt] at *
      calc (itj.bExt + cj.bExt + c0.bExt) + ((b_next.map S5Item.bExt).sum + (c_next.map S5Item.bExt).sum)
          = (itj.bExt + (b_next.map S5Item.bExt).sum) + (cj.bExt + (c0.bExt + (c_next.map S5Item.bExt).sum)) := by abel
        _ = (b_cur.map S5Item.bExt).sum + (({itj.deg + itj.dbw} + (itj.bExt + cj.bExt) + c0.bExt) +
            (c_in.map S5Item.bExt).sum) := by rw [h2, h3]
        _ = (itj.bExt + cj.bExt + c0.bExt) + ((b_cur.map S5Item.bExt).sum + (c_in.map S5Item.bExt).sum +
            {itj.deg + itj.dbw}) := by abel
    have h23' := add_left_cancel h23
    have h1' : s5ItemsWMs b_next + {itj.deg + itj.dbw} = s5ItemsWMs b_cur := by
      dsimp only [s5ItemsWMs]; rw [add_comm, Multiset.singleton_add]; exact h1
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {itj.deg + itj.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {itj.deg + itj.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
      simp only [c0', op, S5Item.dbc, s5OpsDBC, s5OpDBC]; dsimp only [c0, itj, cj]; omega
    rw [h0eq] at h1
    have h1' : s5ItemsCMs c_next + {cj.deg + cj.dbc} = s5ItemsCMs c_in := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      have h1c := (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
      dsimp only [s5ItemsCMs]; rw [add_comm, Multiset.singleton_add]; exact h1c
    have hc'_eq : c0'.cExt = (cj.deg + cj.dbc) ::ₘ (itj.cExt + cj.cExt) + c0.cExt := by
      simp only [c0', op, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt]
    rw [hc'_eq, ← Multiset.singleton_add] at h3
    have h23 : (itj.cExt + cj.cExt + c0.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (itj.cExt + cj.cExt + c0.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by
      dsimp only [s5ItemsCExt] at *
      calc (itj.cExt + cj.cExt + c0.cExt) + ((b_next.map S5Item.cExt).sum + (c_next.map S5Item.cExt).sum)
          = (itj.cExt + (b_next.map S5Item.cExt).sum) + (cj.cExt + (c0.cExt + (c_next.map S5Item.cExt).sum)) := by abel
        _ = (b_cur.map S5Item.cExt).sum + (({cj.deg + cj.dbc} + (itj.cExt + cj.cExt) + c0.cExt) +
            (c_in.map S5Item.cExt).sum) := by rw [h2, h3]
        _ = (itj.cExt + cj.cExt + c0.cExt) + ((b_cur.map S5Item.cExt).sum + (c_in.map S5Item.cExt).sum +
            {cj.deg + cj.dbc}) := by abel
    have h23' := add_left_cancel h23
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {cj.deg + cj.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']
  · have hcf : (c_next.filter (fun it => it.deg < Y_top)).length ≤
        (c_in.filter (fun it => it.deg < Y_top)).length + 1 := by
      have h1 := congrArg (fun m => (m.filter (fun it : S5Item => decide (it.deg < Y_top))).card) hcn_eq
      simp only [Multiset.filter_cons, Multiset.filter_coe] at h1
      split_ifs at h1 <;> simp at h1 <;> omega
    dsimp only [s5ItemsDF] at hfilt ⊢; clear * - hcf hfilt hdF_b hdF_c hc0'_dF; omega
  · intro heqj hb0_3 hc0_3 hall
    subst heqj
    have hset_b : b_cur.set 0 (b_cur[0]'(by omega)) = b_cur := List.set_getElem_self (by omega)
    have hbn0 : 3 ≤ (b_next[0]'(by omega)).deg := by
      have hne : b_next ≠ [] := by intro h; rw [h] at hbnl; simp at hbnl; omega
      simpa [List.head_eq_getElem hne] using hbn_hd hne
    have hcn0 : 3 ≤ (c_next[0]'(by omega)).deg := by
      have hne : c_next ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
      simpa [List.head_eq_getElem hne] using hcn_hd hne
    have hstep := s5DcapAll_pop_step (delta := itj.deg - 2) b_cur c_in (b_cur[0]'(by omega)) c0' hM2 hblen hclen hb0_3 hc0_3
      hjc1 hjcM (by simpa [b_next, hset_b] using hbn0) (by simpa [c_next] using hcn0) hall
      (by dsimp only [c0', c0, itj, cj] at hy2 ⊢; clear * - hlt he hy2; omega)
    simpa [b_next, c_next, hset_b] using hstep


private lemma s5DcapAll_le_of_deg_le {M : ℕ} (bn cn b_cur c_in : List S5Item)
    (hM2 : 2 ≤ M) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_le : ∀ i (hi : i < M - 1), (bn[i]'(by omega)).deg ≤ (b_cur[i]'(by omega)).deg)
    (hc_le : ∀ i (hi : i < M - 1), (cn[i]'(by omega)).deg ≤ (c_in[i]'(by omega)).deg) :
    s5DcapAll bn cn ≤ s5DcapAll b_cur c_in := by
  have hhd_bn : bn.headD ⟨3, []⟩ = bn[0]'(by omega) := by cases bn with | nil => simp at hbnl; omega | cons _ _ => rfl
  have hhd_cn : cn.headD ⟨3, []⟩ = cn[0]'(by omega) := by cases cn with | nil => simp at hcnl; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have h0 : min ((bn[0]'(by omega)).deg - 3) ((cn[0]'(by omega)).deg - 3) ≤
      min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) := by
    have h1 := hb_le 0 (by omega); have h2 := hc_le 0 (by omega); omega
  have hzip_le : ∀ (A B C D : List S5Item) (_ : A.length = B.length) (_ : A.length ≤ C.length) (_ : C.length = D.length),
      (∀ i (hi : i < A.length), (A[i]'hi).deg ≤ (C[i]'(by omega)).deg ∧ (B[i]'(by omega)).deg ≤ (D[i]'(by omega)).deg) →
      ((A.zip B).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum ≤
        ((C.zip D).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum := by
    intro A; induction A with
    | nil => intro _ _ _ _ _ _ _; simp
    | cons a ra ih =>
      intro B C D hAB hAC hCD hle
      cases B with | nil => simp at hAB | cons b rb =>
        cases C with | nil => simp at hAC | cons c rc =>
          cases D with | nil => simp at hCD | cons d rd =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
            have h0' := hle 0 (by simp)
            have hr' := ih rb rc rd (by simp at hAB; omega) (by simp at hAC; omega) (by simp at hCD; omega)
              (fun i hi => by
                have h := hle (i + 1) (by simp; omega)
                exact ⟨by simpa only [List.getElem_cons_succ] using h.1,
                       by simpa only [List.getElem_cons_succ] using h.2⟩)
            simp only [List.getElem_cons_zero] at h0'; omega
  have hint : s5DcapInt bn cn ≤ s5DcapInt b_cur c_in := by
    dsimp only [s5DcapInt]
    exact hzip_le bn.tail cn.tail b_cur.tail c_in.tail (by simp [hbnl, hcnl]) (by simp [hbnl, hblen])
      (by simp [hblen, hclen]) (fun i hi => by
        simp only [List.length_tail, hbnl] at hi; simp only [List.getElem_tail]
        exact ⟨hb_le (i + 1) (by omega), hc_le (i + 1) (by omega)⟩)
  simp only [s5DcapAll, hhd_bn, hhd_cn, hhd_b, hhd_c]; omega


private lemma s5e1_getElem_mem_tail {α : Type*} (L : List α) {i : ℕ} (hi : i + 1 < L.length) :
    L[i + 1]'hi ∈ L.tail := by
  cases L with | nil => simp at hi | cons a r => exact List.getElem_mem _


private lemma s5e1_len3_deg_sum (L : List S5Item) (hL : L.length = 3) :
    (L.map S5Item.deg).sum = (L[0]'(by omega)).deg + (L[1]'(by omega)).deg + (L[2]'(by omega)).deg := by
  rcases List.length_eq_three.mp hL with ⟨a, b, c, rfl⟩; simp [add_assoc]


private lemma s5e1_len3_zip_min (B C : List S5Item) (hB : B.length = 3) (hC : C.length = 3) :
    (((B.map (fun it => it.deg - 2)).zip (C.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
    min ((B[0]'(by omega)).deg - 2) ((C[0]'(by omega)).deg - 2) +
    min ((B[1]'(by omega)).deg - 2) ((C[1]'(by omega)).deg - 2) +
    min ((B[2]'(by omega)).deg - 2) ((C[2]'(by omega)).deg - 2) := by
  rcases List.length_eq_three.mp hB with ⟨a1, a2, a3, rfl⟩
  rcases List.length_eq_three.mp hC with ⟨c1, c2, c3, rfl⟩
  simp [add_assoc]


private lemma s5e1_filter_ge4_ge2 (L : List S5Item) (hL : 2 ≤ L.length)
    (h0 : 4 ≤ (L[0]'(by omega)).deg) (h1 : 4 ≤ (L[1]'(by omega)).deg) :
    2 ≤ (L.filter (fun it => decide (4 ≤ it.deg))).length := by
  rcases L with _ | ⟨a, _ | ⟨b, r⟩⟩
  · simp at hL
  · simp at hL
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
    simp [h0, h1]


private lemma s5e1_filter_ge4_le1 (L : List S5Item) (htl : ∀ z ∈ L.tail, z.deg ≤ 3) :
    (L.filter (fun it => decide (4 ≤ it.deg))).length ≤ 1 := by
  cases L with
  | nil => simp
  | cons a r =>
    have hr0 : (r.filter (fun it => decide (4 ≤ it.deg))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro x hx; have := htl x hx; simp; omega
    simp only [List.filter_cons]; split_ifs <;> simp [hr0]


private lemma s5_b4_list_exists_two_min_by {α : Type*} (L : List α) (h3 : 3 ≤ L.length) (f : α → ℕ) :
    ∃ (jh jp jt : ℕ) (hjh : jh < L.length) (hjp : jp < L.length) (hjt : jt < L.length),
      jh ≠ jp ∧ jh ≠ jt ∧ jp ≠ jt ∧
      f (L[jh]'hjh) ≤ f (L[jp]'hjp) ∧ f (L[jp]'hjp) ≤ f (L[jt]'hjt) ∧
      ∀ k (hk : k < L.length), k ≠ jh → k ≠ jp → f (L[jp]'hjp) ≤ f (L[k]'hk) := by
  have hmin_fin : ∀ (S : List (Fin L.length)), S ≠ [] →
      ∃ m ∈ S, ∀ x ∈ S, f (L[m.val]'m.isLt) ≤ f (L[x.val]'x.isLt) := by
    intro S; induction S with
    | nil => intro h; exact (h rfl).elim
    | cons a r ih =>
      intro _
      cases r with
      | nil => exact ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_rfl⟩
      | cons b t =>
        rcases ih (by simp) with ⟨m, hm, hle⟩
        by_cases h : f (L[a.val]'a.isLt) ≤ f (L[m.val]'m.isLt)
        · exact ⟨a, by simp, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr; exact le_rfl; exact le_trans h (hle x hr)⟩
        · exact ⟨m, List.mem_cons_of_mem _ hm, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hr; omega; exact hle x hr⟩
  have hne0 : (List.finRange L.length) ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_finRange, List.length_nil] at this; omega
  rcases hmin_fin (List.finRange L.length) hne0 with ⟨u1, _, hu1_min⟩
  let S1 := (List.finRange L.length).filter (fun x => decide (x ≠ u1))
  have hne1 : S1 ≠ [] := by
    intro h
    have hmem : ∀ x : Fin L.length, x = u1 := fun x => by
      by_contra hne; have : x ∈ S1 := List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hne]⟩
      rw [h] at this; simp at this
    have h01 : (⟨0, by omega⟩ : Fin L.length) = ⟨1, by omega⟩ := (hmem _).trans (hmem _).symm
    have := congrArg Fin.val h01; simp at this
  rcases hmin_fin S1 hne1 with ⟨u2, hu2_in, hu2_min⟩
  have hne12 : u1.val ≠ u2.val := fun he => by
    have h := (List.mem_filter.mp hu2_in).2; simp [Fin.ext he] at h
  have hex3 : ∃ u3 : Fin L.length, u3 ≠ u1 ∧ u3 ≠ u2 := by
    by_contra hno; push Not at hno
    have h0 := hno ⟨0, by omega⟩; have h1 := hno ⟨1, by omega⟩; have h2 := hno ⟨2, by omega⟩
    have hv0 : u1.val = 0 ∨ u2.val = 0 := by by_cases h : (⟨0, by omega⟩ : Fin L.length) = u1; left; exact (congrArg Fin.val h).symm; right; exact (congrArg Fin.val (h0 h)).symm
    have hv1 : u1.val = 1 ∨ u2.val = 1 := by by_cases h : (⟨1, by omega⟩ : Fin L.length) = u1; left; exact (congrArg Fin.val h).symm; right; exact (congrArg Fin.val (h1 h)).symm
    have hv2 : u1.val = 2 ∨ u2.val = 2 := by by_cases h : (⟨2, by omega⟩ : Fin L.length) = u1; left; exact (congrArg Fin.val h).symm; right; exact (congrArg Fin.val (h2 h)).symm
    omega
  rcases hex3 with ⟨u3, hne31, hne32⟩
  have hu3_in : u3 ∈ S1 := List.mem_filter.mpr ⟨List.mem_finRange u3, by simp [hne31]⟩
  exact ⟨u1.val, u2.val, u3.val, u1.isLt, u2.isLt, u3.isLt, hne12,
    fun h => hne31 (Fin.ext h.symm), fun h => hne32 (Fin.ext h.symm),
    hu1_min u2 (List.mem_finRange u2), hu2_min u3 hu3_in,
    fun k hk h1 _ => hu2_min ⟨k, hk⟩ (List.mem_filter.mpr ⟨List.mem_finRange _, by simp [Fin.ext_iff, h1]⟩)⟩


private def stage1Step (acc : List (ℕ × ℕ) × ℕ × ℕ) (y : ℕ) : List (ℕ × ℕ) × ℕ × ℕ :=
  if acc.2.2 > 0 then (acc.1, acc.2.1, acc.2.2 + 1)
  else if acc.2.1 = 0 then (acc.1, 0, 1)
  else match acc.1 with
    | u :: v :: tl =>
      if u.1 = 3 ∨ (u.1 = 4 ∧ v.1 ≤ 3 ∧ 0 < u.2 ∧ (v :: tl).all (fun z => decide (z.1 = 3 → z.2 ≤ u.2))) then
        (acc.1, acc.2.1, 1)
      else
        let mk := if (5 ≤ u.1 ∧ v.1 < u.1) ∨ v.1 = 2 then u.1 - 4 else u.1 - 3
        let k := min acc.2.1 (min (y - 1) mk)
        let nw := (u.1 - (k + 1), u.2 + (y - k))
        let pr := fun z : ℕ × ℕ => decide (z.1 > nw.1 ∨ (z.1 = nw.1 ∧ z.2 < nw.2))
        ((v :: tl).takeWhile pr ++ nw :: (v :: tl).dropWhile pr, acc.2.1 - k, 0)
    | _ => (acc.1, acc.2.1, 1)


private lemma stage1Step_foldl_stopped (L : List ℕ) (b : List (ℕ × ℕ)) (sr r : ℕ) (hr : 0 < r) :
    L.foldl stage1Step (b, sr, r) = (b, sr, r + L.length) := by
  induction L generalizing r with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, stage1Step, show r > 0 by omega, if_pos, List.length_cons]
    rw [ih (r + 1) (by omega)]; congr 1; congr 1; omega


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


private lemma s5_attach_first_loop_sim :
    ∀ (n : ℕ) {M c₁ Y_top c_in_sum : ℕ}
      (b_cur : List (ℕ × List (ℕ × ℕ))) (co : List ℕ) (b₁ sr : ℕ),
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
      ((∀ it ∈ b_cur, ∀ p ∈ it.2, p.1 - p.2 = 1) →
        ∀ z ∈ b_cur, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) →
      ∃ (b_fin : List (ℕ × List (ℕ × ℕ))) (co_fin : List ℕ) (b₁_fin sr_fin : ℕ),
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
        ((∀ it ∈ b_fin, ∀ p ∈ it.2, p.1 - p.2 = 1) →
          ∀ z ∈ b_fin, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_fin, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1) ∧
        co_fin.length ≤ co.length ∧
        (1 ≤ b₁ → 1 ≤ b₁_fin) ∧
        (co_fin = [] ∨ sr_fin = 0 ∨
          ∀ hne : b_fin ≠ [],
            (b_fin.head hne).1 = 3 ∨
            ((b_fin.head hne).1 = 4 ∧ (∀ z ∈ b_fin.tail, z.1 ≤ 3) ∧
              0 < attDF (b_fin.head hne).2 ∧
              (∀ z ∈ b_fin.tail, z.1 = 3 → attDF z.2 ≤ attDF (b_fin.head hne).2))) ∧
        co.foldl stage1Step (b_cur.map (fun r => (r.1, attDF r.2)), sr, 0) =
          (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length) := by
  intro n; induction n with
  | zero =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr hlen _ _ hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hb_d2
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    exact ⟨b_cur, [], b₁, sr, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, hb_d2, le_rfl, id, Or.inl rfl, rfl⟩
  | succ n ih =>
    intro M c₁ Y_top c_in_sum b_cur co b₁ sr hlen hM3 hc1 hb_len hbpw hb_all hb0 hcopw hco_bd
      hcin hsum1 hsum2 hinv hsrc hY3 hatt_inv hdeg2_inv hb_d2
    cases co with
    | nil => simp at hlen
    | cons y co_tl =>
      by_cases hsr0 : sr = 0
      · subst hsr0
        have hfold : (y :: co_tl).foldl stage1Step (b_cur.map (fun r => (r.1, attDF r.2)), 0, 0) =
            (b_cur.map (fun r => (r.1, attDF r.2)), 0, (y :: co_tl).length) := by
          simp only [List.foldl_cons, stage1Step, Nat.not_lt_zero, ite_false, ite_true]
          rw [stage1Step_foldl_stopped co_tl _ 0 1 (Nat.zero_lt_one)]; simp [Nat.add_comm]
        exact ⟨b_cur, y :: co_tl, b₁, 0, hb_len, hbpw, hb_all, hb0, hcopw, hco_bd,
          hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv, hdeg2_inv, hb_d2, le_rfl, id,
          Or.inr (Or.inl rfl), hfold⟩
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
              have hfold : (y :: co_tl).foldl stage1Step (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0) =
                  (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, (y :: co_tl).length) := by
                simp only [List.foldl_cons, stage1Step, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_pos (by simpa only [List.map_cons] using hstop_b)]
                rw [stage1Step_foldl_stopped co_tl _ sr 1 (Nat.zero_lt_one)]
                simp [Nat.add_comm]
              refine ⟨it0 :: it1 :: b_tl2, y :: co_tl, b₁, sr, hb_len, hbpw, hb_all, hb0,
                hcopw, hco_bd, hsum1, hsum2, rfl, rfl, rfl, rfl, hinv, hsrc, hY3, hatt_inv,
                hdeg2_inv, hb_d2, le_rfl, id, Or.inr (Or.inr fun _ => ?_), hfold⟩
              rcases hstop34 with h3 | ⟨h4, h13, hpos, hdom⟩
              · exact Or.inl h3
              · refine Or.inr ⟨h4, fun z hz => ?_, hpos, hdom⟩
                rcases List.mem_cons.mp hz with rfl | hzr
                · exact h13
                · have := ((List.pairwise_cons.mp (List.pairwise_cons.mp hbpw).2).1 z hzr)
                  dsimp only [s5LexStage1] at this; omega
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
                (hinv (by simp)) (by clear * - hsr0; omega) with ⟨hit1_eq2_sr, hmk_pos, hk1, hneed_b1, hlt_b1⟩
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
              have hbn_all : ∀ it ∈ b_next, 2 ≤ it.1 ∧ attValid it.2 := fun it hit => by
                have hm : it ∈ (b_next : Multiset _) := Multiset.mem_coe.mpr hit
                rw [hbn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | htl
                · exact ⟨hit0'_ge2, hit0'_att⟩
                · exact hb_all it (by simp [Multiset.mem_coe.mp htl])
              have hbn_head : ∀ hne : b_next ≠ [], 3 ≤ (b_next.head hne).1 := fun hne => by
                have hmem1 : it1 ∈ b_next := Multiset.mem_coe.mp (by rw [hbn_ms]; simp)
                have hmem0 : it0' ∈ b_next := Multiset.mem_coe.mp (by rw [hbn_ms]; simp)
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
              have hb_d2' : (∀ it ∈ b_next, ∀ p ∈ it.2, p.1 - p.2 = 1) →
                  ∀ z ∈ b_next, z.1 = 2 → attDF z.2 = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.1 ∧ attDF z.2 ≤ attDF w.2 + 1 := by
                have hmem_bn : ∀ z, z ∈ b_next ↔ z = it0' ∨ z ∈ it1 :: b_tl2 := fun z => by
                  rw [← Multiset.mem_coe, hbn_ms, Multiset.mem_cons, Multiset.mem_coe]
                have hdf0' : attDF it0'.2 = (y - k) + attDF it0.2 := by simp [it0', attDF]
                have hdom_drop : it0'.1 = 2 → ∃ w ∈ it1 :: b_tl2, 3 ≤ w.1 ∧ attDF it0.2 ≤ attDF w.2 := fun h2 => by
                  have hmk3 : ¬ ((5 ≤ it0.1 ∧ it1.1 < it0.1) ∨ it1.1 = 2) := by
                    intro hc; dsimp only [max_k] at hkmk; rw [if_pos hc] at hkmk; dsimp only [it0'] at h2; clear * - hkmk h2 h0_ge4; omega
                  by_cases heq : it1.1 = it0.1
                  · have hlex := (List.pairwise_cons.mp hbpw).1 it1 (by simp)
                    exact ⟨it1, by simp, by clear * - heq h0_ge4; omega, by dsimp only [s5LexStage1] at hlex; clear * - hlex heq; omega⟩
                  · have h04 : it0.1 = 4 ∧ it1.1 ≤ 3 := by
                      have := h0_dom it1 (by simp); clear * - hmk3 h0_ge4 heq this; omega
                    have h1_ge3 : 3 ≤ it1.1 := by
                      by_contra hlt; have := (hb_all it1 (by simp)).1; exact hmk3 (Or.inr (by clear * - hlt this; omega))
                    by_cases h0z : attDF it0.2 = 0
                    · exact ⟨it1, by simp, h1_ge3, by clear * - h0z; omega⟩
                    · have hex : ∃ w ∈ it1 :: b_tl2, w.1 = 3 ∧ attDF it0.2 < attDF w.2 := by
                        by_contra hno; push Not at hno; exact hstop34 (Or.inr ⟨h04.1, h04.2, by clear * - h0z; omega, hno⟩)
                      rcases hex with ⟨w, hw_in, hw3, hwgt⟩
                      exact ⟨w, hw_in, by clear * - hw3; omega, by clear * - hwgt; omega⟩
                intro h1 z hz hz2
                have hit0'_1 := h1 it0' ((hmem_bn _).mpr (Or.inl rfl))
                have hyk1 : y - k = 1 := hit0'_1 (y, k) (by simp [it0'])
                have h1_prev : ∀ it ∈ it0 :: it1 :: b_tl2, ∀ p ∈ it.2, p.1 - p.2 = 1 := fun it hit p hp => by
                  rcases List.mem_cons.mp hit with rfl | htl
                  · exact hit0'_1 p (List.mem_cons_of_mem _ hp)
                  · exact h1 it ((hmem_bn _).mpr (Or.inr htl)) p hp
                rcases (hmem_bn z).mp hz with rfl | hz_tl
                · rcases hdom_drop hz2 with ⟨w, hw_in, hw3, hwle⟩
                  exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hw_in), hw3, by clear * - hdf0' hyk1 hwle; omega⟩
                · rcases hb_d2 h1_prev z (List.mem_cons_of_mem _ hz_tl) hz2 with h0 | ⟨w, hw_in, hw3, hwle⟩
                  · exact Or.inl h0
                  · rcases List.mem_cons.mp hw_in with rfl | hwtl
                    · by_cases h0'3 : 3 ≤ it0'.1
                      · exact Or.inr ⟨it0', (hmem_bn _).mpr (Or.inl rfl), h0'3, by clear * - hwle hdf0'; omega⟩
                      · have h0'2 : it0'.1 = 2 := by clear * - hit0'_ge2 h0'3; omega
                        rcases hdom_drop h0'2 with ⟨u, hu_in, hu3, hule⟩
                        exact Or.inr ⟨u, (hmem_bn u).mpr (Or.inr hu_in), hu3, by clear * - hwle hule; omega⟩
                    · exact Or.inr ⟨w, (hmem_bn w).mpr (Or.inr hwtl), hw3, hwle⟩
              rcases ih b_next co_tl (b₁ - (y - 1 - k)) (sr - k) (by simp at hlen; omega)
                hM3 hc1 (by simp at hb_len hbn_len; omega) hbn_pw hbn_all hbn_head
                (List.pairwise_cons.mp hcopw).2 hco_tl_bd hcin hsum1' hsum2' hinv'
                hsrc' hY3' hatt_inv' hdeg2_inv' hb_d2' with
                ⟨b_fin, co_fin, b₁_fin, sr_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                 hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2, hf_bd2,
                 hf_cl, hf_b1pos, hf_term, hf_fold⟩
              rcases s5_attach_first_step_ms it0 (it1 :: b_tl2) y k co_tl b_next
                  (by dsimp only [it0'] at hit0'_ge2; omega) hbn_ms with
                ⟨hms_b, hms_b1, hms_s, hms_c⟩
              have hstep_eq : stage1Step (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0) y =
                  (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0) := by
                have h_att : attDF it0'.2 = attDF it0.2 + (y - k) := by
                  simp only [it0', attDF, List.map_cons, List.sum_cons]; omega
                have hins := s5InsertDesc_map_eq_takeWhile_dropWhile it0' (it1 :: b_tl2)
                simp only [stage1Step, Nat.not_lt_zero, ite_false, hsr0, List.map_cons]
                rw [if_neg (by simpa only [List.map_cons] using hstop_nb)]
                change (((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).takeWhile _ ++
                    (it0.1 - (k + 1), attDF it0.2 + (y - k)) :: ((it1 :: b_tl2).map (fun r => (r.1, attDF r.2))).dropWhile _,
                  sr - k, 0) = (b_next.map (fun r => (r.1, attDF r.2)), sr - k, 0)
                congr 1; dsimp only [b_next]; rw [hins, ← h_att]
              have hfold : (y :: co_tl).foldl stage1Step (((it0 :: it1 :: b_tl2).map (fun r => (r.1, attDF r.2))), sr, 0) =
                  (b_fin.map (fun r => (r.1, attDF r.2)), sr_fin, co_fin.length) := by
                rw [List.foldl_cons, hstep_eq]; exact hf_fold
              exact ⟨b_fin, co_fin, b₁_fin, sr_fin, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
                hf_s1, hf_s2, hf_b.trans hms_b,
                by clear * - hf_b1 hms_b1 hneed_b1; omega,
                by clear * - hf_s hms_s hksr; omega,
                hf_c.trans hms_c, hf_inv, hf_src, hf_Y3, hf_att, hf_d2, hf_bd2,
                le_trans hf_cl (Nat.le_succ _), fun hb1 => hf_b1pos (Nat.sub_pos_of_lt (hlt_b1 hb1)), hf_term, hfold⟩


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


private lemma s5_b4_looped12_step_sim {c₁ b₁ sr : ℕ} (b_cur c_in : List S5Item) (co_tl : List ℕ)
    (hM3 : 3 ≤ b_cur.length) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hclen : c_in.length = b_cur.length)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hb_all : ∀ it ∈ b_cur, it.valid true)
    (hb0 : ∀ hne : b_cur ≠ [], (b_cur.head hne).deg = 3 ∨ (b_cur.head hne).deg = 4)
    (hb_tl3 : ∀ z ∈ b_cur.tail, z.deg ≤ 3)
    (hb0_dom : ∀ hne : b_cur ≠ [], ∀ z ∈ b_cur.tail, z.deg = 3 → z.dF ≤ (b_cur.head hne).dF)
    (hcpw_lex : List.Pairwise s5LexItems c_in) (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc0 : ∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg)
    (hc_nu3 : 1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1)
    (hco_bd : ∀ y ∈ (2 :: co_tl), 2 ≤ y ∧ ∀ z ∈ c_in, y ≤ z.deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * b_cur.length + 1) + sr + (co_tl.length + 1) + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + (2 + co_tl.sum) + c₁)
    (hgt : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 < sr) :
    ∃ (b_next c_next : List S5Item),
      3 ≤ b_next.length ∧ b_next.length = b_cur.length - 1 ∧ c_next.length = b_next.length ∧
      List.Pairwise s5LexItems b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
      (∀ hne : b_next ≠ [], (b_next.head hne).deg = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).deg ∧
        (b_next.head hne).dF = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).dF) ∧
      (∀ z ∈ b_next.tail, z.deg ≤ 3) ∧
      (∀ hne : b_next ≠ [], ∀ z ∈ b_next.tail, z.deg = 3 → z.dF ≤ (b_next.head hne).dF) ∧
      List.Pairwise s5LexItems c_next ∧ (∀ it ∈ c_next, it.valid false ∧ it.ops = []) ∧
      (∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg) ∧
      1 ≤ (c_next.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_next.headD ⟨3, []⟩).deg - 3) 1 ∧
      (∀ it ∈ c_next, it ∈ c_in) ∧
      c_in = c_next ++ [⟨2, []⟩] ∧
      (b_next.map S5Item.deg).sum = (2 * b_next.length + 1) + (sr - 1) + co_tl.length + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + co_tl.sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next = s5ItemsWMs b_cur + s5ItemsBExt b_cur ∧
      s5ItemsCMs c_next + (co_tl : Multiset ℕ) + s5ItemsCExt b_next =
        s5ItemsCMs c_in + ((2 :: co_tl : List ℕ) : Multiset ℕ) + s5ItemsCExt b_cur ∧
      (sr - 1) + s5ItemsDS b_next = sr + s5ItemsDS b_cur ∧
      s5ItemsDF b_next = s5ItemsDF b_cur + 3 ∧
      (∀ it ∈ b_next, 3 ≤ it.deg → it ∈ b_cur) ∧
      (∀ it ∈ b_next, it.deg = 2 →
        it ∈ b_cur ∨
          ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
            3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b_next + 6 ∧
            (∀ z ∈ b_next, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
            (∀ op ∈ ops_rest, ∃ u ∈ b_cur, 3 ≤ u.deg ∧ op ∈ u.ops) ∧
            s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧
            (∀ hne : b_next ≠ [], s5OpsDF ops_rest ≤ (b_next.head hne).dF)) ∧
      (∃ it_h it_p : S5Item, it_h.deg = 3 ∧ it_p.deg = 3 ∧ it_h.dF ≤ it_p.dF ∧
        (∀ z ∈ b_next, z.deg = 3 → it_p.dF ≤ z.dF) ∧
        (it_p ::ₘ it_h ::ₘ (b_next : Multiset S5Item)) =
          (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item))) := by
  let M := b_cur.length
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun h => by dsimp only [s5LexItems] at h; omega)
  have hsr2 : 2 ≤ sr := by clear * - hgt hc_nu3; omega
  have hb_ne : b_cur ≠ [] := by intro h; rw [h] at hM3; simp at hM3
  have hb_cons : b_cur = b_cur.head hb_ne :: b_cur.tail := (List.cons_head_tail hb_ne).symm
  have ha3_tail : (b_cur.tail.filter (fun it => it.deg == 3)).length =
      sr + (co_tl.length + 1) + c₁ + (if (b_cur.head hb_ne).deg = 3 then 1 else 0) - 1 := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 3) →
        (L.map S5Item.deg).sum = 2 * L.length + (L.filter (fun it => it.deg == 3)).length := by
      intro L; induction L with | nil => intro _; simp | cons u us ihu =>
        intro hL; have hu := hL u (by simp); have hr := ihu (fun z hz => hL z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        by_cases hu3 : u.deg = 3 <;> simp [hu3] <;> omega
    have h1 := haux b_cur.tail (fun it hit => ⟨(hb_all it (by rw [hb_cons]; exact List.mem_cons_of_mem _ hit)).1, hb_tl3 it hit⟩)
    have hsp : (b_cur.map S5Item.deg).sum = (b_cur.head hb_ne).deg + (b_cur.tail.map S5Item.deg).sum := by
      have := congrArg (fun L => (L.map S5Item.deg).sum) hb_cons; simpa only [List.map_cons, List.sum_cons] using this
    have htl_len : b_cur.tail.length = b_cur.length - 1 := by simp
    rcases hb0 hb_ne with h3 | h4
    · rw [h3] at hsp ⊢; simp only [ite_true]; clear * - h1 hsp htl_len hsum1 hM3; omega
    · rw [h4] at hsp ⊢; simp only [show ¬ (4 = 3) by decide, ite_false]; clear * - h1 hsp htl_len hsum1 hM3; omega
  let a3t := (b_cur.tail.filter (fun it => it.deg == 3)).length
  have ha3t_ge3 : 3 ≤ a3t := by
    have h034 := hb0 hb_ne; dsimp only [a3t]; clear * - ha3_tail hsr2 hc1 h034; split_ifs at ha3_tail <;> omega
  have ha3t_le : a3t ≤ M - 1 := by
    have := List.length_filter_le (fun it : S5Item => it.deg == 3) b_cur.tail; simpa [a3t, M] using this
  have hM4 : 4 ≤ M := by omega
  have hc_ne : c_in ≠ [] := by intro h; rw [h] at hclen; simp at hclen; omega
  have hc_last2 : (c_in.getLast hc_ne).deg = 2 := by
    have hlast_ge2 : 2 ≤ (c_in.getLast hc_ne).deg := (hc_all _ (List.getLast_mem hc_ne)).1.1
    by_contra hne2
    have hlast3 : 3 ≤ (c_in.getLast hc_ne).deg := by omega
    have hall3 : ∀ z ∈ c_in.tail, 3 ≤ z.deg := fun z hz => by
      rcases List.mem_iff_getElem.mp (List.mem_of_mem_tail hz) with ⟨i, hi, rfl⟩
      rw [List.getLast_eq_getElem hc_ne] at hlast3
      by_cases hil : i = c_in.length - 1; subst hil; exact hlast3
      exact le_trans hlast3 (list_pairwise_ge_getElem hcpw (i := i) (j := c_in.length - 1) (by omega) (by omega))
    have hcg : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = M - 1 := by
      rw [List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz]), List.length_tail, hclen]
    have h034 := hb0 hb_ne; clear * - ha3_tail ha3t_le hcg hgt h034 hc1; dsimp only [a3t] at ha3t_le; split_ifs at ha3_tail <;> omega
  have hc_last_eq : c_in.getLast hc_ne = ⟨2, []⟩ := by
    have ho := (hc_all _ (List.getLast_mem hc_ne)).2
    cases hgl : c_in.getLast hc_ne with | mk d ops => simp [hgl] at hc_last2 ho; subst hc_last2; subst ho; rfl
  have hbt_deg3 : ∀ i (hi : i < a3t), (b_cur.tail[i]'(by simp; omega)).deg = 3 := fun i hi => by
    by_contra hne3
    have hi_tl : i < b_cur.tail.length := by simp; omega
    have hi2 : (b_cur.tail[i]'hi_tl).deg = 2 := by
      have h1 := (hb_all _ (by rw [hb_cons]; exact List.mem_cons_of_mem _ (List.getElem_mem hi_tl))).1
      have h2 := hb_tl3 _ (List.getElem_mem hi_tl); omega
    have hbpw_tl : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur.tail := by
      rw [hb_cons] at hbpw; exact (List.pairwise_cons.mp hbpw).2
    have hdrop2 : ∀ z ∈ b_cur.tail.drop i, z.deg = 2 := fun z hz => by
      rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop]
      have hge2 := (hb_all _ (by rw [hb_cons]; exact List.mem_cons_of_mem _ (List.getElem_mem (n := i + j) (by simp [List.length_tail] at hj ⊢; omega)))).1
      by_cases hj0 : j = 0; subst hj0; simpa using hi2
      have := list_pairwise_ge_getElem hbpw_tl (i := i) (j := i + j) (by omega) (by simp only [List.length_drop, List.length_tail] at hj ⊢; omega); omega
    have hflt_eq : b_cur.tail.filter (fun it => it.deg == 3) = (b_cur.tail.take i).filter (fun it => it.deg == 3) := by
      have hflt_drop : (b_cur.tail.drop i).filter (fun it => it.deg == 3) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz => by simp [hdrop2 z hz])
      conv_lhs => rw [← List.take_append_drop i b_cur.tail]
      rw [List.filter_append, hflt_drop, List.append_nil]
    have hle_i : a3t ≤ i := by
      dsimp only [a3t]; rw [hflt_eq]; exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
    omega
  let mid3 := b_cur.tail.take a3t
  have hmid_len : mid3.length = a3t := by simp [mid3]; omega
  rcases s5_b4_list_exists_two_min_by mid3 (by omega) S5Item.dF with
    ⟨jh0, jp0, jt0, hjh0, hjp0, hjt0, hne_hp, hne_ht, hne_pt, hle_hp, hle_pt, hmin_p⟩
  let jh := jh0 + 1; let jp := jp0 + 1; let jt := jt0 + 1
  have hmid_get : ∀ i (hi : i < a3t), mid3[i]'(by omega) = b_cur[i + 1]'(by omega) := fun i hi => by
    simp [mid3, List.getElem_take, List.getElem_tail]
  have hjh_deg : (b_cur[jh]'(by omega)).deg = 3 := by simpa [List.getElem_tail, jh] using hbt_deg3 jh0 (by omega)
  have hjp_deg : (b_cur[jp]'(by omega)).deg = 3 := by simpa [List.getElem_tail, jp] using hbt_deg3 jp0 (by omega)
  let it_host := b_cur[jh]'(by omega); let it_pop := b_cur[jp]'(by omega); let it_third := b_cur[jt]'(by omega)
  have hdF_hp : it_host.dF ≤ it_pop.dF := by simpa [it_host, it_pop, jh, jp, hmid_get jh0 (by omega), hmid_get jp0 (by omega)] using hle_hp
  have hdF_pt : it_pop.dF ≤ it_third.dF := by simpa [it_pop, it_third, jp, jt, hmid_get jp0 (by omega), hmid_get jt0 (by omega)] using hle_pt
  have hdF_p0 : it_pop.dF ≤ (b_cur[0]'(by omega)).dF := by
    have hmem_tl : it_pop ∈ b_cur.tail := by
      have : it_pop = b_cur.tail[jp0]'(by simp; omega) := by simp [it_pop, jp, List.getElem_tail]
      rw [this]; exact List.getElem_mem _
    rw [← List.head_eq_getElem hb_ne]; exact hb0_dom hb_ne it_pop hmem_tl hjp_deg
  let it_host' : S5Item := ⟨2, S5Op.loop12 it_host.ops :: it_pop.ops⟩
  have hhost'_val : it_host'.valid true :=
    ⟨le_rfl, rfl, (hb_all it_host (List.getElem_mem _)).2, (hb_all it_pop (List.getElem_mem _)).2⟩
  rcases list_set_pop_ms b_cur (jh := jh) (jp := jp) (by omega) (by omega) (by omega) it_host' with ⟨hbpop_len, hbpop_ms⟩
  let b_next := s5SortItems (listPopAt (b_cur.set jh it_host') jp)
  rcases s5SortItems_props (listPopAt (b_cur.set jh it_host') jp) with ⟨hbn_len, hbn_ms, hbn_pw⟩
  have hbn_lex := s5SortItems_pairwise_lex (listPopAt (b_cur.set jh it_host') jp)
  change List.Pairwise s5LexItems b_next at hbn_lex
  change b_next.length = _ at hbn_len
  have hbn_ms_eq : (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) = (it_host' ::ₘ (b_cur : Multiset S5Item)) := by
    rw [hbn_ms]; exact hbpop_ms
  let c_next := c_in.dropLast
  have hcn_split : c_in = c_next ++ [⟨2, []⟩] := by have h := List.dropLast_append_getLast hc_ne; rw [hc_last_eq] at h; exact h.symm
  have hcn_len : c_next.length = M - 1 := by simp [c_next, hclen, M]
  have hcn_lex : List.Pairwise s5LexItems c_next := by rw [hcn_split] at hcpw_lex; exact (List.pairwise_append.mp hcpw_lex).1
  have hcn_all : ∀ it ∈ c_next, it.valid false ∧ it.ops = [] := fun it hit => hc_all it (by rw [hcn_split]; exact List.mem_append_left _ hit)
  have hcn_hd : ∀ hne : c_next ≠ [], 3 ≤ (c_next.head hne).deg := fun hne => by
    rcases List.exists_cons_of_ne_nil hne with ⟨u, us, h⟩
    have hhd : c_next.head hne = u := by simp [h]
    have : c_in.head hc_ne = u := by
      have h1 : c_in = u :: (us ++ [⟨2, []⟩]) := by rw [hcn_split, h]; rfl
      simp [h1]
    rw [hhd, ← this]; exact hc0 hc_ne
  have hcn_nu3 : 1 ≤ (c_next.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_next.headD ⟨3, []⟩).deg - 3) 1 := by
    have hcn_ne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; omega
    rcases List.exists_cons_of_ne_nil hcn_ne with ⟨u, us, hc1'⟩
    have h1 := hcn_split; rw [hc1'] at h1
    have htail : c_in.tail = us ++ [⟨2, []⟩] := by rw [h1]; simp
    have hhd : c_in.headD ⟨3, []⟩ = u := by rw [h1]; simp
    rw [hc1']; simp only [List.tail_cons, List.headD]; rw [htail, hhd, List.filter_append] at hc_nu3; simpa using hc_nu3
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hhost'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
  have h0_mem_bn : b_cur[0]'(by omega) ∈ b_next := by
    have h1 : b_cur[0]'(by omega) ∈ listPopAt (b_cur.set jh it_host') jp := by
      dsimp only [listPopAt]; apply List.mem_append_left
      exact List.mem_iff_getElem.mpr ⟨0, by simp; omega, by rw [List.getElem_take, List.getElem_set_ne (by omega)]⟩
    exact Multiset.mem_coe.mp (by rw [hbn_ms]; exact Multiset.mem_coe.mpr h1)
  have hbn_hd_props : ∀ hne : b_next ≠ [],
      (b_next.head hne).deg = (b_cur[0]'(by omega)).deg ∧ (b_cur[0]'(by omega)).dF ≤ (b_next.head hne).dF ∧
      (∀ z ∈ b_next.tail, z.deg ≤ 3) ∧ (∀ z ∈ b_next.tail, z.deg = 3 → z.dF ≤ (b_next.head hne).dF) := by
    intro hne; rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, hbn⟩
    have hhead_eq : b_next.head hne = hd := by simp [hbn]
    have htail_eq : b_next.tail = tl := by simp [hbn]
    rw [hhead_eq, htail_eq]
    have hdom := (List.pairwise_cons.mp (hbn ▸ hbn_lex)).1
    have hle_all : ∀ z ∈ hd :: tl, z.deg ≤ (b_cur[0]'(by omega)).deg := fun z hz => by
      have hm : z ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by rw [hbn]; simp [hz]
      rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · have := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at this; dsimp only [it_host']; omega
      · have hzm := Multiset.mem_coe.mp hcur; rw [hb_cons, List.head_eq_getElem hb_ne] at hzm
        rcases List.mem_cons.mp hzm with rfl | htlc; exact le_rfl
        have := hb_tl3 z htlc; have := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at this; omega
    have hhd_ge0 : s5LexItems hd (b_cur[0]'(by omega)) := by
      rw [hbn] at h0_mem_bn; rcases List.mem_cons.mp h0_mem_bn with heq | htl0
      · rw [heq]; exact Or.inr ⟨rfl, le_rfl⟩
      · exact hdom _ htl0
    have hhd_le0 := hle_all hd (by simp)
    have hhd_deg : hd.deg = (b_cur[0]'(by omega)).deg := by dsimp only [s5LexItems] at hhd_ge0; omega
    have hhd_dF : (b_cur[0]'(by omega)).dF ≤ hd.dF := by dsimp only [s5LexItems] at hhd_ge0; omega
    refine ⟨hhd_deg, hhd_dF, fun z hz => ?_, fun z hz hz3 => ?_⟩
    · by_contra hgt3
      have h4 : hd.deg = 4 ∧ z.deg = 4 := by
        have := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at this; have := hle_all z (by simp [hz]); omega
      have hflt := congrArg (fun m : Multiset S5Item => (m.filter (fun u => 4 ≤ u.deg)).card) hbn_ms_eq
      rw [hbn] at hflt
      have hcur_le1 : ((b_cur : Multiset S5Item).filter (fun u => 4 ≤ u.deg)).card ≤ 1 := by
        conv_lhs => rw [hb_cons, ← Multiset.cons_coe]
        rw [Multiset.filter_cons]
        have htl0 : ((b_cur.tail : Multiset S5Item).filter (fun u => 4 ≤ u.deg)) = 0 :=
          Multiset.filter_eq_nil.mpr (fun u hu => by have := hb_tl3 u (Multiset.mem_coe.mp hu); omega)
        split_ifs <;> simp [htl0]
      have h2ge : 2 ≤ (((hd :: tl : List S5Item) : Multiset S5Item).filter (fun u => 4 ≤ u.deg)).card := by
        rw [← Multiset.cons_coe, Multiset.filter_cons_of_pos _ (by omega), Multiset.card_cons]
        have : 1 ≤ ((tl : Multiset S5Item).filter (fun u => 4 ≤ u.deg)).card :=
          Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨Multiset.mem_coe.mpr hz, by omega⟩⟩
        omega
      rw [Multiset.filter_cons_of_neg _ (by dsimp only [it_pop]; omega),
          Multiset.filter_cons_of_neg _ (by dsimp only [it_host]; omega),
          Multiset.filter_cons_of_neg _ (by dsimp only [it_host']; omega)] at hflt
      clear * - hflt hcur_le1 h2ge; omega
    · by_cases h4 : hd.deg = 4
      · have hm : z ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by rw [hbn]; simp [hz]
        rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
        · dsimp only [it_host'] at hz3; omega
        · have hzm := Multiset.mem_coe.mp hcur; rw [hb_cons, List.head_eq_getElem hb_ne] at hzm
          rcases List.mem_cons.mp hzm with rfl | htlc; omega
          have := hb0_dom hb_ne z htlc hz3; rw [List.head_eq_getElem hb_ne] at this; omega
      · have h034 := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at h034
        have := hdom z hz; dsimp only [s5LexItems] at this; omega
  have hdF_b_eq : s5ItemsDF b_next = s5ItemsDF b_cur + 3 := by
    have h2 := congrArg (fun m => (m.map S5Item.dF).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
    have hdF : it_host'.dF = 3 + it_host.dF + it_pop.dF := by
      simp only [it_host', S5Item.dF, s5OpsDF, s5OpDF]
    dsimp only [s5ItemsDF]; clear * - h2 hdF; omega
  have hbn_dsum : (b_next.map S5Item.deg).sum + 4 = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, it_host'] at h1
    dsimp only [it_host, it_pop] at h1; clear * - h1 hjh_deg hjp_deg; omega
  have hcn_dsum : (c_next.map S5Item.deg).sum + 2 = (c_in.map S5Item.deg).sum := by
    have := congrArg (fun L => (L.map S5Item.deg).sum) hcn_split; simpa using this.symm
  have hds_eq : (sr - 1) + s5ItemsDS b_next = sr + s5ItemsDS b_cur := by
    have h2 := congrArg (fun m => (m.map S5Item.ds).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
    have hds : it_host'.ds = 1 + it_host.ds + it_pop.ds := by
      simp only [it_host', S5Item.ds, s5OpsDS, s5OpDS]
    dsimp only [s5ItemsDS]; clear * - h2 hds hsr2; omega
  have hwms_eq : s5ItemsWMs b_next + s5ItemsBExt b_next = s5ItemsWMs b_cur + s5ItemsBExt b_cur := by
    have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_ms_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2
    have hdbw : it_host'.deg + it_host'.dbw = it_pop.deg + it_pop.dbw := by
      simp only [it_host', S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [it_pop]; rw [hjp_deg]; omega
    have hbext : it_host'.bExt = (it_host.deg + it_host.dbw) ::ₘ (it_host.bExt + it_pop.bExt) := by
      have hh3 : it_host.deg = 3 := hjh_deg
      simp only [it_host', S5Item.bExt, s5OpsBExt, s5OpBExt, S5Item.dbw]
      rw [hh3, Multiset.cons_add]
    have h1c : (it_host.deg + it_host.dbw) ::ₘ s5ItemsWMs b_next = s5ItemsWMs b_cur := by
      rw [hdbw] at h1; exact (Multiset.cons_inj_right (it_pop.deg + it_pop.dbw)).mp h1
    rw [hbext, ← Multiset.singleton_add] at h2
    have h2c : s5ItemsBExt b_next = {it_host.deg + it_host.dbw} + s5ItemsBExt b_cur := by
      have h2' : (it_pop.bExt + it_host.bExt) + s5ItemsBExt b_next =
          (it_pop.bExt + it_host.bExt) + ({it_host.deg + it_host.dbw} + s5ItemsBExt b_cur) := by
        dsimp only [s5ItemsBExt]; calc
          it_pop.bExt + it_host.bExt + (Multiset.map S5Item.bExt b_next).sum
              = it_pop.bExt + (it_host.bExt + (Multiset.map S5Item.bExt b_next).sum) := by abel
          _ = {it_host.deg + it_host.dbw} + (it_host.bExt + it_pop.bExt) + (Multiset.map S5Item.bExt b_cur).sum := h2
          _ = it_pop.bExt + it_host.bExt + ({it_host.deg + it_host.dbw} + (Multiset.map S5Item.bExt b_cur).sum) := by abel
      exact add_left_cancel h2'
    calc s5ItemsWMs b_next + s5ItemsBExt b_next
        = s5ItemsWMs b_next + ({it_host.deg + it_host.dbw} + s5ItemsBExt b_cur) := by rw [h2c]
      _ = ((it_host.deg + it_host.dbw) ::ₘ s5ItemsWMs b_next) + s5ItemsBExt b_cur := by rw [← Multiset.singleton_add]; abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur := by rw [h1c]
  have hcms_eq : s5ItemsCMs c_next + (co_tl : Multiset ℕ) + s5ItemsCExt b_next =
      s5ItemsCMs c_in + ((2 :: co_tl : List ℕ) : Multiset ℕ) + s5ItemsCExt b_cur := by
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_ms_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
    have hcext : it_host'.cExt = 2 ::ₘ 2 ::ₘ (it_host.cExt + it_pop.cExt) := by
      simp only [it_host', S5Item.cExt, s5OpsCExt, s5OpCExt]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add]; abel
    rw [hcext] at h2
    have h2c : s5ItemsCExt b_next = {2, 2} + s5ItemsCExt b_cur := by
      have h2' : (it_pop.cExt + it_host.cExt) + s5ItemsCExt b_next =
          (it_pop.cExt + it_host.cExt) + ({2, 2} + s5ItemsCExt b_cur) := by
        dsimp only [s5ItemsCExt]; calc
          it_pop.cExt + it_host.cExt + (Multiset.map S5Item.cExt b_next).sum
              = it_pop.cExt + (it_host.cExt + (Multiset.map S5Item.cExt b_next).sum) := by abel
          _ = 2 ::ₘ 2 ::ₘ (it_host.cExt + it_pop.cExt) + (Multiset.map S5Item.cExt b_cur).sum := h2
          _ = it_pop.cExt + it_host.cExt + ({2, 2} + (Multiset.map S5Item.cExt b_cur).sum) := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; abel
      exact add_left_cancel h2'
    have hcm : s5ItemsCMs c_in = s5ItemsCMs c_next + {2} := by
      dsimp only [s5ItemsCMs]
      rw [hcn_split, List.map_append, List.map_singleton, ← Multiset.coe_add, Multiset.coe_singleton]
      simp only [S5Item.dbc, s5OpsDBC, add_zero]
    rw [h2c, hcm, ← Multiset.cons_coe, ← Multiset.singleton_add,
      show ({2, 2} : Multiset ℕ) = {2} + {2} from rfl]; abel
  have hbn_hd_df_eq : ∀ hne : b_next ≠ [], (b_next.head hne).dF = (b_cur.head hb_ne).dF := fun hne => by
    have h := hbn_hd_props hne
    have hhd_mem : b_next.head hne ∈ b_cur := by
      have hm : b_next.head hne ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [List.head_mem hne]
      rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with heq | hcur
      · have h034 := hb0 hb_ne; rw [List.head_eq_getElem hb_ne] at h034
        have : (b_next.head hne).deg = 2 := by rw [heq]
        omega
      · exact Multiset.mem_coe.mp hcur
    have hle : (b_next.head hne).dF ≤ (b_cur.head hb_ne).dF := by
      rcases list_head_rel_of_pairwise hbpw_lex hb_ne hhd_mem with heq | hrel
      · rw [heq]
      · dsimp only [s5LexItems] at hrel; rw [List.head_eq_getElem hb_ne] at hrel ⊢; omega
    rw [List.head_eq_getElem hb_ne] at hle ⊢; omega
  have hmin_bn3 : ∀ z ∈ b_next, z.deg = 3 → it_pop.dF ≤ z.dF := fun z hz hz3 => by
    have hz_pop : z ∈ listPopAt (b_cur.set jh it_host') jp :=
      Multiset.mem_coe.mp (by rw [← hbn_ms]; exact Multiset.mem_coe.mpr hz)
    have hex_k : ∃ k : ℕ, ∃ hk : k < M, k ≠ jp ∧ z = (b_cur.set jh it_host')[k]'(by simp; omega) := by
      dsimp only [listPopAt] at hz_pop
      rcases List.mem_append.mp hz_pop with hL | hR
      · rcases List.getElem_of_mem hL with ⟨k, hk, rfl⟩
        have hk_lt : k < jp := by rw [List.length_take] at hk; exact lt_of_lt_of_le hk (Nat.min_le_left _ _)
        exact ⟨k, by omega, by omega, by rw [List.getElem_take]⟩
      · rcases List.getElem_of_mem hR with ⟨k, hk, rfl⟩
        rw [List.length_drop, List.length_set] at hk
        exact ⟨jp + 1 + k, by dsimp only [M]; omega, by omega, by rw [List.getElem_drop]⟩
    rcases hex_k with ⟨k, hk, hknp, rfl⟩
    have hknh : k ≠ jh := fun heq => by
      subst heq; rw [List.getElem_set_self] at hz3; dsimp only [it_host'] at hz3; omega
    rw [List.getElem_set_ne hknh.symm] at hz3 ⊢
    by_cases hk0 : k = 0
    · subst hk0; exact hdF_p0
    · have hk_lt : k - 1 < a3t := by
        by_contra hge
        have hkt : k - 1 < b_cur.tail.length := by simp [M] at hk ⊢; omega
        have hdeg3 : (b_cur.tail[k - 1]'hkt).deg = 3 := by
          simpa only [List.getElem_tail, show k - 1 + 1 = k by omega] using hz3
        have hcnt : a3t + 1 ≤ (b_cur.tail.filter (fun it => it.deg == 3)).length := by
          have h1 : b_cur.tail = b_cur.tail.take a3t ++ b_cur.tail.drop a3t := (List.take_append_drop a3t b_cur.tail).symm
          conv_rhs => rw [h1, List.filter_append, List.length_append]
          have htk : ((b_cur.tail.take a3t).filter (fun it => it.deg == 3)).length = a3t := by
            rw [List.filter_eq_self.mpr (fun u hu => by
              rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
              have hr' : r < a3t := by simp at hr; omega
              rw [List.getElem_take, hbt_deg3 r hr']; rfl),
              List.length_take]; simp; omega
          have hdr : 1 ≤ ((b_cur.tail.drop a3t).filter (fun it => it.deg == 3)).length := by
            have hmem_dr : b_cur.tail[k - 1]'hkt ∈ b_cur.tail.drop a3t := by
              have : b_cur.tail[k - 1]'hkt = (b_cur.tail.drop a3t)[k - 1 - a3t]'(by simp [M] at hk ⊢; omega) := by
                rw [List.getElem_drop]; congr 1; omega
              rw [this]; exact List.getElem_mem _
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_dr, by rw [hdeg3]; rfl⟩)
          omega
        dsimp only [a3t] at hcnt; omega
      have hmin := hmin_p (k - 1) (by omega) (by dsimp only [jh] at hknh; omega) (by dsimp only [jp] at hknp; omega)
      rw [hmid_get jp0 (by omega), hmid_get (k - 1) hk_lt] at hmin
      simpa only [show k - 1 + 1 = k by omega] using hmin
  refine ⟨b_next, c_next, by omega, by omega, by omega, hbn_lex, hbn_all,
    fun hne => by have h := hbn_hd_props hne; rw [List.head_eq_getElem hb_ne]; exact ⟨h.1, by rw [← List.head_eq_getElem hb_ne]; exact hbn_hd_df_eq hne⟩,
    fun z hz => (hbn_hd_props (by intro h; rw [h] at hbn_len; simp at hbn_len; omega)).2.2.1 z hz,
    fun hne z hz hz3 => (hbn_hd_props hne).2.2.2 z hz hz3,
    hcn_lex, hcn_all, hcn_hd, hcn_nu3, fun it hit => by rw [hcn_split]; exact List.mem_append_left _ hit, hcn_split,
    by dsimp only [M] at hbn_len hbpop_len hM4; clear * - hbn_dsum hsum1 hbn_len hbpop_len hsr2 hM4; omega,
    by clear * - hbn_dsum hcn_dsum hsum2; omega,
    hwms_eq, hcms_eq, hds_eq, hdF_b_eq,
    fun it hit h3 => by
      have hm : it ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
      rw [hbn_ms_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · dsimp only [it_host'] at h3; omega
      · exact Multiset.mem_coe.mp hcur,
    fun it hit h2 => ?_, ⟨it_host, it_pop, hjh_deg, hjp_deg, hdF_hp, hmin_bn3, hbn_ms_eq⟩⟩
  have hm : it ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
  rw [hbn_ms_eq] at hm
  rcases Multiset.mem_cons.mp hm with rfl | hcur
  · right
    refine ⟨S5Op.loop12 it_host.ops, it_pop.ops, rfl, by simp [s5OpDF], ?_, ?_,
      fun op hop => ⟨it_pop, List.getElem_mem _, by dsimp only [it_pop]; omega, hop⟩,
      by simp [s5OpDF]; exact hdF_hp,
      fun hne => le_trans hdF_p0 (hbn_hd_props hne).2.1⟩
    · have h3_le : it_host'.dF + (b_cur[0]'(by omega)).dF + it_third.dF ≤ s5ItemsDF b_next := by
        have hsum_cur : it_host.dF + it_pop.dF + (b_cur[0]'(by omega)).dF + it_third.dF ≤ s5ItemsDF b_cur := by
          let S : Finset (Fin M) := {⟨0, by omega⟩, ⟨jh, by omega⟩, ⟨jp, by omega⟩, ⟨jt, by omega⟩}
          have hsub : S ⊆ Finset.univ := Finset.subset_univ S
          have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin M => (b_cur[i.val]'(by omega)).dF) hsub
          have huniv : ∑ i : Fin M, (b_cur[i.val]'(by omega)).dF = s5ItemsDF b_cur := by
            rw [← List.sum_ofFn]; dsimp only [s5ItemsDF]; congr 1; apply List.ext_getElem (by simp [M]); intro i hi _; simp
          rw [huniv] at hle
          have hS : ∑ i ∈ S, (b_cur[i.val]'(by omega)).dF =
              (b_cur[0]'(by omega)).dF + it_host.dF + it_pop.dF + it_third.dF := by
            dsimp only [S, it_host, it_pop, it_third]
            rw [Finset.sum_insert (by simp [Fin.ext_iff, jh, jp, jt]),
                Finset.sum_insert (by simp [Fin.ext_iff]; omega),
                Finset.sum_insert (by simp [Fin.ext_iff]; omega),
                Finset.sum_singleton]; dsimp only; omega
          rw [hS] at hle; omega
        have hdF' : it_host'.dF = 3 + it_host.dF + it_pop.dF := by simp [it_host', S5Item.dF, s5OpsDF, s5OpDF]
        clear * - hsum_cur hdF' hdF_b_eq; omega
      have h1 : it_host'.dF = 3 + it_host.dF + it_pop.dF := by
        simp only [it_host', S5Item.dF, s5OpsDF, s5OpDF]
      have h2 : s5OpDF (S5Op.loop12 it_host.ops) = 3 + it_host.dF := rfl
      rw [h1] at h3_le; rw [h2]; clear * - h3_le hdF_hp hdF_pt hdF_p0; omega
    · intro z hz hz3
      have hz_cur : z ∈ b_cur := by
        have hzm : z ∈ (it_pop ::ₘ it_host ::ₘ (b_next : Multiset S5Item)) := by simp [hz]
        rw [hbn_ms_eq] at hzm; rcases Multiset.mem_cons.mp hzm with rfl | hcur'
        · dsimp only [it_host'] at hz3; omega
        · exact Multiset.mem_coe.mp hcur'
      simp only [s5OpDF]
      rcases List.mem_iff_getElem.mp hz_cur with ⟨k, hk, rfl⟩
      by_cases hk0 : k = 0
      · subst hk0; exact Nat.add_le_add_left (le_trans hdF_hp hdF_p0) 3
      · have hk_lt : k - 1 < a3t := by
          by_contra hge
          have hkt : k - 1 < b_cur.tail.length := by simp; omega
          have hdeg3 : (b_cur.tail[k - 1]'hkt).deg = 3 := by
            have := hb_tl3 _ (List.getElem_mem hkt); simp only [List.getElem_tail, show k - 1 + 1 = k by omega] at this ⊢; omega
          have hcnt : a3t + 1 ≤ (b_cur.tail.filter (fun it => it.deg == 3)).length := by
            have h1 : b_cur.tail = b_cur.tail.take a3t ++ b_cur.tail.drop a3t := (List.take_append_drop a3t b_cur.tail).symm
            conv_rhs => rw [h1, List.filter_append, List.length_append]
            have htk : ((b_cur.tail.take a3t).filter (fun it => it.deg == 3)).length = a3t := by
              rw [List.filter_eq_self.mpr (fun u hu => by
                rcases List.mem_iff_getElem.mp hu with ⟨r, hr, rfl⟩
                have hr' : r < a3t := by simp at hr; omega
                rw [List.getElem_take, hbt_deg3 r hr']; rfl),
                List.length_take]; simp; omega
            have hdr : 1 ≤ ((b_cur.tail.drop a3t).filter (fun it => it.deg == 3)).length := by
              have hmem_dr : b_cur.tail[k - 1]'hkt ∈ b_cur.tail.drop a3t := by
                have : b_cur.tail[k - 1]'hkt = (b_cur.tail.drop a3t)[k - 1 - a3t]'(by simp; omega) := by
                  rw [List.getElem_drop]; congr 1; omega
                rw [this]; exact List.getElem_mem _
              exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_dr, by rw [hdeg3]; rfl⟩)
            omega
          dsimp only [a3t] at hcnt; omega
        have hmem_mid : b_cur[k]'(by omega) ∈ mid3 := by
          have := hmid_get (k - 1) hk_lt; simp only [show k - 1 + 1 = k by omega] at this
          rw [← this]; exact List.getElem_mem _
        by_cases hkj : k = jh
        · subst hkj; exact le_rfl
        · by_cases hkp : k = jp
          · subst hkp; exact Nat.add_le_add_left hdF_hp 3
          · have hmin := hmin_p (k - 1) (by omega) (by omega) (by omega)
            rw [hmid_get jp0 (by omega), hmid_get (k - 1) hk_lt] at hmin
            simp only [show k - 1 + 1 = k by omega] at hmin
            have : it_pop.dF ≤ (b_cur[k]'(by omega)).dF := hmin
            exact Nat.add_le_add_left (le_trans hdF_hp this) 3
  · exact Or.inl (Multiset.mem_coe.mp hcur)


private def s5InsertNatAsc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | hd :: tl => if x ≤ hd then x :: hd :: tl else hd :: s5InsertNatAsc x tl


private def s5SortNatAsc : List ℕ → List ℕ
  | [] => []
  | x :: tl => s5InsertNatAsc x (s5SortNatAsc tl)


private lemma s5InsertNatAsc_props (x : ℕ) (L : List ℕ) (hpw : List.Pairwise (· ≤ ·) L) :
    ((s5InsertNatAsc x L : Multiset ℕ) = x ::ₘ (L : Multiset ℕ)) ∧
    List.Pairwise (· ≤ ·) (s5InsertNatAsc x L) := by
  induction L with
  | nil => simp [s5InsertNatAsc]
  | cons hd tl ih =>
    have hhd := (List.pairwise_cons.mp hpw).1
    have htl := (List.pairwise_cons.mp hpw).2
    rcases ih htl with ⟨hms, hpw'⟩
    simp only [s5InsertNatAsc]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · exact h
      · exact le_trans h (hhd z hzt)
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap], List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (s5InsertNatAsc x tl : Multiset ℕ) := Multiset.mem_coe.mpr hz
      rw [hms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortNatAsc_props (L : List ℕ) :
    ((s5SortNatAsc L : Multiset ℕ) = (L : Multiset ℕ)) ∧
    List.Pairwise (· ≤ ·) (s5SortNatAsc L) := by
  induction L with
  | nil => simp [s5SortNatAsc]
  | cons x tl ih =>
    rcases ih with ⟨hms, hpw⟩
    rcases s5InsertNatAsc_props x (s5SortNatAsc tl) hpw with ⟨h1, h2⟩
    exact ⟨by simp [s5SortNatAsc, h1, hms], h2⟩


private lemma s5List_eq_of_pairwise_le_ms : ∀ (A B : List ℕ),
    List.Pairwise (· ≤ ·) A → List.Pairwise (· ≤ ·) B →
    (A : Multiset ℕ) = (B : Multiset ℕ) → A = B := by
  intro A; induction A with
  | nil =>
    intro B _ _ hms; cases B with
    | nil => rfl
    | cons b bs => have := congrArg Multiset.card hms; simp at this
  | cons a as ih =>
    intro B hpA hpB hms; cases B with
    | nil => have := congrArg Multiset.card hms; simp at this
    | cons b bs =>
      have ha_mem : a ∈ b :: bs := Multiset.mem_coe.mp (hms ▸ Multiset.mem_coe.mpr (by simp))
      have hb_mem : b ∈ a :: as := Multiset.mem_coe.mp (hms.symm ▸ Multiset.mem_coe.mpr (by simp))
      have hab : a ≤ b := by
        rcases List.mem_cons.mp hb_mem with rfl | hbs
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpA).1 b hbs
      have hba : b ≤ a := by
        rcases List.mem_cons.mp ha_mem with rfl | has
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpB).1 a has
      have heq : a = b := le_antisymm hab hba
      subst heq
      have hms_tl : (as : Multiset ℕ) = (bs : Multiset ℕ) :=
        (Multiset.cons_inj_right a).mp (by simpa only [Multiset.cons_coe] using hms)
      exact congrArg (a :: ·) (ih bs (List.pairwise_cons.mp hpA).2 (List.pairwise_cons.mp hpB).2 hms_tl)


private def s5MaxDeg2DF (L : List S5Item) : ℕ :=
  L.foldl (fun m it => if it.deg = 2 then max m it.dF else m) 0


private lemma s5MaxDeg2DF_foldl_shift (L : List S5Item) (init : ℕ) :
    L.foldl (fun m it => if it.deg = 2 then max m it.dF else m) init =
      max init (s5MaxDeg2DF L) := by
  dsimp only [s5MaxDeg2DF]
  induction L generalizing init with
  | nil => simp
  | cons a r ih =>
    simp only [List.foldl_cons]
    by_cases h2 : a.deg = 2
    · rw [if_pos h2, if_pos h2, ih (max init a.dF), ih (max 0 a.dF), Nat.zero_max, max_assoc]
    · rw [if_neg h2, if_neg h2, ih init]


private lemma s5MaxDeg2DF_props (L : List S5Item) :
    (∀ it ∈ L, it.deg = 2 → it.dF ≤ s5MaxDeg2DF L) ∧
    (s5MaxDeg2DF L = 0 ∨ ∃ it ∈ L, it.deg = 2 ∧ it.dF = s5MaxDeg2DF L) := by
  induction L with
  | nil => exact ⟨fun _ h => by simp at h, Or.inl rfl⟩
  | cons a r ih =>
    have hstep : s5MaxDeg2DF (a :: r) = max (if a.deg = 2 then a.dF else 0) (s5MaxDeg2DF r) := by
      dsimp only [s5MaxDeg2DF]; simp only [List.foldl_cons]
      by_cases h2 : a.deg = 2
      · rw [if_pos h2, if_pos h2, Nat.zero_max]; exact s5MaxDeg2DF_foldl_shift r a.dF
      · rw [if_neg h2, if_neg h2, Nat.zero_max]
    rw [hstep]
    refine ⟨fun it hit hit2 => ?_, ?_⟩
    · rcases List.mem_cons.mp hit with rfl | hr
      · rw [if_pos hit2]; exact le_max_left _ _
      · exact le_trans (ih.1 it hr hit2) (le_max_right _ _)
    · by_cases h2 : a.deg = 2
      · rw [if_pos h2]
        rcases le_total a.dF (s5MaxDeg2DF r) with hle | hle
        · rw [max_eq_right hle]
          rcases ih.2 with h0 | ⟨it, hit, h2', heq⟩
          · exact Or.inl h0
          · exact Or.inr ⟨it, List.mem_cons_of_mem a hit, h2', heq⟩
        · rw [max_eq_left hle]; exact Or.inr ⟨a, by simp, h2, rfl⟩
      · rw [if_neg h2, Nat.zero_max]
        rcases ih.2 with h0 | ⟨it, hit, h2', heq⟩
        · exact Or.inl h0
        · exact Or.inr ⟨it, List.mem_cons_of_mem a hit, h2', heq⟩


private lemma s5MaxDeg2DF_eq_of_ms {L1 L2 : List S5Item}
    (hms : (L1 : Multiset S5Item) = (L2 : Multiset S5Item)) :
    s5MaxDeg2DF L1 = s5MaxDeg2DF L2 := by
  have hle : ∀ A B : List S5Item, (∀ x ∈ A, x ∈ B) → s5MaxDeg2DF A ≤ s5MaxDeg2DF B := fun A B hsub => by
    rcases (s5MaxDeg2DF_props A).2 with h0 | ⟨it, hit, h2, heq⟩
    · rw [h0]; exact Nat.zero_le _
    · rw [← heq]; exact (s5MaxDeg2DF_props B).1 it (hsub it hit) h2
  exact le_antisymm
    (hle L1 L2 (fun x hx => Multiset.mem_coe.mp (hms ▸ Multiset.mem_coe.mpr hx)))
    (hle L2 L1 (fun x hx => Multiset.mem_coe.mp (hms.symm ▸ Multiset.mem_coe.mpr hx)))


private lemma s5_pk_phase1_b4_cap_dec {M jb : ℕ} (b_cur c_in bn cn : List S5Item)
    (hM4 : 4 ≤ M + 1) (hblen : b_cur.length = M + 1) (hclen : c_in.length = M + 1)
    (hbnl : bn.length = M) (hcnl : cn.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hjb_ltM : jb < M) (hjb_deg3 : (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg = 3)
    (hcM2 : (c_in[M]'(by clear * - hclen; omega)).deg = 2)
    (hc0_ge4 : 4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg)
    (hbn_eq : (b_cur[jb]'(by clear * - hjb_ltM hblen; omega) ::ₘ (bn : Multiset S5Item)) = (b_cur : Multiset S5Item))
    (hcn_eq : (c_in[M]'(by clear * - hclen; omega) ::ₘ c_in[0]'(by clear * - hclen; omega) ::ₘ (cn : Multiset S5Item)) =
      (⟨(c_in[0]'(by clear * - hclen; omega)).deg - ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg - (c_in[M]'(by clear * - hclen; omega)).deg),
        S5Op.pairC (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg (c_in[M]'(by clear * - hclen; omega)).deg
          (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).ops (c_in[M]'(by clear * - hclen; omega)).ops :: (c_in[0]'(by clear * - hclen; omega)).ops⟩ ::ₘ
        (c_in : Multiset S5Item))) :
    s5DcapAll bn cn ≤ s5DcapAll b_cur c_in := by
  have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn :=
    hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn :=
    hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hge_of_cnt : ∀ (L1 L2 : List S5Item) (i : ℕ) (hi1 : i < L1.length) (hi2 : i < L2.length),
      List.Pairwise (fun a b => a.deg ≥ b.deg) L1 → List.Pairwise (fun a b => a.deg ≥ b.deg) L2 →
      (∀ v, (L1.filter (fun it => decide (v ≤ it.deg))).length ≤ (L2.filter (fun it => decide (v ≤ it.deg))).length) →
      (L1[i]'hi1).deg ≤ (L2[i]'hi2).deg := fun L1 L2 i hi1 hi2 hp1 hp2 hcnt => by
    by_contra hgt
    let v := (L1[i]'hi1).deg
    have h1 : i + 1 ≤ (L1.filter (fun it => decide (v ≤ it.deg))).length := by
      have hle : i + 1 = ((L1.take (i + 1)).filter (fun it => decide (v ≤ it.deg))).length := by
        rw [List.filter_eq_self.mpr (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
          simp only [List.getElem_take, decide_eq_true_eq]
          by_cases hji : j = i
          · subst hji; exact le_rfl
          · exact list_pairwise_ge_getElem hp1 (i := j) (j := i) (by simp at hj; omega) (by omega))]
        simp; omega
      rw [hle]; conv_rhs => rw [← List.take_append_drop (i + 1) L1]
      rw [List.filter_append, List.length_append]; omega
    have h2 : (L2.filter (fun it => decide (v ≤ it.deg))).length ≤ i := by
      conv_lhs => rw [← List.take_append_drop i L2]
      rw [List.filter_append, List.length_append]
      have hdrop0 : ((L2.drop i).filter (fun it => decide (v ≤ it.deg))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq, not_le]
        by_cases hj0 : j = 0
        · subst hj0; simp; omega
        · have := list_pairwise_ge_getElem hp2 (i := i) (j := i + j) (by omega) (by simp at hj; omega); omega
      have htk := List.length_filter_le (fun it : S5Item => decide (v ≤ it.deg)) (L2.take i)
      simp at htk; omega
    have := hcnt v; omega
  refine s5DcapAll_le_of_deg_le bn cn b_cur c_in (by clear * - hM4; omega)
    (by clear * - hbnl; omega) (by clear * - hcnl; omega) hblen hclen
    (fun i hi => hge_of_cnt bn b_cur i (by clear * - hbnl hi; omega) (by clear * - hblen hi; omega) hbn_pw hbpw (fun v => by
      have hle : ((bn : Multiset S5Item).filter (fun it => v ≤ it.deg)).card ≤
          ((b_cur : Multiset S5Item).filter (fun it => v ≤ it.deg)).card := by
        rw [← hbn_eq]
        by_cases h : v ≤ (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg <;> simp [h]
      simpa only [Multiset.filter_coe, Multiset.coe_card] using hle))
    (fun i hi => hge_of_cnt cn c_in i (by clear * - hcnl hi; omega) (by clear * - hclen hi; omega) hcn_pw hcpw (fun v => by
      have hle : ((cn : Multiset S5Item).filter (fun it => v ≤ it.deg)).card ≤
          ((c_in : Multiset S5Item).filter (fun it => v ≤ it.deg)).card := by
        have h0_c : 0 < c_in.length := by clear * - hclen; omega
        have hM_c : M < c_in.length := by clear * - hclen; omega
        have hjb_b : jb < b_cur.length := by clear * - hjb_ltM hblen; omega
        have hflt := congrArg (fun m : Multiset S5Item => (m.filter (fun it => v ≤ it.deg)).card) hcn_eq
        have hc0_gt : (c_in[0]'h0_c).deg - ((b_cur[jb]'hjb_b).deg - (c_in[M]'hM_c).deg) < (c_in[0]'h0_c).deg := by
          rw [hjb_deg3, hcM2]; clear * - hc0_ge4; omega
        have hstep1 : ((c_in[0]'h0_c ::ₘ (cn : Multiset S5Item)).filter (fun it => v ≤ it.deg)).card ≤
            ((c_in[M]'hM_c ::ₘ c_in[0]'h0_c ::ₘ (cn : Multiset S5Item)).filter (fun it => v ≤ it.deg)).card := by
          by_cases hm : v ≤ (c_in[M]'hM_c).deg <;> simp [hm]
        rw [hflt] at hstep1
        by_cases hc' : v ≤ (c_in[0]'h0_c).deg - ((b_cur[jb]'hjb_b).deg - (c_in[M]'hM_c).deg)
        · have h0 : v ≤ (c_in[0]'h0_c).deg := by clear * - hc' hc0_gt; omega
          simp only [Multiset.filter_cons, h0, hc', ↓reduceIte, Multiset.card_add, Multiset.card_singleton] at hstep1
          clear * - hstep1; omega
        · simp only [Multiset.filter_cons, hc', ↓reduceIte, zero_add] at hstep1
          by_cases h0 : v ≤ (c_in[0]'h0_c).deg
          · simp only [h0, ↓reduceIte, Multiset.card_add, Multiset.card_singleton] at hstep1
            clear * - hstep1; omega
          · simp only [h0, ↓reduceIte, zero_add] at hstep1; exact hstep1
      simpa only [Multiset.filter_coe, Multiset.coe_card] using hle))


private lemma s5_pk_phase1_b4_dc_eq {M jb b₁ c₁ sr : ℕ} (b_cur c_in bn cn : List S5Item)
    (hM4 : 4 ≤ M + 1) (hb1 : 1 ≤ b₁)
    (hblen : b_cur.length = M + 1) (hclen : c_in.length = M + 1)
    (hbnl : bn.length = M) (hcnl : cn.length = M)
    (hc_all : ∀ it ∈ c_in, it.valid false)
    (hcnlex : List.Pairwise s5LexItems cn)
    (hc0_3 : 3 ≤ (c_in[0]'(by clear * - hclen; omega)).deg)
    (hcn0_3 : 3 ≤ (cn[0]'(by clear * - hcnl hM4; omega)).deg)
    (hc0_ge4 : 4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg)
    (hcM2 : (c_in[M]'(by clear * - hclen; omega)).deg = 2)
    (hjb_ltM : jb < M) (hjb_deg3 : (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg = 3)
    (hbn0_deg : (bn[0]'(by clear * - hbnl hM4; omega)).deg = (b_cur[0]'(by clear * - hblen; omega)).deg)
    (hcn_eq : (c_in[M]'(by clear * - hclen; omega) ::ₘ c_in[0]'(by clear * - hclen; omega) ::ₘ (cn : Multiset S5Item)) =
      (⟨(c_in[0]'(by clear * - hclen; omega)).deg - ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg - (c_in[M]'(by clear * - hclen; omega)).deg),
        S5Op.pairC (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg (c_in[M]'(by clear * - hclen; omega)).deg
          (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).ops (c_in[M]'(by clear * - hclen; omega)).ops ::
          (c_in[0]'(by clear * - hclen; omega)).ops⟩ ::ₘ (c_in : Multiset S5Item)))
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * (M + 1) + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hall : s5DcapAll b_cur c_in < sr)
    (hdcap_eq_dc : s5DcapAll b_cur c_in = (c_in.tail.filter (fun it => 3 ≤ it.deg)).length +
      (if (b_cur[0]'(by clear * - hblen; omega)).deg = 4 ∧ 4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg then 1 else 0)) :
    (cn.tail.filter (fun it => 3 ≤ it.deg)).length +
      (if (bn[0]'(by clear * - hbnl hM4; omega)).deg = 4 ∧ 4 ≤ (cn[0]'(by clear * - hcnl hM4; omega)).deg then 1 else 0) =
    (c_in.tail.filter (fun it => 3 ≤ it.deg)).length +
      (if (b_cur[0]'(by clear * - hblen; omega)).deg = 4 ∧ 4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg then 1 else 0) := by
  let kc := (c_in.tail.filter (fun it => 3 ≤ it.deg)).length
  have hkc_eq : (cn.tail.filter (fun it => 3 ≤ it.deg)).length = kc := by
    have hflt := congrArg (fun m : Multiset S5Item => (m.filter (fun it => 3 ≤ it.deg)).card) hcn_eq
    have hc0'_ge3 : 3 ≤ (c_in[0]'(by clear * - hclen; omega)).deg - ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg - (c_in[M]'(by clear * - hclen; omega)).deg) := by
      rw [hjb_deg3, hcM2]; clear * - hc0_ge4; omega
    have hcM_n3 : ¬ (3 ≤ (c_in[M]'(by clear * - hclen; omega)).deg) := by rw [hcM2]; omega
    simp only [Multiset.filter_cons, hcM_n3, hc0_3, hc0'_ge3, ↓reduceIte, zero_add,
      Multiset.card_add, Multiset.card_singleton, Multiset.filter_coe, Multiset.coe_card] at hflt
    have hsp_c : (c_in.filter (fun it => 3 ≤ it.deg)).length = 1 + kc := by
      cases hc : c_in with | nil => simp [hc] at hclen | cons a r =>
        have ha3 : 3 ≤ a.deg := by simpa [hc] using hc0_3
        simp [kc, hc, ha3]; omega
    have hsp_cn : (cn.filter (fun it => 3 ≤ it.deg)).length = 1 + (cn.tail.filter (fun it => 3 ≤ it.deg)).length := by
      cases hc : cn with | nil => simp [hc] at hcnl; omega | cons a r =>
        have ha3 : 3 ≤ a.deg := by simpa [hc] using hcn0_3
        simp [ha3]; omega
    clear * - hflt hsp_c hsp_cn; omega
  have hcn0_4_of : (b_cur[0]'(by clear * - hblen; omega)).deg = 4 → 4 ≤ (cn[0]'(by clear * - hcnl hM4; omega)).deg := fun hb04 => by
    by_contra hlt4
    have hcn_no4 : ((cn : Multiset S5Item).filter (fun it => 4 ≤ it.deg)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]; intro x hx
      have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn :=
        hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
      rcases List.getElem_of_mem (Multiset.mem_coe.mp hx) with ⟨i, hi, rfl⟩
      cases i with | zero => exact hlt4 | succ m =>
        have := list_pairwise_ge_getElem hcn_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi; omega
    have hflt := congrArg (fun m : Multiset S5Item => (m.filter (fun it => 4 ≤ it.deg)).card) hcn_eq
    have hcM_n4 : ¬ (4 ≤ (c_in[M]'(by clear * - hclen; omega)).deg) := by rw [hcM2]; omega
    simp only [Multiset.filter_cons, hcM_n4, hc0_ge4, ↓reduceIte, zero_add,
      Multiset.card_add, Multiset.card_singleton, hcn_no4, add_zero] at hflt
    have hc0_eq4 : (c_in[0]'(by clear * - hclen; omega)).deg = 4 := by
      by_contra hne4
      have hc0'_4 : 4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg - ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg - (c_in[M]'(by clear * - hclen; omega)).deg) := by
        rw [hjb_deg3, hcM2]; clear * - hc0_ge4 hne4; omega
      simp only [hc0'_4, ↓reduceIte, Multiset.card_singleton] at hflt
      have h1 : 1 ≤ ((c_in : Multiset S5Item).filter (fun it => 4 ≤ it.deg)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨c_in[0]'(by clear * - hclen; omega),
          Multiset.mem_filter.mpr ⟨Multiset.mem_coe.mpr (List.getElem_mem _), hc0_ge4⟩⟩
      clear * - hflt h1; omega
    have hct_le3 : ∀ z ∈ c_in.tail, z.deg ≤ 3 := fun z hz => by
      by_contra hgt3
      have hc0'_n4 : ¬ (4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg - ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg - (c_in[M]'(by clear * - hclen; omega)).deg)) := by
        rw [hjb_deg3, hcM2, hc0_eq4]; omega
      simp only [hc0'_n4, ↓reduceIte] at hflt
      rcases List.exists_cons_of_ne_nil (show c_in ≠ [] by intro h; rw [h] at hclen; simp at hclen) with ⟨a, r, hc⟩
      rw [hc] at hflt hz
      have ha4 : 4 ≤ a.deg := by simpa [hc] using hc0_ge4
      rw [← Multiset.cons_coe] at hflt
      simp only [Multiset.filter_cons, ha4, ↓reduceIte, Multiset.card_add, Multiset.card_singleton] at hflt
      have hzr : 1 ≤ ((r : Multiset S5Item).filter (fun it => 4 ≤ it.deg)).card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨z, Multiset.mem_filter.mpr ⟨Multiset.mem_coe.mpr hz, by omega⟩⟩
      clear * - hflt hzr; omega
    have hcsum_eq : (c_in.map S5Item.deg).sum = 2 * (M + 1) + 2 + kc := by
      have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 3) →
          (L.map S5Item.deg).sum = 2 * L.length + (L.filter (fun it => 3 ≤ it.deg)).length := by
        intro L; induction L with | nil => intro _; simp | cons u us ihu =>
          intro hL; have hu := hL u (by simp); have hr := ihu (fun z hz => hL z (by simp [hz]))
          simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
          by_cases hu3 : 3 ≤ u.deg <;> simp [hu3] <;> omega
      have h1 := haux c_in.tail (fun it hit => ⟨(hc_all it (List.mem_of_mem_tail hit)).1, hct_le3 it hit⟩)
      have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen; omega)
      simp only [List.length_tail, hclen] at h1
      dsimp only [kc]; clear * - h1 hsp hc0_eq4; omega
    rw [if_pos ⟨hb04, hc0_ge4⟩] at hdcap_eq_dc
    clear * - hcsum_eq hsum1 hsum2 hb1 hall hdcap_eq_dc; omega
  rw [hkc_eq, hbn0_deg]; dsimp only [kc]
  by_cases hb04 : (b_cur[0]'(by clear * - hblen; omega)).deg = 4
  · rw [if_pos ⟨hb04, hcn0_4_of hb04⟩, if_pos ⟨hb04, hc0_ge4⟩]
  · rw [if_neg (fun h => hb04 h.1), if_neg (fun h => hb04 h.1)]


private lemma s5_pk_phase1_b4_bf1_sr {M sr : ℕ} (b_cur c_in bn bf : List S5Item)
    (hM4 : 4 ≤ M + 1) (hblen : b_cur.length = M + 1) (hclen : c_in.length = M + 1)
    (hbnl : bn.length = M) (hbf3 : 3 ≤ bf.length)
    (hb0_34 : (b_cur[0]'(by clear * - hblen; omega)).deg = 3 ∨ (b_cur[0]'(by clear * - hblen; omega)).deg = 4)
    (hbn0_deg : (bn[0]'(by clear * - hbnl hM4; omega)).deg = (b_cur[0]'(by clear * - hblen; omega)).deg)
    (hbn_tl3 : ∀ z ∈ bn.tail, z.deg ≤ 3)
    (hc0_ge4 : 4 ≤ (c_in[0]'(by clear * - hclen; omega)).deg)
    (hall : s5DcapAll b_cur c_in < sr)
    (hbf0_34 : (bf[0]'(by clear * - hbf3; omega)).deg = 3 ∨ (bf[0]'(by clear * - hbf3; omega)).deg = 4)
    (hbf1 : (bf[0]'(by clear * - hbf3; omega)).deg = 3 →
      3 ≤ (bf[1]'(by clear * - hbf3; omega)).deg)
    (hbf_sub : (bf : Multiset S5Item) ≤ (bn : Multiset S5Item))
    (hbf1_sr : 1 ≤ sr - 1 → 3 ≤ (bf[1]'(by clear * - hbf3; omega)).deg) :
    1 ≤ sr → 3 ≤ (bf[1]'(by clear * - hbf3; omega)).deg := fun _ => by
  rcases hbf0_34 with h3 | h4
  · exact hbf1 h3
  · have hb0_4 : (b_cur[0]'(by clear * - hblen; omega)).deg = 4 := by
      by_contra hne
      have hb0_3 : (b_cur[0]'(by clear * - hblen; omega)).deg = 3 := by
        rcases hb0_34 with h | h; exact h; exact absurd h hne
      have hbn0_3 : (bn[0]'(by clear * - hbnl hM4; omega)).deg = 3 := by rw [hbn0_deg, hb0_3]
      have hbf_deg_le : (bf[0]'(by clear * - hbf3; omega)).deg ≤ 3 := by
        have hbf0_in_bn : bf[0]'(by clear * - hbf3; omega) ∈ bn :=
          Multiset.mem_coe.mp (Multiset.mem_of_le hbf_sub (Multiset.mem_coe.mpr (List.getElem_mem _)))
        rcases List.mem_iff_getElem.mp hbf0_in_bn with ⟨k, hk, hkeq⟩
        by_cases hk0 : k = 0
        · subst hk0; rw [← hkeq]; clear * - hbn0_3; omega
        · have hmt : bn[k]'hk ∈ bn.tail := by
            have h := s5e1_getElem_mem_tail bn (i := k - 1) (by clear * - hk hk0; omega)
            convert h using 2; clear * - hk0; omega
          have := hbn_tl3 _ hmt; rw [hkeq] at this; exact this
      clear * - h4 hbf_deg_le; omega
    have hcap1 : 1 ≤ s5DcapAll b_cur c_in := by
      have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by clear * - hblen; omega) := by cases b_cur with | nil => simp at hblen | cons _ _ => rfl
      have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by clear * - hclen; omega) := by cases c_in with | nil => simp at hclen | cons _ _ => rfl
      simp only [s5DcapAll, hhd_b, hhd_c]; clear * - hb0_4 hc0_ge4; omega
    exact hbf1_sr (by clear * - hall hcap1; omega)


private lemma s5_pk_phase1_b4_gt1_step {M jb : ℕ} (b_cur c_in bn cn : List S5Item)
    (hblen : b_cur.length = M + 1) (hclen : c_in.length = M + 1)
    (hjb_ltM : jb < M) (hjb_deg3 : (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg = 3)
    (hcM2 : (c_in[M]'(by clear * - hclen; omega)).deg = 2)
    (hb_ge3_1 : ∀ it ∈ b_cur, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc2_nil : ∀ it ∈ c_in, it.deg = 2 → it.ops = [])
    (hbn_eq : (b_cur[jb]'(by clear * - hjb_ltM hblen; omega) ::ₘ (bn : Multiset S5Item)) = (b_cur : Multiset S5Item))
    (hcn_eq : (c_in[M]'(by clear * - hclen; omega) ::ₘ c_in[0]'(by clear * - hclen; omega) ::ₘ (cn : Multiset S5Item)) =
      (⟨(c_in[0]'(by clear * - hclen; omega)).deg - ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg - (c_in[M]'(by clear * - hclen; omega)).deg),
        S5Op.pairC (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg (c_in[M]'(by clear * - hclen; omega)).deg
          (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).ops (c_in[M]'(by clear * - hclen; omega)).ops ::
          (c_in[0]'(by clear * - hclen; omega)).ops⟩ ::ₘ (c_in : Multiset S5Item))) :
    (((bn.map S5Item.ops).flatten ++ (cn.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
    (((b_cur.map S5Item.ops).flatten ++ (c_in.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length + 1 := by
  have hgt_step : ∀ L : List S5Item,
      ((L.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length =
      (L.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum := fun L => by
    induction L with
    | nil => simp
    | cons a r ihL => simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.sum_cons, ihL]
  have hgb : (((bn.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
      (((b_cur.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length := by
    rw [hgt_step, hgt_step]
    have h1 := congrArg (fun m : Multiset S5Item => (m.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hjb0 : ((b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro op hop; have := hb_ge3_1 _ (List.getElem_mem _) (by clear * - hjb_deg3; omega) op hop; simp; omega
    clear * - h1 hjb0; omega
  have hgc : (((cn.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
      (((c_in.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length + 1 := by
    rw [hgt_step, hgt_step]
    have h1 := congrArg (fun m : Multiset S5Item => (m.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcM0 : ((c_in[M]'(by clear * - hclen; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
      rw [hc2_nil _ (List.getElem_mem _) hcM2]; simp
    have hpair2 : decide (2 ≤ s5OpDF (S5Op.pairC (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).deg (c_in[M]'(by clear * - hclen; omega)).deg
        (b_cur[jb]'(by clear * - hjb_ltM hblen; omega)).ops (c_in[M]'(by clear * - hclen; omega)).ops)) = true :=
      decide_eq_true (by simp only [s5OpDF]; omega)
    simp only [List.filter_cons, hpair2, ↓reduceIte, List.length_cons, hcM0, zero_add] at h1
    clear * - h1; omega
  simp only [List.filter_append, List.length_append]
  clear * - hgb hgc; omega


private lemma s5_exitC_Y2_cap_eq {M : ℕ} {cL : List ℕ} {c_in : List S5Item}
    (hM3 : 3 ≤ M) (hMcL : M ≤ cL.length) (hcin_len : c_in.length = M)
    (hcin_deg : c_in.map S5Item.deg = cL.take M) :
    (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = ((cL.take M).tail.filter (3 ≤ ·)).length ∧
    (c_in.headD ⟨3, []⟩).deg = cL.headD 3 := by
  have htl_map : c_in.tail.map S5Item.deg = (cL.take M).tail := by rw [List.map_tail, hcin_deg]
  have hflt : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = ((cL.take M).tail.filter (3 ≤ ·)).length := by
    rw [← htl_map, List.filter_map, List.length_map]; rfl
  have hhd : (c_in.headD ⟨3, []⟩).deg = cL.headD 3 := by
    have hcin_ne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
    have hcL_ne : cL ≠ [] := by intro h; rw [h] at hMcL; simp at hMcL; omega
    rcases List.exists_cons_of_ne_nil hcin_ne with ⟨a, r, hca⟩
    rcases List.exists_cons_of_ne_nil hcL_ne with ⟨x, xs, hcx⟩
    have hM1 : 1 ≤ M := by omega
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0) with ⟨m, rfl⟩
    rw [hca, hcx] at hcin_deg ⊢
    simp only [List.map_cons, List.take_succ_cons, List.cons.injEq] at hcin_deg
    simp [hcin_deg.1]
  exact ⟨hflt, hhd⟩


private lemma s5_exitC_Y2_last2 {M : ℕ} {c : Multiset ℕ} {cL : List ℕ} {c_in : List S5Item}
    (hM3 : 3 ≤ M) (_hMcL : M ≤ cL.length) (hcin_len : c_in.length = M)
    (hcin_deg : c_in.map S5Item.deg = cL.take M)
    (hcin_lex : List.Pairwise s5LexItems c_in)
    (hcin_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hY2_card : (c.filter (3 ≤ ·)).card < M) :
    ∀ hne : c_in ≠ [], (c_in.getLast hne).deg = 2 := fun hne => by
  have hge2 := (hcin_all _ (List.getLast_mem hne)).1.1
  by_contra hne2
  have hge3 : 3 ≤ (c_in.getLast hne).deg := by omega
  have hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) c_in :=
    hcin_lex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hall3 : ∀ z ∈ c_in, 3 ≤ z.deg := fun z hz => by
    rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
    rw [List.getLast_eq_getElem hne] at hge3
    by_cases he : i = c_in.length - 1
    · subst he; exact hge3
    · exact le_trans hge3 (list_pairwise_ge_getElem hcpw (i := i) (j := c_in.length - 1) (by omega) (by omega))
  have htk3 : ((cL.take M).filter (3 ≤ ·)).length = M := by
    rw [← hcin_deg, List.filter_map, List.length_map,
      List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz]), hcin_len]
  have hflt_card : (cL.filter (3 ≤ ·)).length = (c.filter (3 ≤ ·)).card := by
    have h1 : ((cL.filter (3 ≤ ·) : List ℕ) : Multiset ℕ) = (cL : Multiset ℕ).filter (3 ≤ ·) :=
      (Multiset.filter_coe (fun x : ℕ => 3 ≤ x) cL).symm
    have h2 : (c.filter (2 ≤ ·)).filter (3 ≤ ·) = c.filter (3 ≤ ·) := by
      rw [Multiset.filter_filter]; congr 1; funext x; exact propext ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    have h3 := congrArg Multiset.card (h1.trans (by rw [hcL_ms, h2]))
    simpa using h3
  have hle : M ≤ (cL.filter (3 ≤ ·)).length := by
    have hsp := congrArg (fun L => (L.filter (fun x : ℕ => decide (3 ≤ x))).length) (List.take_append_drop M cL).symm
    rw [List.filter_append, List.length_append, htk3] at hsp; omega
  omega



-- Codec lemmas for Exit C2 (`Y_top = 2`) pure-list serialization (`partC 2 1`, `loop12`, `pairC 3 2`).
-- Encodes `b` items as `(deg, n, k) : ℕ × ℕ × ℕ` where `k = 0` means no `loop12` and `k = h + 1` means `loop12 (repP21 h)`.

private def s5RepP21 (n : ℕ) : List S5Op := List.replicate n (.partC 2 1)

private def s5B2ToItem (u : ℕ × ℕ × ℕ) : S5Item :=
  ⟨u.1, match u.2.2 with
    | 0 => s5RepP21 u.2.1
    | h + 1 => .loop12 (s5RepP21 h) :: s5RepP21 u.2.1⟩

private def s5C2ToItem (u : ℕ × List ℕ) : S5Item :=
  ⟨u.1, u.2.map (fun h => .pairC 3 2 (s5RepP21 h) [])⟩

private lemma s5RepP21_eval (n : ℕ) :
    s5OpsValid true (s5RepP21 n) ∧
    s5OpsDF (s5RepP21 n) = n ∧
    s5OpsDS (s5RepP21 n) = n ∧
    s5OpsDBW (s5RepP21 n) = 2 * n ∧
    s5OpsDBC (s5RepP21 n) = 0 ∧
    s5OpsBExt (s5RepP21 n) = 0 ∧
    s5OpsCExt (s5RepP21 n) = Multiset.replicate n 2 ∧
    (∀ op ∈ s5RepP21 n, op = .partC 2 1) := by
  induction n with
  | zero => simp [s5RepP21, s5OpsValid, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
  | succ k ih =>
    rcases ih with ⟨hv, hdf, hds, hdbw, hdbc, hbe, hce, hall⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, ⟨le_rfl, le_rfl⟩, hv⟩
    · change s5OpDF (.partC 2 1) + s5OpsDF (s5RepP21 k) = k + 1; rw [hdf]; simp [s5OpDF]; omega
    · change s5OpDS (.partC 2 1) + s5OpsDS (s5RepP21 k) = k + 1; rw [hds]; simp [s5OpDS]; omega
    · change s5OpDBW (.partC 2 1) + s5OpsDBW (s5RepP21 k) = 2 * (k + 1); rw [hdbw]; simp [s5OpDBW]; omega
    · change s5OpDBC (.partC 2 1) + s5OpsDBC (s5RepP21 k) = 0; rw [hdbc]; simp [s5OpDBC]
    · change s5OpBExt (.partC 2 1) + s5OpsBExt (s5RepP21 k) = 0; rw [hbe]; simp [s5OpBExt]
    · change s5OpCExt (.partC 2 1) + s5OpsCExt (s5RepP21 k) = Multiset.replicate (k + 1) 2
      rw [hce]; simp [s5OpCExt, Multiset.replicate_succ]
    · intro op hop; rcases List.mem_cons.mp hop with rfl | h; rfl; exact hall op h

private lemma s5_eq_repP21_of_all (L : List S5Op) (h : ∀ op ∈ L, op = .partC 2 1) :
    L = s5RepP21 L.length := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    have ha := h a (List.mem_cons_self ..)
    subst ha
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, s5RepP21, List.replicate_succ]
    exact congrArg (.partC 2 1 :: ·) hr

private lemma s5B2ToItem_eval (u : ℕ × ℕ × ℕ) (h2 : 2 ≤ u.1) :
    let it := s5B2ToItem u
    it.deg = u.1 ∧
    it.valid true ∧
    it.dF = u.2.1 + u.2.2 + 2 * min u.2.2 1 ∧
    it.ds = u.2.1 + u.2.2 ∧
    it.deg + it.dbw = u.1 + 2 * u.2.1 + min u.2.2 1 ∧
    it.bExt = (if 0 < u.2.2 then {2 * u.2.2 + 1} else 0) ∧
    it.cExt = Multiset.replicate (u.2.1 + u.2.2 + min u.2.2 1) 2 ∧
    (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = min u.2.2 1 := by
  rcases u with ⟨d, n, k⟩
  rcases s5RepP21_eval n with ⟨hvn, hdfn, hdsn, hdbwn, _, hben, hcen, halln⟩
  cases k with
  | zero =>
    refine ⟨rfl, ⟨h2, hvn⟩, by simp [s5B2ToItem, S5Item.dF, hdfn], by simp [s5B2ToItem, S5Item.ds, hdsn],
      by simp [s5B2ToItem, S5Item.dbw, hdbwn], by simp [s5B2ToItem, S5Item.bExt, hben],
      by simp [s5B2ToItem, S5Item.cExt, hcen], ?_⟩
    simp only [s5B2ToItem, Nat.zero_min, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro op hop; rw [halln op hop]; decide
  | succ h =>
    rcases s5RepP21_eval h with ⟨hvh, hdfh, hdsh, hdbwh, _, hbeh, hceh, _⟩
    have hmin1 : min (h + 1) 1 = 1 := min_eq_right (Nat.succ_le_succ (Nat.zero_le h))
    refine ⟨rfl, ⟨h2, rfl, hvh, hvn⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change s5OpDF (.loop12 (s5RepP21 h)) + s5OpsDF (s5RepP21 n) = n + (h + 1) + 2 * min (h + 1) 1
      simp only [s5OpDF, hdfh, hdfn, hmin1]; omega
    · change s5OpDS (.loop12 (s5RepP21 h)) + s5OpsDS (s5RepP21 n) = n + (h + 1)
      simp only [s5OpDS, hdsh, hdsn]; omega
    · change d + (s5OpDBW (.loop12 (s5RepP21 h)) + s5OpsDBW (s5RepP21 n)) = d + 2 * n + min (h + 1) 1
      simp only [s5OpDBW, hdbwn, hmin1]; omega
    · change s5OpBExt (.loop12 (s5RepP21 h)) + s5OpsBExt (s5RepP21 n) = if 0 < h + 1 then {2 * (h + 1) + 1} else 0
      simp only [s5OpBExt, hdbwh, hbeh, hben, add_zero, Multiset.cons_zero, Nat.succ_pos, ↓reduceIte]
      congr 1; omega
    · change s5OpCExt (.loop12 (s5RepP21 h)) + s5OpsCExt (s5RepP21 n) = Multiset.replicate (n + (h + 1) + min (h + 1) 1) 2
      simp only [s5OpCExt, hceh, hcen, hmin1]
      rw [← Multiset.singleton_add, ← Multiset.singleton_add,
        show ({2} : Multiset ℕ) = Multiset.replicate 1 2 from rfl,
        ← Multiset.replicate_add, ← Multiset.replicate_add, ← Multiset.replicate_add]
      congr 1; omega
    · simp only [s5B2ToItem, hmin1, List.filter_cons]
      have hge : 2 ≤ s5OpDF (.loop12 (s5RepP21 h)) := by simp only [s5OpDF, hdfh]; omega
      rw [if_pos (by simp [hge])]
      have hnil : (s5RepP21 n).filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
        List.filter_eq_nil_iff.mpr (fun op hop => by rw [halln op hop]; decide)
      simp [hnil]

private lemma s5B2Items_eval (bS : List (ℕ × ℕ × ℕ)) (h2 : ∀ u ∈ bS, 2 ≤ u.1) :
    let B := bS.map s5B2ToItem
    B.length = bS.length ∧
    B.map S5Item.deg = bS.map Prod.fst ∧
    (∀ it ∈ B, it.valid true) ∧
    s5ItemsDF B = (bS.map (fun u => u.2.1 + u.2.2 + 2 * min u.2.2 1)).sum ∧
    s5ItemsDS B = (bS.map (fun u => u.2.1 + u.2.2)).sum ∧
    s5ItemsWMs B = (bS.map (fun u => u.1 + 2 * u.2.1 + min u.2.2 1) : Multiset ℕ) ∧
    s5ItemsBExt B = (((bS.filter (fun u => decide (0 < u.2.2))).map (fun u => 2 * u.2.2 + 1) : List ℕ) : Multiset ℕ) ∧
    s5ItemsCExt B = Multiset.replicate (bS.map (fun u => u.2.1 + u.2.2 + min u.2.2 1)).sum 2 ∧
    ((B.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length =
      (bS.filter (fun u => decide (0 < u.2.2))).length := by
  induction bS with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsWMs, s5ItemsBExt, s5ItemsCExt]
  | cons u rest ih =>
    rcases s5B2ToItem_eval u (h2 u (List.mem_cons_self ..)) with ⟨hd, hv, hdf, hds, hwm, hbe, hce, hflt⟩
    rcases ih (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    refine ⟨by simp [i1], by simp [hd, i2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hr; exact hv; exact i3 it hr
    · change (s5B2ToItem u).dF + s5ItemsDF (rest.map s5B2ToItem) = _; rw [hdf, i4]; rfl
    · change (s5B2ToItem u).ds + s5ItemsDS (rest.map s5B2ToItem) = _; rw [hds, i5]; rfl
    · simp only [s5ItemsWMs, List.map_cons, ← Multiset.cons_coe, hwm] at i6 ⊢; exact congrArg _ i6
    · change (s5B2ToItem u).bExt + s5ItemsBExt (rest.map s5B2ToItem) = _
      rw [hbe, i7]
      by_cases hk : 0 < u.2.2
      · simp [hk, ← Multiset.cons_coe]
      · simp [hk]
    · change (s5B2ToItem u).cExt + s5ItemsCExt (rest.map s5B2ToItem) = _
      rw [hce, i8, ← Multiset.replicate_add]; rfl
    · simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, hflt, i9, List.filter_cons]
      by_cases hk : 0 < u.2.2
      · have : min u.2.2 1 = 1 := min_eq_right hk
        simp [hk, this]; omega
      · have : u.2.2 = 0 := by omega
        simp [this]

private lemma s5C2ToItem_eval (u : ℕ × List ℕ) (h2 : 2 ≤ u.1) :
    let it := s5C2ToItem u
    it.deg = u.1 ∧
    it.valid false ∧
    it.dF = (u.2.map (· + 2)).sum ∧
    it.ds = (u.2.map (· + 1)).sum ∧
    it.deg + it.dbc = u.1 + u.2.length ∧
    it.bExt = (u.2.map (fun h => 2 * h + 3) : Multiset ℕ) ∧
    it.cExt = Multiset.replicate (u.2.map (· + 1)).sum 2 ∧
    (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = u.2.length := by
  rcases u with ⟨d, hs⟩
  have haux : ∀ L : List ℕ,
      let ops := L.map (fun h => S5Op.pairC 3 2 (s5RepP21 h) [])
      s5OpsValid false ops ∧ s5OpsDF ops = (L.map (· + 2)).sum ∧ s5OpsDS ops = (L.map (· + 1)).sum ∧
      s5OpsDBC ops = L.length ∧ s5OpsBExt ops = (L.map (fun h => 2 * h + 3) : Multiset ℕ) ∧
      s5OpsCExt ops = Multiset.replicate (L.map (· + 1)).sum 2 ∧
      (ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = L.length := fun L => by
    induction L with
    | nil => simp [s5OpsValid, s5OpsDF, s5OpsDS, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    | cons h r ih =>
      rcases s5RepP21_eval h with ⟨hvh, hdfh, hdsh, hdbwh, _, hbeh, hceh, _⟩
      rcases ih with ⟨iv, idf, ids, idbc, ibe, ice, iflt⟩
      refine ⟨⟨rfl, ⟨le_rfl, by decide, hvh, trivial⟩, iv⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change s5OpDF (.pairC 3 2 (s5RepP21 h) []) + s5OpsDF (r.map (fun h => S5Op.pairC 3 2 (s5RepP21 h) [])) = (h + 2) + (r.map (· + 2)).sum
        rw [idf]; simp only [s5OpDF, hdfh, s5OpsDF, add_zero]; omega
      · change s5OpDS (.pairC 3 2 (s5RepP21 h) []) + s5OpsDS (r.map (fun h => S5Op.pairC 3 2 (s5RepP21 h) [])) = (h + 1) + (r.map (· + 1)).sum
        rw [ids]; simp only [s5OpDS, hdsh, s5OpsDS, add_zero]; omega
      · change s5OpDBC (.pairC 3 2 (s5RepP21 h) []) + s5OpsDBC (r.map (fun h => S5Op.pairC 3 2 (s5RepP21 h) [])) = r.length + 1
        rw [idbc]; simp only [s5OpDBC]; omega
      · change s5OpBExt (.pairC 3 2 (s5RepP21 h) []) + s5OpsBExt (r.map (fun h => S5Op.pairC 3 2 (s5RepP21 h) [])) =
          ((h :: r).map (fun h => 2 * h + 3) : Multiset ℕ)
        rw [ibe]
        simp only [s5OpBExt, hdbwh, hbeh, s5OpsBExt, add_zero, Multiset.cons_add, zero_add, List.map_cons, ← Multiset.cons_coe]
        congr 1; omega
      · change s5OpCExt (.pairC 3 2 (s5RepP21 h) []) + s5OpsCExt (r.map (fun h => S5Op.pairC 3 2 (s5RepP21 h) [])) =
          Multiset.replicate ((h :: r).map (· + 1)).sum 2
        rw [ice]
        simp only [s5OpCExt, s5OpsDBC, add_zero, hceh, s5OpsCExt, List.map_cons, List.sum_cons]
        rw [← Multiset.singleton_add, show ({2} : Multiset ℕ) = Multiset.replicate 1 2 from rfl,
          ← Multiset.replicate_add, ← Multiset.replicate_add]; congr 1; omega
      · simp only [List.map_cons, List.filter_cons, List.length_cons]
        have hge : 2 ≤ s5OpDF (.pairC 3 2 (s5RepP21 h) []) := by simp [s5OpDF, hdfh, s5OpsDF]
        rw [if_pos (by simp [hge]), List.length_cons, iflt]
  rcases haux hs with ⟨hv, hdf, hds, hdbc, hbe, hce, hflt⟩
  exact ⟨rfl, ⟨h2, hv⟩, hdf, hds, by simp [s5C2ToItem, S5Item.dbc, hdbc], hbe, hce, hflt⟩

private lemma s5C2Items_eval (cS : List (ℕ × List ℕ)) (h2 : ∀ u ∈ cS, 2 ≤ u.1) :
    let C := cS.map s5C2ToItem
    C.length = cS.length ∧
    C.map S5Item.deg = cS.map Prod.fst ∧
    (∀ it ∈ C, it.valid false) ∧
    s5ItemsDF C = (cS.map (fun u => (u.2.map (· + 2)).sum)).sum ∧
    s5ItemsDS C = (cS.map (fun u => (u.2.map (· + 1)).sum)).sum ∧
    s5ItemsCMs C = (cS.map (fun u => u.1 + u.2.length) : Multiset ℕ) ∧
    s5ItemsBExt C = ((cS.map (fun u => u.2.map (fun h => 2 * h + 3))).flatten : Multiset ℕ) ∧
    s5ItemsCExt C = Multiset.replicate (cS.map (fun u => (u.2.map (· + 1)).sum)).sum 2 ∧
    ((C.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length =
      (cS.map (fun u => u.2.length)).sum := by
  induction cS with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsCMs, s5ItemsBExt, s5ItemsCExt]
  | cons u rest ih =>
    rcases s5C2ToItem_eval u (h2 u (List.mem_cons_self ..)) with ⟨hd, hv, hdf, hds, hcm, hbe, hce, hflt⟩
    rcases ih (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) with ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩
    refine ⟨by simp [i1], by simp [hd, i2], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hr; exact hv; exact i3 it hr
    · change (s5C2ToItem u).dF + s5ItemsDF (rest.map s5C2ToItem) = _; rw [hdf, i4]; rfl
    · change (s5C2ToItem u).ds + s5ItemsDS (rest.map s5C2ToItem) = _; rw [hds, i5]; rfl
    · simp only [s5ItemsCMs, List.map_cons, ← Multiset.cons_coe, hcm] at i6 ⊢; exact congrArg _ i6
    · change (s5C2ToItem u).bExt + s5ItemsBExt (rest.map s5C2ToItem) = _
      rw [hbe, i7]; simp only [List.map_cons, List.flatten_cons, Multiset.coe_add]
    · change (s5C2ToItem u).cExt + s5ItemsCExt (rest.map s5C2ToItem) = _
      rw [hce, i8, ← Multiset.replicate_add]; rfl
    · simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, hflt, i9, List.sum_cons]

private lemma s5C2Clean_eval (cD : List ℕ) (h2 : ∀ x ∈ cD, 2 ≤ x) :
    let C := cD.map (fun x => S5Item.mk x [])
    C.length = cD.length ∧
    C.map S5Item.deg = cD ∧
    (∀ it ∈ C, it.valid false ∧ it.ops = []) ∧
    s5ItemsDF C = 0 ∧ s5ItemsDS C = 0 ∧ s5ItemsBExt C = 0 ∧ s5ItemsCExt C = 0 ∧
    s5ItemsCMs C = (cD : Multiset ℕ) := by
  induction cD with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsBExt, s5ItemsCExt, s5ItemsCMs]
  | cons x r ih =>
    rcases ih (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) with ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    refine ⟨by simp [i1], by simp [i2], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro it hit; rcases List.mem_cons.mp hit with rfl | hr
      · exact ⟨⟨h2 x (List.mem_cons_self ..), trivial⟩, rfl⟩
      · exact i3 it hr
    · change 0 + s5ItemsDF _ = 0; rw [i4]
    · change 0 + s5ItemsDS _ = 0; rw [i5]
    · change 0 + s5ItemsBExt _ = 0; rw [i6]; simp
    · change 0 + s5ItemsCExt _ = 0; rw [i7]; simp
    · simp only [s5ItemsCMs, List.map_cons, S5Item.dbc, s5OpsDBC, add_zero, ← Multiset.cons_coe] at i8 ⊢
      exact congrArg _ i8

private def s5ItemToB2 (it : S5Item) : ℕ × ℕ × ℕ :=
  match it.ops with
  | .loop12 ws :: rest => (it.deg, rest.length, ws.length + 1)
  | ops => (it.deg, ops.length, 0)

private def s5ItemToC2 (it : S5Item) : ℕ × List ℕ :=
  (it.deg, it.ops.map (fun | .pairC _ _ ws _ => ws.length | _ => 0))

private def s5B2Shape (it : S5Item) : Prop :=
  (∀ op ∈ it.ops, op = .partC 2 1) ∨
    ∃ h n, it.ops = .loop12 (s5RepP21 h) :: s5RepP21 n

private def s5C2Shape (it : S5Item) : Prop :=
  ∀ op ∈ it.ops, ∃ h, op = .pairC 3 2 (s5RepP21 h) []

private lemma s5B2_roundtrip (it : S5Item) (h : s5B2Shape it) :
    s5B2ToItem (s5ItemToB2 it) = it := by
  rcases it with ⟨d, ops⟩
  rcases h with hall | ⟨h, n, rfl⟩
  · have heq := s5_eq_repP21_of_all ops hall
    cases ops with
    | nil => rfl
    | cons op rest =>
      have hop := hall op (List.mem_cons_self ..)
      subst hop
      simp only [s5ItemToB2, s5B2ToItem, S5Item.mk.injEq, true_and]
      exact heq.symm
  · simp [s5ItemToB2, s5B2ToItem, s5RepP21]

private lemma s5C2_roundtrip (it : S5Item) (h : s5C2Shape it) :
    s5C2ToItem (s5ItemToC2 it) = it := by
  rcases it with ⟨d, ops⟩
  simp only [s5ItemToC2, s5C2ToItem, S5Item.mk.injEq, true_and, List.map_map]
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    rcases h op (List.mem_cons_self ..) with ⟨k, rfl⟩
    simp only [List.map_cons, Function.comp_def, s5RepP21, List.length_replicate]
    exact congrArg _ (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))


private lemma s5_stage1_setup_core_p21 {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card) (hrc : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hb_ge3 : ∃ x ∈ b, 3 ≤ x)
    (hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3)
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·)) :
    let M := bL.length
    let st := (cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)
    let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
    ∃ (b1 c_in : List S5Item) (co1 : List ℕ) (b₁_fin sr1 : ℕ),
      3 ≤ M ∧
      b1.length = M ∧ c_in.length = M ∧
      c_in.map S5Item.deg = cL.take M ∧
      List.Pairwise s5LexItems b1 ∧ (∀ it ∈ b1, it.valid true) ∧
      (∀ hne : b1 ≠ [], 3 ≤ (b1.head hne).deg) ∧
      List.Pairwise s5LexItems c_in ∧ (∀ it ∈ c_in, it.valid false ∧ it.ops = []) ∧
      (∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg) ∧
      (∀ h2 : 1 < c_in.length, 4 ≤ (c_in[0]'(by omega)).deg ∨ 3 ≤ (c_in[1]'h2).deg) ∧
      List.Pairwise (· ≥ ·) co1 ∧
      (∀ y ∈ co1, 2 ≤ y ∧ ∀ z ∈ c_in, y ≤ z.deg) ∧
      1 ≤ b₁_fin ∧ 1 ≤ c.count 1 ∧
      (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + co1.length + c.count 1 ∧
      (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + co1.sum + c.count 1 ∧
      p + q + t = (2 * M + 1) + s5ItemsDF b1 + b₁_fin + c.count 1 + co1.length ∧
      d = p + q + t + sr1 + s5ItemsDS b1 ∧
      s5ItemsDF c_in = 0 ∧ s5ItemsDS c_in = 0 ∧
      (∀ it ∈ b1, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧
        ∀ z ∈ c_in, y ≤ z.deg) ∧
      (∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨
        ∀ hne : c_in ≠ [], 2 * it.dF ≤ s5ItemsDF b1 + ((c_in.getLast hne).deg - 1)) ∧
      sr1 + 3 ≤ M + co1.length + c.count 1 ∧
      ((∀ hne : c_in ≠ [], (c_in.getLast hne).deg ≤ 3) → sr1 + 3 ≤ M + b₁_fin) ∧
      (co1 = [] ∨ sr1 = 0 ∨
        ∀ hne : b1 ≠ [],
          ((b1.head hne).deg = 3 ∨ (b1.head hne).deg = 4) ∧
          (∀ z ∈ b1.tail, z.deg ≤ 3) ∧
          ((b1.head hne).deg = 4 → 0 < (b1.head hne).dF) ∧
          (∀ z ∈ b1.tail, z.deg = 3 → z.dF ≤ (b1.head hne).dF)) ∧
      st.2.1 = sr1 ∧ st.2.2 = co1.length ∧
      (∀ z, z ∈ st.1 ↔ ∃ it ∈ b1, z = (it.deg, it.dF)) ∧
      (∀ hne : b1 ≠ [], (b1.head hne).dF = u0) ∧
      ((st.1 : Multiset (ℕ × ℕ)) = (b1 : Multiset S5Item).map (fun it => (it.deg, it.dF))) ∧
      (∀ hne : b1 ≠ [], (b1.head hne).deg = (st.1.headD (3, 0)).1) ∧
      ((∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1) →
        ∀ z ∈ b1, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b1, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) ∧
      ((∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr1 + s5ItemsDS b1 + s5ItemsDS c_in) 1 ∧
        fullCycleType y = s5ItemsWMs b1 + s5ItemsBExt b1 + s5ItemsBExt c_in + Multiset.replicate b₁_fin 1 ∧
        fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + (co1 : Multiset ℕ) + Multiset.replicate (c.count 1) 1 ∧
        x * y * z = 1 ∧ Transitive x y z) →
       ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z) := by
  intro M st u0
  rcases s5_desc_branch_facts hb hbL_ms with ⟨hbL_len, hbL_ge2, hb_split, hbL_sum, hb_card⟩
  rcases s5_desc_branch_facts hc hcL_ms with ⟨hcL_len, hcL_ge2, hc_split, hcL_sum, hc_card⟩
  have hM3 : 3 ≤ M := by dsimp only [M]; rw [hbL_len]; exact hbr3
  have hMcL : M ≤ cL.length := by dsimp only [M]; rw [hbL_len, hcL_len]; exact hrc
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
  have hc_in_nu3 : 4 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) ∨
      3 ≤ c_in_nat[1]'(by clear * - hM3 hc_in_len; omega) := by
    have h0 : c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) = cL[0]'(by clear * - hM3 hMcL; omega) := by simp [c_in_nat]
    have h1 : c_in_nat[1]'(by clear * - hM3 hc_in_len; omega) = cL[1]'(by clear * - hM3 hMcL; omega) := by simp [c_in_nat]
    rw [h0, h1]
    rcases hc_nu3 with ⟨y, hy, hy4⟩ | h3
    · left
      have hy_in : y ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
      rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
      cases i with | zero => exact hy4 | succ m =>
        exact le_trans hy4 (list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
    · right
      have hcnt : 2 ≤ cL.count 3 := by
        have h1' : (cL : Multiset ℕ).count 3 = cL.count 3 := Multiset.coe_count 3 cL
        rw [← h1', hcL_ms, Multiset.count_filter]; simp [h3]
      by_contra hlt
      have hdrop_lt : ∀ z ∈ cL.drop 1, z < 3 := fun z hz => by
        rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
        rw [List.getElem_drop]
        cases j with
        | zero => simpa using hlt
        | succ m =>
          have hle := list_pairwise_ge_getElem hcL_pw (i := 1) (j := 1 + (m + 1)) (by omega)
            (by rw [List.length_drop] at hj; omega)
          omega
      have hcl_ne : cL ≠ [] := by intro h; rw [h] at hMcL; simp at hMcL; omega
      have hcnt_d : cL.tail.count 3 = 0 := by
        rw [← List.drop_one, List.count_eq_zero]; intro hm; exact absurd (hdrop_lt 3 hm) (by omega)
      have hsp : cL.count 3 = (cL.head hcl_ne :: cL.tail).count 3 := by rw [List.cons_head_tail hcl_ne]
      rw [hsp, List.count_cons, hcnt_d] at hcnt
      split_ifs at hcnt <;> omega
  have hc_in0_ge3 : 3 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) := by
    rcases hc_in_nu3 with h4 | h3
    · omega
    · exact le_trans h3 (list_pairwise_ge_getElem hc_in_pw (i := 0) (j := 1) (by omega) (by clear * - hM3 hc_in_len; omega))
  let b_s1_init : List (ℕ × List (ℕ × ℕ)) := bL.map (fun x => (x, []))
  have hbs1_len : b_s1_init.length = M := by simp [b_s1_init, M]
  have hbs1_pw : List.Pairwise s5LexStage1 b_s1_init := by
    dsimp only [b_s1_init]; rw [List.pairwise_map]
    exact hbL_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, attDF]; omega)
  have hbs1_map1 : b_s1_init.map Prod.fst = bL := by simp [b_s1_init, Function.comp_def]
  have hbs1_zero_att : ∀ it ∈ b_s1_init, it.2 = [] := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, _, rfl⟩; rfl
  rcases s5_attach_first_loop_sim co_init.length (M := M) (c₁ := c₁) (Y_top := Y_top) (c_in_sum := c_in_nat.sum)
      b_s1_init co_init b₁ s rfl hM3 hc1 hbs1_len hbs1_pw
      (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hbL_ge2 x hx, fun _ hp => by simp at hp⟩)
      (fun hne => by rw [List.head_eq_getElem hne]; simp only [b_s1_init, List.getElem_map]; exact hbL0_ge3)
      hco_pw hco_bd hcin_lb (by rw [hbs1_map1]; exact hsum1_init) (by rw [hbs1_map1]; exact hsum2_init)
      (fun _ => Or.inr hsrb_init) hsrc_init (fun _ => hsrb_init)
      (fun it hit p hp => by rw [hbs1_zero_att it hit] at hp; simp at hp)
      (fun it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF]))
      (fun _ it hit _ => Or.inl (by simp [hbs1_zero_att it hit, attDF])) with
    ⟨b_fin_raw, co1, b₁_fin, sr1, hf_len, hf_pw, hf_all, hf_hd, hcf_pw, hcf_bd,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, _, hf_src, hf_Y3, hf_att, hf_d2, hf_bd2, _, hf_b1pos, hf_term, hf_fold⟩
  have hmap_init : b_s1_init.map (fun r => (r.1, attDF r.2)) = bL.map (·, 0) := by
    simp [b_s1_init, attDF]
  have hst_eq : st = (b_fin_raw.map (fun r => (r.1, attDF r.2)), sr1, co1.length) := by
    dsimp only [st]; change co_init.foldl stage1Step (bL.map (·, 0), s, 0) = _
    rw [← hmap_init]; exact hf_fold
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
  have hcin_hd : ∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg := fun hne => by
    rw [List.head_eq_getElem hne]; simp only [c_in, List.getElem_map]; exact hc_in0_ge3
  have hcin_last : ∀ hne : c_in ≠ [], (c_in.getLast hne).deg = Y_top := fun hne => by
    rw [List.getLast_eq_getElem hne]; simp only [c_in, List.getElem_map, Y_top, hcin_len]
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
    ⟨hb1_len_u, hb1_ms_u, hb1_lex, hb1_dsum, hb1_df, hb1_ds, hb1_wms, _, hb1_bext, hb1_cext, hb1_hd_deg, hb1_hd_u0⟩
  have hb1_len : b1.length = M := by dsimp only [b1]; rw [hb1_len_u, hb1u_len, hf_len]
  have hb1_mem : ∀ it, it ∈ b1 ↔ ∃ raw ∈ b_fin_raw, it = s5S1ToItem raw := fun it => by
    dsimp only [b1]; rw [← Multiset.mem_coe, hb1_ms_u, Multiset.mem_coe]
    simp only [b1_unsort, List.mem_map, eq_comm]
  have hb1_all : ∀ it ∈ b1, it.valid true := fun it hit => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩; exact (s5S1ToItem_props r).2.2.1.mpr (hf_all r hr)
  have hb1u_hd_eq : b1_unsort.head hb1u_ne = s5S1ToItem (b_fin_raw.head hbf_raw_ne) := by
    dsimp only [b1_unsort]; exact List.head_map hb1u_ne
  have hb1_hd_deg_raw : ∀ hne : b1 ≠ [], (b1.head hne).deg = (b_fin_raw.head hbf_raw_ne).1 := fun hne => by
    rw [List.head_eq_getElem hne]
    simpa [b1, hb1u_hd_eq, (s5S1ToItem_props _).1] using hb1_hd_deg
  have hb1_hd : ∀ hne : b1 ≠ [], 3 ≤ (b1.head hne).deg := fun hne => by
    rw [hb1_hd_deg_raw hne]; exact hf_hd hbf_raw_ne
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
  have hc_ms_back : s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + (co1 : Multiset ℕ) + Multiset.replicate c₁ 1 = c := by
    rw [hcin_cms, hb1_cext, hb1u_cext, hcin_cext0, add_zero, hc_split, ← hc_sp_list, ← Multiset.coe_add]
    have hco_eq : (b_fin_raw.map (fun it => attC it.2)).sum + (co1 : Multiset ℕ) = (co_init : Multiset ℕ) := by
      rw [hinit_c, add_zero] at hf_c; rw [add_comm]; exact hf_c
    rw [add_assoc (c_in_nat : Multiset ℕ), hco_eq]
  have hsum1_1 : (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + co1.length + c₁ := by
    rw [hb1_dsum, hb1u_deg]; exact hf_s1
  have hsum2_1 : (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + co1.sum + c₁ := by
    rw [hb1_dsum, hb1u_deg, hcin_deg]; exact hf_s2
  have hdf_b1_eq : s5ItemsDF b1 + b₁_fin + co1.length = b₁ + co_init.length := by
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
    have hcard_c : co1.length + (b_fin_raw.map (fun it => it.2.length)).sum = co_init.length := by
      have h1 := congrArg Multiset.card hf_c
      rw [hinit_c, add_zero, Multiset.card_add, Multiset.coe_card, Multiset.coe_card] at h1
      have h2 : ((b_fin_raw.map (fun it => attC it.2)).sum).card = (b_fin_raw.map (fun it => it.2.length)).sum := by
        clear * - ; induction b_fin_raw with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]; simp [attC]
      rw [h2] at h1; exact h1
    rw [hb1_df, hb1u_df, hsum_df]; rw [hinit_b1, add_zero] at hf_b1; clear * - hf_b1 hcard_c; omega
  have hsum_f_1 : p + q + t = (2 * M + 1) + s5ItemsDF b1 + b₁_fin + c₁ + co1.length := by
    clear * - hsum_f_init hdf_b1_eq; omega
  have hd_1 : d = p + q + t + sr1 + s5ItemsDS b1 := by clear * - hdA hsr_ds_eq; omega
  have hcin_geY_item : ∀ z ∈ c_in, Y_top ≤ z.deg := fun z hz => by
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hc_in_geY x hx
  have hops_bd : ∀ it ∈ b1, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k ∧ 1 ≤ k ∧ k ≤ y - 1 ∧ ∀ z ∈ c_in, y ≤ z.deg := fun it hit op hop => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hop with ⟨pr, hpr, rfl⟩
    have hval := (hf_all r hr).2 pr hpr
    have hle := (hf_att r hr pr hpr).1
    exact ⟨pr.1, pr.2, rfl, hval.1, hval.2, fun z hz => le_trans hle (hcin_geY_item z hz)⟩
  have hdeg2_Y : ∀ it ∈ b1, it.deg = 2 → it.dF = 0 ∨
      ∀ hne : c_in ≠ [], 2 * it.dF ≤ s5ItemsDF b1 + ((c_in.getLast hne).deg - 1) := fun it hit hd2 => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    have hr1 : r.1 = 2 := hd2
    rcases hf_d2 r hr hr1 with h0 | ⟨pr, hpr, h2le⟩
    · left; rw [(s5S1ToItem_props r).2.2.2.1]; exact h0
    · right; intro hne
      have hval := (hf_all r hr).2 pr hpr
      have hle := (hf_att r hr pr hpr).1
      rw [(s5S1ToItem_props r).2.2.2.1, hb1_df, hb1u_df, hcin_last hne]
      omega
  have hstop_cond : co1 = [] ∨ sr1 = 0 ∨
      ∀ hne : b1 ≠ [],
        ((b1.head hne).deg = 3 ∨ (b1.head hne).deg = 4) ∧
        (∀ z ∈ b1.tail, z.deg ≤ 3) ∧
        ((b1.head hne).deg = 4 → 0 < (b1.head hne).dF) ∧
        (∀ z ∈ b1.tail, z.deg = 3 → z.dF ≤ (b1.head hne).dF) := by
    rcases hf_term with hnil | h0 | hstop
    · exact Or.inl hnil
    · exact Or.inr (Or.inl h0)
    · right; right; intro hne
      have hhd_deg := hb1_hd_deg_raw hne
      have hterm := hstop hbf_raw_ne
      rcases hterm with h3 | ⟨h4, htl3, hpos, hdom⟩
      · have hb1_le3 : ∀ z ∈ b1, z.deg ≤ 3 := fun z hz => by
          rcases (hb1_mem z).mp hz with ⟨r, hr, rfl⟩
          rw [(s5S1ToItem_props r).1]
          rcases list_head_rel_of_pairwise hf_pw hbf_raw_ne hr with heq | hrel
          · rw [heq, h3]
          · dsimp only [s5LexStage1] at hrel; omega
        refine ⟨Or.inl (by rw [hhd_deg, h3]), fun z hz => hb1_le3 z (List.mem_of_mem_tail hz),
          fun h => by omega, fun z hz hz3 => ?_⟩
        rcases List.exists_cons_of_ne_nil hne with ⟨a, tl, hb1eq⟩
        have hb1_lex' : List.Pairwise s5LexItems b1 := hb1_lex
        rw [hb1eq] at hb1_lex' hz
        have hrel := (List.pairwise_cons.mp hb1_lex').1 z hz
        simp only [hb1eq, List.head_cons] at hhd_deg ⊢
        dsimp only [s5LexItems] at hrel; omega
      · have huniq4 : ∀ r ∈ b_fin_raw, r.1 = 4 → r = b_fin_raw.head hbf_raw_ne := fun r hr hr4 => by
          rcases List.exists_cons_of_ne_nil hbf_raw_ne with ⟨a, tl, hbeq⟩
          have hhd_a : b_fin_raw.head hbf_raw_ne = a := by simp [hbeq]
          rw [hhd_a]; rw [hbeq] at hr htl3; rcases List.mem_cons.mp hr with rfl | hmem
          · rfl
          · have := htl3 r hmem; omega
        have hhd_eq_raw : b1.head hne = s5S1ToItem (b_fin_raw.head hbf_raw_ne) := by
          rcases (hb1_mem (b1.head hne)).mp (List.head_mem hne) with ⟨r, hr, heq⟩
          have hr4 : r.1 = 4 := by rw [← (s5S1ToItem_props r).1, ← heq, hhd_deg, h4]
          rw [heq, huniq4 r hr hr4]
        have htl_mem_raw : ∀ z ∈ b1.tail, ∃ r ∈ b_fin_raw.tail, z = s5S1ToItem r := fun z hz => by
          have hms : (b1.tail : Multiset S5Item) = (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) := by
            have h1 : (b1.head hne) ::ₘ (b1.tail : Multiset S5Item) = (b1 : Multiset S5Item) := by
              simpa only [Multiset.cons_coe] using congrArg ((↑) : List S5Item → Multiset S5Item) (List.cons_head_tail hne)
            have h2 : s5S1ToItem (b_fin_raw.head hbf_raw_ne) ::ₘ (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) =
                (b1_unsort : Multiset S5Item) := by
              have hcons : s5S1ToItem (b_fin_raw.head hbf_raw_ne) :: b_fin_raw.tail.map s5S1ToItem = b1_unsort := by
                dsimp only [b1_unsort]; rw [← List.map_cons, List.cons_head_tail hbf_raw_ne]
              simpa only [Multiset.cons_coe] using congrArg ((↑) : List S5Item → Multiset S5Item) hcons
            rw [← hhd_eq_raw] at h2
            have h3 : (b1.head hne) ::ₘ (b1.tail : Multiset S5Item) =
                (b1.head hne) ::ₘ (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) := by
              rw [h1, hb1_ms_u, h2]
            exact (Multiset.cons_inj_right _).mp h3
          have hm : z ∈ (b_fin_raw.tail.map s5S1ToItem : Multiset S5Item) := by rw [← hms]; exact Multiset.mem_coe.mpr hz
          rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨r, hr, rfl⟩
          exact ⟨r, hr, rfl⟩
        refine ⟨Or.inr (by rw [hhd_deg, h4]),
          fun z hz => by rcases htl_mem_raw z hz with ⟨r, hr, rfl⟩; rw [(s5S1ToItem_props r).1]; exact htl3 r hr,
          fun _ => by rw [hhd_eq_raw, (s5S1ToItem_props _).2.2.2.1]; exact hpos,
          fun z hz hz3 => by
            rcases htl_mem_raw z hz with ⟨r, hr, rfl⟩
            rw [hhd_eq_raw, (s5S1ToItem_props r).2.2.2.1, (s5S1ToItem_props (b_fin_raw.head hbf_raw_ne)).2.2.2.1]
            exact hdom r hr hz3⟩
  have hst1_eq : st.1 = b1_unsort.map (fun it => (it.deg, it.dF)) := by
    rw [hst_eq]; dsimp only [b1_unsort]; rw [List.map_map]
    exact List.map_congr_left (fun r _ => by simp only [Function.comp_apply, (s5S1ToItem_props r).1, (s5S1ToItem_props r).2.2.2.1])
  have hst1_mem : ∀ z, z ∈ st.1 ↔ ∃ it ∈ b1, z = (it.deg, it.dF) := fun z => by
    rw [hst1_eq, List.mem_map]; constructor
    · rintro ⟨it, hit, rfl⟩
      exact ⟨it, Multiset.mem_coe.mp (hb1_ms_u.symm ▸ Multiset.mem_coe.mpr hit), rfl⟩
    · rintro ⟨it, hit, rfl⟩
      exact ⟨it, Multiset.mem_coe.mp (hb1_ms_u ▸ Multiset.mem_coe.mpr hit), rfl⟩
  have hu0_eq : ∀ hne : b1 ≠ [], (b1.head hne).dF = u0 := fun hne => by
    rw [List.head_eq_getElem hne]
    have hhd_d : (st.1.headD (3, 0)).1 = (b1_unsort.head hb1u_ne).deg := by
      rw [hst1_eq]
      rcases List.exists_cons_of_ne_nil hb1u_ne with ⟨a, r, hbu⟩
      simp [hbu]
    dsimp only [u0]; rw [hhd_d, hst1_eq]; exact hb1_hd_u0
  have hst1_ms : (st.1 : Multiset (ℕ × ℕ)) = (b1 : Multiset S5Item).map (fun it => (it.deg, it.dF)) := by
    rw [hst1_eq, ← Multiset.map_coe, ← hb1_ms_u]
  have hb1_hd_eq_st : ∀ hne : b1 ≠ [], (b1.head hne).deg = (st.1.headD (3, 0)).1 := fun hne => by
    rw [hst1_eq, List.head_eq_getElem hne]
    rcases List.exists_cons_of_ne_nil hb1u_ne with ⟨a, r, hbu⟩
    have hhd_u : b1_unsort.head hb1u_ne = a := by simp [hbu]
    have h1 := hb1_hd_deg; rw [hhd_u] at h1
    change (s5SortItems b1_unsort)[0].deg = _
    rw [h1]; simp [hbu]
  have hb1_d2_le1 : (∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1) →
      ∀ z ∈ b1, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b1, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1 := fun h1 z hz hz2 => by
    have h1r : ∀ r ∈ b_fin_raw, ∀ p ∈ r.2, p.1 - p.2 = 1 := fun r hr p hp =>
      h1 (s5S1ToItem r) ((hb1_mem _).mpr ⟨r, hr, rfl⟩) (S5Op.partC p.1 p.2) (List.mem_map_of_mem hp)
    rcases (hb1_mem z).mp hz with ⟨r, hr, rfl⟩
    rw [(s5S1ToItem_props r).2.2.2.1]
    rcases hf_bd2 h1r r hr hz2 with h0 | ⟨w, hw, hw3, hwle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨s5S1ToItem w, (hb1_mem _).mpr ⟨w, hw, rfl⟩,
        by rw [(s5S1ToItem_props w).1]; exact hw3, by rw [(s5S1ToItem_props w).2.2.2.1]; exact hwle⟩
  refine ⟨b1, c_in, co1, b₁_fin, sr1, hM3, hb1_len, hcin_len, hcin_deg, hb1_lex, hb1_all, hb1_hd,
    hcin_lex, hcin_all, hcin_hd, fun h2 => by simpa [c_in] using hc_in_nu3,
    hcf_pw, fun y hy => ⟨(hcf_bd y hy).1, fun z hz => le_trans (hcf_bd y hy).2 (hcin_geY_item z hz)⟩,
    hf_b1pos hb1, hc1, hsum1_1, hsum2_1, hsum_f_1, hd_1, hcin_df0, hcin_ds0,
    hops_bd, hdeg2_Y, hf_src, fun hY => hf_Y3 (by
      have hne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
      have := hY hne; rw [hcin_last hne] at this; exact this),
    hstop_cond, by rw [hst_eq], by rw [hst_eq], hst1_mem, hu0_eq, hst1_ms, hb1_hd_eq_st, hb1_d2_le1, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, by rw [hy, hb_ms_back], by rw [hz, hc_ms_back], hxyz, htr⟩
  rw [hcin_ds0, add_zero, hsr_ds_eq] at hx
  rw [hx, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]



private lemma s5_b4_looped12_loop_sim_p21 :
    ∀ (n : ℕ) {c₁ : ℕ} (b_cur c_in : List S5Item) (co : List ℕ) (b₁ sr : ℕ) (d3 : List ℕ),
      co.length = n → (hM3 : 3 ≤ b_cur.length) → 1 ≤ b₁ → 1 ≤ c₁ → c_in.length = b_cur.length →
      List.Pairwise s5LexItems b_cur → (∀ it ∈ b_cur, it.valid true) →
      (∀ hne : b_cur ≠ [], (b_cur.head hne).deg = 3 ∨ (b_cur.head hne).deg = 4) →
      (∀ z ∈ b_cur.tail, z.deg ≤ 3) →
      (∀ hne : b_cur ≠ [], ∀ z ∈ b_cur.tail, z.deg = 3 → z.dF ≤ (b_cur.head hne).dF) →
      List.Pairwise s5LexItems c_in → (∀ it ∈ c_in, it.valid false ∧ it.ops = []) →
      (∀ hne : c_in ≠ [], 3 ≤ (c_in.head hne).deg) →
      1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 →
      List.Pairwise (· ≥ ·) co → (∀ y ∈ co, 2 ≤ y ∧ ∀ z ∈ c_in, y ≤ z.deg) →
      (b_cur.map S5Item.deg).sum = (2 * b_cur.length + 1) + sr + co.length + c₁ →
      (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + co.sum + c₁ →
      List.Pairwise (· ≤ ·) d3 →
      (d3 : Multiset ℕ) = ((b_cur.filter (fun it => it.deg == 3)).map S5Item.dF : List ℕ) →
      (∀ it ∈ b_cur, s5B2Shape it ∧ (3 ≤ it.deg → ∀ op ∈ it.ops, op = .partC 2 1)) →
      let cap := (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1
      let stp := if sr ≤ cap then 0 else min co.length (sr - cap)
      ∃ (b_fin c_fin : List S5Item) (co_fin : List ℕ) (sr_fin : ℕ),
        3 ≤ b_fin.length ∧ c_fin.length = b_fin.length ∧ b_fin.length = b_cur.length - stp ∧
        co_fin.length = co.length - stp ∧ sr_fin = sr - stp ∧
        List.Pairwise s5LexItems b_fin ∧ (∀ it ∈ b_fin, it.valid true) ∧
        (∀ hne : b_fin ≠ [], (b_fin.head hne).deg = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).deg ∧
          (b_fin.head hne).dF = (b_cur.head (by intro h; rw [h] at hM3; simp at hM3)).dF) ∧
        (∀ z ∈ b_fin.tail, z.deg ≤ 3) ∧
        (∀ hne : b_fin ≠ [], ∀ z ∈ b_fin.tail, z.deg = 3 → z.dF ≤ (b_fin.head hne).dF) ∧
        List.Pairwise s5LexItems c_fin ∧ (∀ it ∈ c_fin, it.valid false ∧ it.ops = []) ∧
        (∀ hne : c_fin ≠ [], 3 ≤ (c_fin.head hne).deg) ∧
        (c_fin.tail.filter (fun it => 3 ≤ it.deg)).length = (c_in.tail.filter (fun it => 3 ≤ it.deg)).length ∧
        (c_fin.headD ⟨3, []⟩).deg = (c_in.headD ⟨3, []⟩).deg ∧
        List.Pairwise (· ≥ ·) co_fin ∧ (∀ y ∈ co_fin, 2 ≤ y ∧ ∀ z ∈ c_fin, y ≤ z.deg) ∧
        (b_fin.map S5Item.deg).sum = (2 * b_fin.length + 1) + sr_fin + co_fin.length + c₁ ∧
        (b_fin.map S5Item.deg).sum + b₁ = (c_fin.map S5Item.deg).sum + co_fin.sum + c₁ ∧
        s5ItemsWMs b_fin + s5ItemsBExt b_fin = s5ItemsWMs b_cur + s5ItemsBExt b_cur ∧
        s5ItemsCMs c_fin + (co_fin : Multiset ℕ) + s5ItemsCExt b_fin =
          s5ItemsCMs c_in + (co : Multiset ℕ) + s5ItemsCExt b_cur ∧
        sr_fin + s5ItemsDS b_fin = sr + s5ItemsDS b_cur ∧
        s5ItemsDF b_fin = s5ItemsDF b_cur + 3 * stp ∧
        (∀ it ∈ c_fin, it ∈ c_in) ∧ (∀ it ∈ b_fin, 3 ≤ it.deg → it ∈ b_cur) ∧
        (1 ≤ sr → 1 ≤ sr_fin) ∧
        (∀ it ∈ b_fin, it.deg = 2 →
          it ∈ b_cur ∨
            ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
              3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b_fin + 6 ∧
              (∀ z ∈ b_fin, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
              (∀ op ∈ ops_rest, ∃ u ∈ b_cur, 3 ≤ u.deg ∧ op ∈ u.ops) ∧
              s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧
              (∀ hne : b_fin ≠ [], s5OpsDF ops_rest ≤ (b_fin.head hne).dF)) ∧
        (∀ hne1 : c_in ≠ [], (c_in.getLast hne1).deg = 2 → ∀ hne2 : c_fin ≠ [], (c_fin.getLast hne2).deg = 2) ∧
        (∀ hne1 : b_cur ≠ [], ((b_cur.getLast hne1).deg = 2 ∨ 0 < stp) →
          ∀ hne2 : b_fin ≠ [], (b_fin.getLast hne2).deg = 2) ∧
        (co_fin = [] ∨ sr_fin ≤ cap) ∧
        ((∀ it ∈ b_cur, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) →
          (((b_fin.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
            (((b_cur.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length + stp) ∧
        (stp = 0 → b_fin = b_cur) ∧
        (0 < stp → ∃ it ∈ b_fin, it.deg = 2 ∧ ∃ op ∈ it.ops, 3 ≤ s5OpDF op) ∧
        2 * stp ≤ d3.length ∧
        s5MaxDeg2DF b_fin = max (s5MaxDeg2DF b_cur)
          (if stp = 0 then 0 else 3 + d3.getD (2 * stp - 2) 0 + d3.getD (2 * stp - 1) 0) ∧
        ((∃ it ∈ b_fin, it.deg = 2) ↔ 0 < stp ∨ ∃ it ∈ b_cur, it.deg = 2) ∧
        (∀ it ∈ b_fin, s5B2Shape it ∧ (3 ≤ it.deg → ∀ op ∈ it.ops, op = .partC 2 1)) := by
  intro n; induction n with
  | zero =>
    intro c₁ b_cur c_in co b₁ sr d3 hlen hM3 _ _ hclen hbpw hb_all hb0 hb_tl3 hb0_dom
      hcpw hc_all hc0 hc_nu3 hcopw hco_bd hsum1 hsum2 _ _ hb_shape
    have hco_nil : co = [] := List.eq_nil_of_length_eq_zero hlen
    subst hco_nil
    simp only [List.length_nil, Nat.zero_min, ite_self, Nat.sub_zero, mul_zero, add_zero, ↓reduceIte,
      Nat.max_zero, Nat.not_lt_zero, false_or, or_false]
    exact ⟨b_cur, c_in, [], sr, hM3, hclen, rfl, rfl, rfl, hbpw, hb_all,
      fun _ => ⟨rfl, rfl⟩, hb_tl3, hb0_dom, hcpw, hc_all, hc0, rfl, rfl, hcopw, hco_bd,
      hsum1, hsum2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h, id,
      fun _ hit _ => Or.inl hit, fun _ h _ => h, fun _ h _ => h,
      Or.inl rfl, fun _ => rfl, fun _ => rfl, False.elim, Nat.zero_le _, rfl, Iff.rfl, hb_shape⟩
  | succ n ih =>
    intro c₁ b_cur c_in co b₁ sr d3 hlen hM3 hb1 hc1 hclen hbpw hb_all hb0 hb_tl3 hb0_dom
      hcpw hc_all hc0 hc_nu3 hcopw hco_bd hsum1 hsum2 hd3_pw hd3_ms hb_shape
    set cap := (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1
    by_cases hstop : sr ≤ cap
    · simp only [hstop, ↓reduceIte, Nat.sub_zero, mul_zero, add_zero, Nat.max_zero, Nat.not_lt_zero, false_or, or_false]
      exact ⟨b_cur, c_in, co, sr, hM3, hclen, rfl, rfl, rfl, hbpw, hb_all,
        fun _ => ⟨rfl, rfl⟩, hb_tl3, hb0_dom, hcpw, hc_all, hc0, rfl, rfl, hcopw, hco_bd,
        hsum1, hsum2, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h, id,
        fun _ hit _ => Or.inl hit, fun _ h _ => h, fun _ h _ => h,
        Or.inr hstop, fun _ => rfl, fun _ => rfl, False.elim, Nat.zero_le _, rfl, Iff.rfl, hb_shape⟩
    · cases co with
      | nil => simp at hlen
      | cons y_co co_tl =>
        have hc_ne : c_in ≠ [] := by intro h; rw [h] at hclen; simp at hclen; omega
        have hb_ne : b_cur ≠ [] := by intro h; rw [h] at hM3; simp at hM3
        have hy2 : y_co = 2 := by
          have h1 := hco_bd y_co (by simp)
          have h2 : (c_in.getLast hc_ne).deg = 2 := by
            have hge := (hc_all _ (List.getLast_mem hc_ne)).1.1
            by_contra hne2
            have hall3 : ∀ z ∈ c_in.tail, 3 ≤ z.deg := fun z hz => by
              rcases List.mem_iff_getElem.mp (List.mem_of_mem_tail hz) with ⟨i, hi, rfl⟩
              have hgl : 3 ≤ (c_in[c_in.length - 1]'(by omega)).deg := by rw [← List.getLast_eq_getElem hc_ne]; omega
              by_cases hil : i = c_in.length - 1; subst hil; exact hgl
              have hcp : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
                hcpw.imp (fun h => by dsimp only [s5LexItems] at h; omega)
              exact le_trans hgl (list_pairwise_ge_getElem hcp (i := i) (j := c_in.length - 1) (by omega) (by omega))
            have hcg : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length = b_cur.length - 1 := by
              rw [List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz]), List.length_tail, hclen]
            have hsum_ub : (b_cur.map S5Item.deg).sum ≤ 3 * b_cur.length + 1 := by
              have hsp : (b_cur.map S5Item.deg).sum = (b_cur.head hb_ne).deg + (b_cur.tail.map S5Item.deg).sum := by
                have := congrArg (fun L => (L.map S5Item.deg).sum) (List.cons_head_tail hb_ne).symm; simpa only [List.map_cons, List.sum_cons] using this
              have htl := list_sum_le_length_mul (L := b_cur.tail.map S5Item.deg) (a := 3)
                (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hb_tl3 z hz)
              have := hb0 hb_ne; simp only [List.length_map, List.length_tail] at htl; clear * - hsp htl this hM3; omega
            simp only [List.length_cons] at hsum1; dsimp only [cap] at hstop; clear * - hsum_ub hsum1 hcg hstop hc1; omega
          have := h1.2 (c_in.getLast hc_ne) (List.getLast_mem hc_ne); omega
        subst hy2
        rcases s5_b4_looped12_step_sim b_cur c_in co_tl hM3 hb1 hc1 hclen hbpw hb_all hb0 hb_tl3 hb0_dom
            hcpw hc_all hc0 hc_nu3 hco_bd (by simpa using hsum1) (by simpa using hsum2) (by dsimp only [cap] at hstop; omega) with
          ⟨bn, cn, hbn3, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hbn_tl3, hbn_dom,
           hcnlex, hcn_all, hcn0, hcn_nu3, hcn_sub, hcn_sp, hs1', hs2', hwms', hcms', hds', hdF', hbn_sub3, hbn_2,
           it_h, it_p, hith3, hitp3, hhp_le, hmin_bn3, hbn_ms_eq⟩
        have hbn_ne : bn ≠ [] := by intro h; rw [h] at hbn3; simp at hbn3
        have hcn_ne : cn ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
        have hcn_kc_hd : (cn.tail.filter (fun it => 3 ≤ it.deg)).length = (c_in.tail.filter (fun it => 3 ≤ it.deg)).length ∧
            (cn.headD ⟨3, []⟩).deg = (c_in.headD ⟨3, []⟩).deg := by
          rcases List.exists_cons_of_ne_nil hcn_ne with ⟨u, us, hcneq⟩
          have h1 : c_in = u :: (us ++ [⟨2, []⟩]) := by rw [hcn_sp, hcneq]; rfl
          rw [hcneq, h1]; simp [List.filter_append]
        have hcap_n : (cn.tail.filter (fun it => 3 ≤ it.deg)).length + min ((cn.headD ⟨3, []⟩).deg - 3) 1 = cap := by
          dsimp only [cap]; rw [hcn_kc_hd.1, hcn_kc_hd.2]
        let d3_n := s5SortNatAsc ((bn.filter (fun it => it.deg == 3)).map S5Item.dF)
        rcases s5SortNatAsc_props ((bn.filter (fun it => it.deg == 3)).map S5Item.dF) with ⟨hd3n_ms, hd3n_pw⟩
        have hd3_cons : d3 = it_h.dF :: it_p.dF :: d3_n := by
          have hms_3 : (it_p.dF ::ₘ it_h.dF ::ₘ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ)) =
              ((b_cur.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun it => it.deg = 3)).map S5Item.dF) hbn_ms_eq
            simp only [Multiset.filter_cons, hitp3, hith3, ↓reduceIte, show ¬ ((2 : ℕ) = 3) by decide,
              Multiset.filter_coe] at h1 ⊢
            exact h1
          have hpw_rhs : List.Pairwise (· ≤ ·) (it_h.dF :: it_p.dF :: d3_n) := by
            have hp_le_n : ∀ x ∈ d3_n, it_p.dF ≤ x := fun x hx => by
              have hm : x ∈ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
                rw [← hd3n_ms]; exact Multiset.mem_coe.mpr hx
              rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨z, hz, rfl⟩
              rcases List.mem_filter.mp hz with ⟨hzb, hz3⟩
              exact hmin_bn3 z hzb (by simpa using hz3)
            refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨hp_le_n, hd3n_pw⟩⟩
            rcases List.mem_cons.mp hx with rfl | hxn
            · exact hhp_le
            · exact le_trans hhp_le (hp_le_n x hxn)
          refine s5List_eq_of_pairwise_le_ms d3 (it_h.dF :: it_p.dF :: d3_n) hd3_pw hpw_rhs ?_
          rw [hd3_ms, ← hms_3, ← Multiset.cons_coe, ← Multiset.cons_coe, hd3n_ms, Multiset.cons_swap]
        have hbn_shape : ∀ it ∈ bn, s5B2Shape it ∧ (3 ≤ it.deg → ∀ op ∈ it.ops, op = .partC 2 1) := fun it hit => by
          have hm : it ∈ (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item)) := by
            rw [← hbn_ms_eq]; simp [hit]
          rcases Multiset.mem_cons.mp hm with rfl | hcm
          · have hith_in : it_h ∈ b_cur := by
              have h := Multiset.mem_cons.mp (hbn_ms_eq ▸ (by simp : it_h ∈ (it_p ::ₘ it_h ::ₘ (bn : Multiset S5Item))))
              rcases h with heq | hcm'; · have := congrArg S5Item.deg heq; simp at this; omega
              · exact Multiset.mem_coe.mp hcm'
            have hitp_in : it_p ∈ b_cur := by
              have h := Multiset.mem_cons.mp (hbn_ms_eq ▸ (by simp : it_p ∈ (it_p ::ₘ it_h ::ₘ (bn : Multiset S5Item))))
              rcases h with heq | hcm'; · have := congrArg S5Item.deg heq; simp at this; omega
              · exact Multiset.mem_coe.mp hcm'
            have hh_eq := s5_eq_repP21_of_all it_h.ops ((hb_shape it_h hith_in).2 (by omega))
            have hp_eq := s5_eq_repP21_of_all it_p.ops ((hb_shape it_p hitp_in).2 (by omega))
            exact ⟨Or.inr ⟨it_h.ops.length, it_p.ops.length, by conv_lhs => rw [hh_eq, hp_eq]⟩, fun h3 => by simp at h3⟩
          · exact hb_shape it (Multiset.mem_coe.mp hcm)
        rcases ih bn cn co_tl b₁ (sr - 1) d3_n (by simp at hlen; omega) hbn3 hb1 hc1 hcnl hbnlex hbn_all
            (fun h => by rw [(hbn_hd h).1]; exact hb0 hb_ne) hbn_tl3 hbn_dom
            hcnlex hcn_all hcn0 hcn_nu3 (List.pairwise_cons.mp hcopw).2
            (fun y hy => ⟨(hco_bd y (by simp [hy])).1, fun z hz => (hco_bd y (by simp [hy])).2 z (hcn_sub z hz)⟩)
            hs1' hs2' hd3n_pw hd3n_ms hbn_shape with
          ⟨bf, cf, cof, srf, hbf3, hcfl, hbfl, hcofl, hsrf_eq, hbflex, hbf_all, hbf_hd, hbftl, hbfdom,
           hcflex, hcf_all, hcf0, hcf_kc, hcf_hd, hcofpw, hcofbd, hs1f, hs2f, hwmsf, hcmsf, hdsf, hdff,
           hcfsub, hbfsub3, hsr1f, hbf2, hcf_last2, hbf_last2, hstopf, hgt1f, hstp0f, hdm3f, hd3len_f, hmaxf, hanyf, hbf_shape⟩
        rw [hcap_n] at hbfl hcofl hsrf_eq hdff hstopf hgt1f hstp0f hdm3f hd3len_f hmaxf hanyf
        set stp' := if sr - 1 ≤ cap then 0 else min co_tl.length (sr - 1 - cap)
        have hstp_eq : (if sr ≤ cap then 0 else min (2 :: co_tl).length (sr - cap)) = stp' + 1 := by
          rw [if_neg hstop]; dsimp only [stp']; split_ifs with h1 <;> (simp only [List.length_cons]; clear * - hstop h1; omega)
        have hcn_last2 : (cn.getLast hcn_ne).deg = 2 := by
          have hsum_ub : (b_cur.map S5Item.deg).sum ≤ 3 * b_cur.length + 1 := by
            have hsp : (b_cur.map S5Item.deg).sum = (b_cur.head hb_ne).deg + (b_cur.tail.map S5Item.deg).sum := by
              have := congrArg (fun L => (L.map S5Item.deg).sum) (List.cons_head_tail hb_ne).symm; simpa only [List.map_cons, List.sum_cons] using this
            have htl := list_sum_le_length_mul (L := b_cur.tail.map S5Item.deg) (a := 3)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hb_tl3 z hz)
            have := hb0 hb_ne; simp only [List.length_map, List.length_tail] at htl; clear * - hsp htl this hM3; omega
          have hsr_le : sr ≤ b_cur.length - 2 := by simp only [List.length_cons] at hsum1; clear * - hsum_ub hsum1 hc1 hM3; omega
          have hkc_lt : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length < b_cur.length - 2 := by dsimp only [cap] at hstop; clear * - hstop hsr_le; omega
          have hcn_get : cn.getLast hcn_ne = c_in[b_cur.length - 2]'(by clear * - hclen hM3; omega) := by
            rw [List.getLast_eq_getElem hcn_ne]
            have hidx : cn.length - 1 = b_cur.length - 2 := by clear * - hcnl hbnl hM3; omega
            have hlt_cn : cn.length - 1 < cn.length := by clear * - hcnl hbn3; omega
            have h1 : c_in[cn.length - 1]'(by clear * - hclen hcnl hbnl hM3; omega) =
                (cn ++ [⟨2, []⟩])[cn.length - 1]'(by simp) := by simp only [hcn_sp]
            rw [List.getElem_append_left hlt_cn] at h1
            exact h1.symm.trans (by congr 1)
          rw [hcn_get]
          have hge2 := (hc_all _ (List.getElem_mem (l := c_in) (n := b_cur.length - 2) (by clear * - hclen hM3; omega))).1.1
          by_contra hne2
          have hge3 : 3 ≤ (c_in[b_cur.length - 2]'(by clear * - hclen hM3; omega)).deg := by clear * - hge2 hne2; omega
          have hcpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in := hcpw.imp (fun h => by dsimp only [s5LexItems] at h; omega)
          have hpref : ∀ i (hi : i < b_cur.length - 2), 3 ≤ (c_in.tail[i]'(by simp only [List.length_tail, hclen]; clear * - hi hM3; omega)).deg := fun i hi => by
            simp only [List.getElem_tail]
            by_cases he : i + 1 = b_cur.length - 2
            · simpa [he] using hge3
            · exact le_trans hge3 (list_pairwise_ge_getElem hcpw' (i := i + 1) (j := b_cur.length - 2) (by clear * - hi he; omega) (by clear * - hclen hM3; omega))
          have htk_eq : (c_in.tail.take (b_cur.length - 2)).filter (fun it => 3 ≤ it.deg) = c_in.tail.take (b_cur.length - 2) :=
            List.filter_eq_self.mpr (fun z hz => by
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              rw [List.getElem_take]
              have hj' : j < b_cur.length - 2 := by rw [List.length_take] at hj; exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
              exact decide_eq_true (hpref j hj'))
          have hle_cnt : b_cur.length - 2 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length := by
            have h1 := congrArg (fun L => (L.filter (fun it => decide (3 ≤ it.deg))).length)
              (List.take_append_drop (b_cur.length - 2) c_in.tail).symm
            rw [List.filter_append, htk_eq, List.length_append, List.length_take, List.length_tail, hclen] at h1
            clear * - h1 hM3; omega
          clear * - hle_cnt hkc_lt; omega
        have hbn_last2 : (bn.getLast hbn_ne).deg = 2 := by
          have hit_in : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ bn := by
            have hm : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ (it_p ::ₘ it_h ::ₘ (bn : Multiset S5Item)) := by
              rw [hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hm2
            · have := congrArg S5Item.deg heq; simp at this; clear * - this hitp3; omega
            · rcases Multiset.mem_cons.mp hm2 with heq | hbnm
              · have := congrArg S5Item.deg heq; simp at this; clear * - this hith3; omega
              · exact Multiset.mem_coe.mp hbnm
          rcases List.getElem_of_mem hit_in with ⟨i, hi, heq⟩
          rw [List.getLast_eq_getElem hbn_ne]
          have hge2 := (hbn_all _ (List.getElem_mem (l := bn) (n := bn.length - 1) (by clear * - hbn3; omega))).1
          have hbnpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun h => by dsimp only [s5LexItems] at h; clear * - h; omega)
          by_cases he : i = bn.length - 1
          · subst he; rw [heq]
          · have := list_pairwise_ge_getElem hbnpw' (i := i) (j := bn.length - 1) (by clear * - hi he hbn3; omega) (by clear * - hbn3; omega)
            rw [heq] at this; dsimp only at this; clear * - this hge2; omega
        have hmax_bn : s5MaxDeg2DF bn = max (s5MaxDeg2DF b_cur) (3 + it_h.dF + it_p.dF) := by
          have h1 : s5MaxDeg2DF (it_p :: it_h :: bn) = s5MaxDeg2DF (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ :: b_cur) :=
            s5MaxDeg2DF_eq_of_ms (by simpa only [Multiset.cons_coe] using hbn_ms_eq)
          have h2 : s5MaxDeg2DF (it_p :: it_h :: bn) = s5MaxDeg2DF bn := by
            dsimp only [s5MaxDeg2DF]; simp only [List.foldl_cons, show ¬ (it_p.deg = 2) by clear * - hitp3; omega,
              show ¬ (it_h.deg = 2) by clear * - hith3; omega, ite_false]
          have h3 : s5MaxDeg2DF (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ :: b_cur) =
              max (3 + it_h.dF + it_p.dF) (s5MaxDeg2DF b_cur) := by
            dsimp only [s5MaxDeg2DF]; simp only [List.foldl_cons, ite_true, Nat.zero_max]
            have hdf_n : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item).dF = 3 + it_h.dF + it_p.dF := by
              simp [S5Item.dF, s5OpsDF, s5OpDF]
            rw [hdf_n]; exact s5MaxDeg2DF_foldl_shift b_cur (3 + it_h.dF + it_p.dF)
          rw [h2, h3, max_comm] at h1; exact h1
        have hdm3_bn : ∃ it ∈ bn, it.deg = 2 ∧ ∃ op ∈ it.ops, 3 ≤ s5OpDF op := by
          have hit_in : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ bn := by
            have hm : (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ : S5Item) ∈ (it_p ::ₘ it_h ::ₘ (bn : Multiset S5Item)) := by
              rw [hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hm2
            · have := congrArg S5Item.deg heq; simp at this; omega
            · rcases Multiset.mem_cons.mp hm2 with heq | hbnm
              · have := congrArg S5Item.deg heq; simp at this; omega
              · exact Multiset.mem_coe.mp hbnm
          exact ⟨⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩, hit_in, rfl, S5Op.loop12 it_h.ops, by simp, by simp [s5OpDF]⟩
        dsimp only; rw [hstp_eq]
        refine ⟨bf, cf, cof, srf, hbf3, hcfl, by clear * - hbfl hbnl; omega,
          by simp only [List.length_cons]; clear * - hcofl; omega,
          by clear * - hsrf_eq; omega, hbflex, hbf_all,
          fun hne => ⟨(hbf_hd hne).1.trans (hbn_hd hbn_ne).1, (hbf_hd hne).2.trans (hbn_hd hbn_ne).2⟩,
          hbftl, hbfdom, hcflex, hcf_all, hcf0, hcf_kc.trans hcn_kc_hd.1, hcf_hd.trans hcn_kc_hd.2,
          hcofpw, hcofbd, hs1f, hs2f, hwmsf.trans hwms', hcmsf.trans hcms', hdsf.trans hds',
          by clear * - hdff hdF'; omega,
          fun it hit => hcn_sub it (hcfsub it hit), fun it hit h3 => hbn_sub3 it (hbfsub3 it hit h3) h3,
          fun _ => hsr1f (by dsimp only [cap] at hstop; clear * - hstop hc_nu3; omega),
          fun it hit h2 => ?_, fun _ _ => hcf_last2 hcn_ne hcn_last2, fun _ _ => hbf_last2 hbn_ne (Or.inl hbn_last2),
          hstopf, fun hall1 => ?_, fun h0 => by omega, fun _ => ?_, ?_, ?_, ?_, hbf_shape⟩
        · rcases hbf2 it hit h2 with hin_bn | ⟨op0, rest, hops, h3op, h3df, hle3, hr_in, hrge, hr0⟩
          · rcases hbn_2 it hin_bn h2 with hin_cur | ⟨op0, rest, hops, h3op, h3df, hle3, hr_in, hrge, hr0⟩
            · exact Or.inl hin_cur
            · have hdf_le : s5ItemsDF bn ≤ s5ItemsDF bf := by clear * - hdff; omega
              exact Or.inr ⟨op0, rest, hops, h3op, by omega, fun z hz hz3 => hle3 z (hbfsub3 z hz hz3) hz3,
                hr_in, hrge, fun hne => by rw [(hbf_hd hne).2]; exact hr0 hbn_ne⟩
          · exact Or.inr ⟨op0, rest, hops, h3op, h3df, hle3,
              fun op hop => by rcases hr_in op hop with ⟨u, hu, hu3, hopu⟩; exact ⟨u, hbn_sub3 u hu hu3, hu3, hopu⟩,
              hrge, hr0⟩
        · have hbn_1 : ∀ it ∈ bn, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit h3 => hall1 it (hbn_sub3 it hit h3) h3
          rw [hgt1f hbn_1]
          have hgt_step : ∀ L : List S5Item,
              ((L.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length =
              (L.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum := fun L => by
            induction L with
            | nil => simp
            | cons a r ihL => simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.sum_cons, ihL]
          rw [hgt_step bn, hgt_step b_cur]
          have h1 := congrArg (fun m : Multiset S5Item => (m.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum) hbn_ms_eq
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
          have hith_mem : it_h ∈ b_cur := by
            have hm : it_h ∈ (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item)) := by rw [← hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hcm
            · have := congrArg S5Item.deg heq; simp at this; omega
            · exact Multiset.mem_coe.mp hcm
          have hitp_mem : it_p ∈ b_cur := by
            have hm : it_p ∈ (⟨2, S5Op.loop12 it_h.ops :: it_p.ops⟩ ::ₘ (b_cur : Multiset S5Item)) := by rw [← hbn_ms_eq]; simp
            rcases Multiset.mem_cons.mp hm with heq | hcm
            · have := congrArg S5Item.deg heq; simp at this; omega
            · exact Multiset.mem_coe.mp hcm
          have hh0 : (it_h.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro op hop; have := hall1 it_h hith_mem (by omega) op hop; simp; omega
          have hp0 : (it_p.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro op hop; have := hall1 it_p hitp_mem (by omega) op hop; simp; omega
          have hn1 : ((S5Op.loop12 it_h.ops :: it_p.ops).filter (fun op => decide (2 ≤ s5OpDF op))).length = 1 := by
            simp only [List.filter_cons, s5OpDF, show 2 ≤ 3 + s5OpsDF it_h.ops by omega, decide_true, ↓reduceIte,
              List.length_cons, hp0]
          rw [hh0, hp0, hn1] at h1; clear * - h1; omega
        · by_cases hstp0 : stp' = 0
          · rw [hstp0f hstp0]; exact hdm3_bn
          · exact hdm3f (Nat.pos_of_ne_zero hstp0)
        · rw [hd3_cons]; simp only [List.length_cons]; clear * - hd3len_f; omega
        · rw [hmaxf, hmax_bn, hd3_cons]
          by_cases hstp0 : stp' = 0
          · rw [hstp0]; simp
          · rw [if_neg hstp0, if_neg (by clear * - hstp0; omega)]
            have h1 : (it_h.dF :: it_p.dF :: d3_n).getD (2 * (stp' + 1) - 2) 0 = d3_n.getD (2 * stp' - 2) 0 := by
              rw [show 2 * (stp' + 1) - 2 = (2 * stp' - 2) + 2 by clear * - hstp0; omega]; rfl
            have h2 : (it_h.dF :: it_p.dF :: d3_n).getD (2 * (stp' + 1) - 1) 0 = d3_n.getD (2 * stp' - 1) 0 := by
              rw [show 2 * (stp' + 1) - 1 = (2 * stp' - 1) + 2 by clear * - hstp0; omega]; rfl
            rw [h1, h2]
            have hi1 : 2 * stp' - 2 < d3_n.length := by clear * - hd3len_f hstp0; omega
            have hi2 : 2 * stp' - 1 < d3_n.length := by clear * - hd3len_f hstp0; omega
            have hge1 : it_p.dF ≤ d3_n.getD (2 * stp' - 2) 0 := by
              rw [List.getD_eq_getElem _ _ hi1]
              have hm : d3_n[2 * stp' - 2]'hi1 ∈ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
                rw [← hd3n_ms]; exact Multiset.mem_coe.mpr (List.getElem_mem hi1)
              rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨z, hz, heq⟩
              rw [← heq]; exact hmin_bn3 z (List.mem_filter.mp hz).1 (by simpa using (List.mem_filter.mp hz).2)
            have hge2 : it_p.dF ≤ d3_n.getD (2 * stp' - 1) 0 := by
              rw [List.getD_eq_getElem _ _ hi2]
              have hm : d3_n[2 * stp' - 1]'hi2 ∈ ((bn.filter (fun it => it.deg == 3)).map S5Item.dF : Multiset ℕ) := by
                rw [← hd3n_ms]; exact Multiset.mem_coe.mpr (List.getElem_mem hi2)
              rcases List.mem_map.mp (Multiset.mem_coe.mp hm) with ⟨z, hz, heq⟩
              rw [← heq]; exact hmin_bn3 z (List.mem_filter.mp hz).1 (by simpa using (List.mem_filter.mp hz).2)
            rw [max_assoc]; congr 1; exact max_eq_right (by clear * - hhp_le hge1 hge2; omega)
        · constructor
          · intro _; exact Or.inl (Nat.succ_pos _)
          · intro _; exact hanyf.mpr (Or.inr ⟨_, hdm3_bn.choose_spec.1, hdm3_bn.choose_spec.2.1⟩)



private lemma s5_pk_phase1_b4_sim_p21 :
    ∀ (M : ℕ) {c₁ b₁ : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
      (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : b_cur.length = M) (_ : c_in.length = M),
      List.Pairwise s5LexItems b_cur →
      (∀ it ∈ b_cur, it.valid true) →
      (b_cur[0]'(by omega)).deg = 3 ∨ (b_cur[0]'(by omega)).deg = 4 →
      (∀ z ∈ b_cur.tail, z.deg ≤ 3) →
      (b_cur[M - 1]'(by omega)).deg = 2 →
      (∀ z ∈ b_cur.tail, z.deg = 3 → z.dF ≤ (b_cur[0]'(by omega)).dF) →
      ((b_cur[0]'(by omega)).deg = 4 → 0 < (b_cur[0]'(by omega)).dF) →
      (∀ it ∈ b_cur, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ b_cur, it.deg = 2 →
        (∀ op ∈ it.ops, s5OpDF op = 1) ∨
          ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
            3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b_cur + s5ItemsDF c_in + 6 ∧
            (∀ z ∈ b_cur, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
            (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
            s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧
            s5OpsDF ops_rest ≤ (b_cur[0]'(by omega)).dF) →
      List.Pairwise s5LexItems c_in →
      (∀ it ∈ c_in, it.valid false) →
      3 ≤ (c_in[0]'(by omega)).deg →
      (c_in[M - 1]'(by omega)).deg = 2 →
      (∀ it ∈ c_in, it.deg = 2 → it.ops = []) →
      (∀ it ∈ c_in, ∀ op ∈ it.ops, 2 ≤ s5OpDF op ∧
        ∀ z ∈ b_cur, 3 ≤ z.deg → s5OpDF op ≤ 2 + z.dF) →
      (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      (c_in.tail.filter (fun it => 3 ≤ it.deg)).length +
        (if (b_cur[0]'(by omega)).deg = 4 ∧ 4 ≤ (c_in[0]'(by omega)).deg then 1 else 0) ≤ sr →
      (∀ it ∈ b_cur, s5B2Shape it ∧ (3 ≤ it.deg → ∀ op ∈ it.ops, op = .partC 2 1)) →
      (∀ it ∈ c_in, s5C2Shape it) →
      ∃ (b_fin c_fin : List S5Item) (sr_fin : ℕ)
        (_ : 3 ≤ b_fin.length) (_ : c_fin.length = b_fin.length), b_fin.length ≤ M ∧
        sr_fin ≤ s5DcapAll b_fin c_fin ∧
        List.Pairwise s5LexItems b_fin ∧ (∀ it ∈ b_fin, it.valid true) ∧
        ((b_fin[0]'(by omega)).deg = 3 ∨ (b_fin[0]'(by omega)).deg = 4) ∧
        (∀ z ∈ b_fin.tail, z.deg ≤ 3) ∧
        (1 ≤ sr_fin ∨ (b_fin[0]'(by omega)).deg = 3 → 3 ≤ (b_fin[1]'(by omega)).deg) ∧
        (b_fin[b_fin.length - 1]'(by omega)).deg = 2 ∧
        (∀ z ∈ b_fin.tail, z.deg = 3 → z.dF ≤ (b_fin[0]'(by omega)).dF) ∧
        ((b_fin[0]'(by omega)).deg = 4 → 0 < (b_fin[0]'(by omega)).dF) ∧
        (∀ it ∈ b_fin, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ b_fin, it.deg = 2 →
          (∀ op ∈ it.ops, s5OpDF op = 1) ∨
            ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
              3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b_fin + s5ItemsDF c_fin + 6 ∧
              (∀ z ∈ b_fin, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
              (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
              s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧
              s5OpsDF ops_rest ≤ (b_fin[0]'(by omega)).dF) ∧
        List.Pairwise s5LexItems c_fin ∧ (∀ it ∈ c_fin, it.valid false) ∧
        3 ≤ (c_fin[0]'(by omega)).deg ∧
        (c_fin[c_fin.length - 1]'(by omega)).deg = 2 ∧
        (∀ it ∈ c_fin, it.deg = 2 → it.ops = []) ∧
        (∀ it ∈ c_fin, ∀ op ∈ it.ops, 2 ≤ s5OpDF op ∧
          ∀ z ∈ b_fin, 3 ≤ z.deg → s5OpDF op ≤ 2 + z.dF) ∧
        (b_fin.map S5Item.deg).sum = (2 * b_fin.length + 1) + sr_fin + c₁ ∧
        (b_fin.map S5Item.deg).sum + b₁ = (c_fin.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs b_fin + s5ItemsBExt b_fin + s5ItemsBExt c_fin =
          s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
        s5ItemsCMs c_fin + s5ItemsCExt b_fin + s5ItemsCExt c_fin =
          s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
        sr_fin + s5ItemsDS b_fin + s5ItemsDS c_fin = sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
        (2 * b_fin.length + 1) + s5ItemsDF b_fin + s5ItemsDF c_fin =
          (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
        sr_fin + 3 ≤ b_fin.length + c₁ ∧ sr_fin + 3 ≤ b_fin.length + b₁ ∧
        (1 ≤ sr → 3 ≤ (b_fin[1]'(by omega)).deg) ∧
        (b_fin.length = M → b_fin = b_cur ∧ c_fin = c_in ∧ sr_fin = sr) ∧
        (b_fin.length < M → sr_fin = s5DcapAll b_fin c_fin) ∧
        (b_fin : Multiset S5Item) ≤ (b_cur : Multiset S5Item) ∧ (b_fin[0]'(by omega)).dF = (b_cur[0]'(by omega)).dF ∧
        sr_fin = (c_in.tail.filter (fun it => 3 ≤ it.deg)).length +
          (if (b_cur[0]'(by omega)).deg = 4 ∧ 4 ≤ (c_in[0]'(by omega)).deg then 1 else 0) ∧
        b_fin.length = M - (sr - sr_fin) ∧
        (((b_fin.map S5Item.ops).flatten ++ (c_fin.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
          (((b_cur.map S5Item.ops).flatten ++ (c_in.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length + (sr - sr_fin) ∧
        ((∃ it ∈ b_cur, it.deg = 2 ∧ ∃ op ∈ it.ops, 3 ≤ s5OpDF op) →
          ∃ it ∈ b_fin, it.deg = 2 ∧ ∃ op ∈ it.ops, 3 ≤ s5OpDF op) ∧
        (∀ it ∈ b_fin, s5B2Shape it ∧ (3 ≤ it.deg → ∀ op ∈ it.ops, op = .partC 2 1)) ∧
        (∀ it ∈ c_fin, s5C2Shape it) := by
  intro M
  induction M with
  | zero => intro _ _ _ _ _ hM3; omega
  | succ M ih =>
    intro c₁ b₁ b_cur c_in sr hM3 hb1 hc1 hblen hclen hbpw_lex hb_all hb0_34 hbtl_le3
      hb_last2 hb3_df hb0_deg4 hb_ge3_1 hb2_1big hcpw_lex hc_all hc0_3 hc_last2 hc2_nil hc_ops
      hsum1 hsum2 hsrc hsrb hsr_ge_dc hb_shape hc_shape
    have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
      hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
      hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hb1_ge3_of : 1 ≤ sr ∨ (b_cur[0]'(by omega)).deg = 3 → 3 ≤ (b_cur[1]'(by omega)).deg := by
      intro hcond
      by_contra hlt
      have hb1_2 : (b_cur[1]'(by omega)).deg = 2 := by
        have := (hb_all (b_cur[1]'(by omega)) (List.getElem_mem _)).1; omega
      have hall2 : ∀ it ∈ b_cur.tail, it.deg = 2 := fun it hit => by
        rcases List.mem_iff_getElem.mp hit with ⟨i, hi, rfl⟩
        simp only [List.getElem_tail]
        have hge2 := (hb_all (b_cur[i + 1]'(by simp [hblen] at hi; omega)) (List.getElem_mem _)).1
        by_cases hi0 : i = 0
        · subst hi0; omega
        · have := list_pairwise_ge_getElem hbpw (i := 1) (j := i + 1) (by omega) (by simp [hblen] at hi; omega); omega
      have htl_sum : (b_cur.tail.map S5Item.deg).sum = 2 * M := by
        have haux : ∀ (L : List S5Item), (∀ it ∈ L, it.deg = 2) → (L.map S5Item.deg).sum = 2 * L.length := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a r ihr => intro hL; simp [hL a (by simp), ihr (fun x hx => hL x (by simp [hx]))]; omega
        rw [haux b_cur.tail hall2, List.length_tail, hblen]; omega
      have hsp : (b_cur.map S5Item.deg).sum = (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum :=
        s5e1_map_deg_sum_cons b_cur (by omega)
      clear * - hsp htl_sum hb0_34 hsum1 hcond hc1; omega
    let kc := (c_in.tail.filter (fun it => 3 ≤ it.deg)).length
    let dc := kc + (if (b_cur[0]'(by omega)).deg = 4 ∧ 4 ≤ (c_in[0]'(by omega)).deg then 1 else 0)
    have hdcap_eq_dc : s5DcapAll b_cur c_in = dc := by
      have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by cases b_cur with | nil => simp at hblen | cons _ _ => rfl
      have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by cases c_in with | nil => simp at hclen | cons _ _ => rfl
      have hhead_min : min ((b_cur[0]'(by omega)).deg - 3) ((c_in[0]'(by omega)).deg - 3) =
          if (b_cur[0]'(by omega)).deg = 4 ∧ 4 ≤ (c_in[0]'(by omega)).deg then 1 else 0 := by
        rcases hb0_34 with h3 | h4 <;> split_ifs <;> omega
      have hb3t_ge : kc ≤ (b_cur.tail.filter (fun it => 3 ≤ it.deg)).length := by
        have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 3) →
            (L.map S5Item.deg).sum = 2 * L.length + (L.filter (fun it => 3 ≤ it.deg)).length := by
          intro L; induction L with | nil => intro _; simp | cons u us ihu =>
            intro hL; have hu := hL u (by simp); have hr := ihu (fun z hz => hL z (by simp [hz]))
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
            by_cases hu3 : 3 ≤ u.deg <;> simp [hu3] <;> omega
        have h1 := haux b_cur.tail (fun it hit => ⟨(hb_all it (List.mem_of_mem_tail hit)).1, hbtl_le3 it hit⟩)
        have hsp : (b_cur.map S5Item.deg).sum = (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum :=
          s5e1_map_deg_sum_cons b_cur (by omega)
        simp only [List.length_tail, hblen] at h1
        rcases hb0_34 with h3 | h4
        · clear * - h1 hsp hsum1 hc1 h3 hsr_ge_dc; omega
        · clear * - h1 hsp hsum1 hc1 h4 hsr_ge_dc; omega
      have hint_eq : s5DcapInt b_cur c_in = kc := by
        dsimp only [s5DcapInt, kc]
        have hlen_t : b_cur.tail.length = M ∧ c_in.tail.length = M := by simp [hblen, hclen]
        have hbpw_t : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur.tail := by
          cases hb : b_cur with | nil => simp [hb] at hblen | cons _ _ => rw [hb] at hbpw; exact (List.pairwise_cons.mp hbpw).2
        have hcpw_t : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in.tail := by
          cases hc : c_in with | nil => simp [hc] at hclen | cons _ _ => rw [hc] at hcpw; exact (List.pairwise_cons.mp hcpw).2
        have hpref_ge3 : ∀ (L : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) L →
            ∀ i (hi : i < L.length), (3 ≤ (L[i]'hi).deg ↔ i < (L.filter (fun it => 3 ≤ it.deg)).length) := by
          intro L hpwL i hi
          constructor
          · intro h3
            have htk : ((L.take (i + 1)).filter (fun it => 3 ≤ it.deg)).length = i + 1 := by
              rw [List.filter_eq_self.mpr (fun x hx => by
                rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
                rw [List.getElem_take]
                have hj' : j < i + 1 := by rw [List.length_take] at hj; exact lt_of_lt_of_le hj (Nat.min_le_left _ _)
                by_cases hji : j = i
                · subst hji; exact decide_eq_true h3
                · exact decide_eq_true (le_trans h3 (list_pairwise_ge_getElem hpwL (i := j) (j := i) (by omega) hi))),
                List.length_take]; omega
            have hsp := congrArg (fun X => (X.filter (fun it : S5Item => decide (3 ≤ it.deg))).length) (List.take_append_drop (i + 1) L).symm
            rw [List.filter_append, List.length_append, htk] at hsp; omega
          · intro hlt
            by_contra hlt3
            have hdr : ((L.drop i).filter (fun it => 3 ≤ it.deg)) = [] :=
              List.filter_eq_nil_iff.mpr (fun x hx => by
                rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
                rw [List.getElem_drop]
                by_cases hj0 : j = 0
                · subst hj0; simpa using hlt3
                · have := list_pairwise_ge_getElem hpwL (i := i) (j := i + j) (by omega) (by rw [List.length_drop] at hj; omega)
                  simp; omega)
            have hsp := congrArg (fun X => (X.filter (fun it : S5Item => decide (3 ≤ it.deg))).length) (List.take_append_drop i L).symm
            rw [List.filter_append, hdr, List.append_nil] at hsp
            have hle := le_trans (List.length_filter_le (fun it : S5Item => decide (3 ≤ it.deg)) (L.take i)) (List.length_take_le i L)
            omega
        have hzip_sum : ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum =
            ((List.finRange M).map (fun i : Fin M => if i.val < kc then 1 else 0)).sum := by
          congr 1; apply List.ext_getElem (by simp [hlen_t.1, hlen_t.2]); intro i hi _
          have hiM : i < M := by simp [hlen_t.1, hlen_t.2] at hi; exact hi
          simp only [List.getElem_map, List.getElem_zip, List.getElem_finRange, Fin.val_cast]
          have hbi_le3 : (b_cur.tail[i]'(by omega)).deg ≤ 3 := hbtl_le3 _ (List.getElem_mem _)
          have hbi_ge2 : 2 ≤ (b_cur.tail[i]'(by omega)).deg := (hb_all _ (List.mem_of_mem_tail (List.getElem_mem _))).1
          have hci_ge2 : 2 ≤ (c_in.tail[i]'(by omega)).deg := (hc_all _ (List.mem_of_mem_tail (List.getElem_mem _))).1
          have hbi3 := hpref_ge3 b_cur.tail hbpw_t i (by omega)
          have hci3 := hpref_ge3 c_in.tail hcpw_t i (by omega)
          by_cases hik : i < kc
          · rw [if_pos hik]; have h1 := hbi3.mpr (by omega); have h2 := hci3.mpr hik; omega
          · rw [if_neg hik]; have h2 : ¬ (3 ≤ (c_in.tail[i]'(by omega)).deg) := fun h => hik (hci3.mp h); omega
        rw [hzip_sum]
        have hkc_le : kc ≤ M := by dsimp only [kc]; exact le_trans (List.length_filter_le _ _) (by omega)
        have haux_fr : ∀ k n, k ≤ n → ((List.finRange n).map (fun i : Fin n => if i.val < k then 1 else 0)).sum = k := by
          intro k n hkn
          have h1 : ((List.finRange n).map (fun i : Fin n => if i.val < k then 1 else 0)) =
              ((List.range n).map (fun i => if i < k then 1 else 0)) := by
            apply List.ext_getElem (by simp); intro i hi _; simp
          rw [h1]
          clear * - hkn; induction n generalizing k with
          | zero => rcases Nat.eq_zero_of_le_zero hkn with rfl; simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            by_cases hkm : k ≤ m
            · rw [ihm k hkm, if_neg (by omega), add_zero]
            · have heq : k = m + 1 := by omega
              subst heq; rw [if_pos (by omega)]
              have h1' : (List.range m).map (fun i => if i < m + 1 then 1 else 0) =
                  (List.range m).map (fun i => if i < m then 1 else 0) :=
                List.map_congr_left (fun i hi => by have := List.mem_range.mp hi; simp [this, Nat.lt_succ_of_lt this])
              rw [h1', ihm m le_rfl]
        exact haux_fr kc M hkc_le
      simp only [s5DcapAll, hhd_b, hhd_c, hhead_min, hint_eq, dc, kc]; omega
    by_cases hall : sr ≤ s5DcapAll b_cur c_in
    · exact ⟨b_cur, c_in, sr, by omega, by omega, by omega, hall, hbpw_lex, hb_all, hb0_34, hbtl_le3,
        hb1_ge3_of, by simpa [hblen] using hb_last2, hb3_df, hb0_deg4, hb_ge3_1, hb2_1big,
        hcpw_lex, hc_all, hc0_3, by simpa [hclen] using hc_last2, hc2_nil, hc_ops,
        by simpa [hblen] using hsum1, hsum2, rfl, rfl, rfl, by rw [hblen], by simpa [hblen] using hsrc,
        by simpa [hblen] using hsrb, fun h1 => hb1_ge3_of (Or.inl h1), fun _ => ⟨rfl, rfl, rfl⟩,
        fun hlt => by omega, le_rfl, rfl,
        by clear * - hall hsr_ge_dc hdcap_eq_dc; omega,
        by simp [hblen], by simp, id, hb_shape, hc_shape⟩
    · have hsr1 : 1 ≤ sr := by omega
      have hb1_ge3 : 3 ≤ (b_cur[1]'(by omega)).deg := hb1_ge3_of (Or.inl hsr1)
      have hM4 : 4 ≤ M + 1 := by
        by_contra hlt
        have hM3_eq : M + 1 = 3 := by omega
        have hb_sp := s5e1_len3_deg_sum b_cur (by omega)
        have hb1_eq3 : (b_cur[1]'(by omega)).deg = 3 := by
          have := hbtl_le3 (b_cur[1]'(by omega)) (s5e1_getElem_mem_tail b_cur (i := 0) (by omega))
          omega
        have hb2_eq2 : (b_cur[2]'(by omega)).deg = 2 := by simpa [hM3_eq] using hb_last2
        have hsr_eq1 : sr = 1 ∧ (b_cur[0]'(by omega)).deg = 4 ∧ c₁ = 1 := by
          clear * - hb_sp hb0_34 hb1_eq3 hb2_eq2 hsum1 hM3_eq hsr1 hc1; omega
        have hc_sp := s5e1_len3_deg_sum c_in (by omega)
        have hc2_eq2 : (c_in[2]'(by omega)).deg = 2 := by simpa [hM3_eq] using hc_last2
        have hc_ge : 4 ≤ (c_in[0]'(by omega)).deg ∨ 3 ≤ (c_in[1]'(by omega)).deg := by
          have hc1_2 := (hc_all (c_in[1]'(by omega)) (List.getElem_mem _)).1
          clear * - hc_sp hc2_eq2 hb_sp hsum1 hsum2 hM3_eq hsr_eq1 hb1 hc1_2; omega
        have hdcap1 : 1 ≤ s5DcapAll b_cur c_in := by
          have heq := s5DcapAll_add_one_eq b_cur c_in (by omega) hblen hclen (by omega) hc0_3
          have hzip := s5e1_len3_zip_min b_cur c_in (by omega) (by omega)
          rw [hzip] at heq
          clear * - heq hsr_eq1 hb1_eq3 hc_ge hc0_3; omega
        exact hall (by omega)
      have hc0_ge4 : 4 ≤ (c_in[0]'(by omega)).deg := by
        by_contra hlt
        have hc0_3' : (c_in[0]'(by omega)).deg = 3 := by omega
        have hex := s5e1_pk1_exists_pair b_cur c_in (by omega) hc1 hblen hclen hbpw
          (fun it hit => (hb_all it hit).1) (by omega) hcpw (fun it hit => (hc_all it hit).1) hc0_3
          hsum1 hsum2 (by omega)
        rcases (hex.1 (by omega)).1 with ⟨j, hj1, hjM, hlt_j⟩
        have hcj_le3 : (c_in[j]'(by omega)).deg ≤ 3 := by
          have := list_pairwise_ge_getElem hcpw (i := 0) (j := j) (by omega) (by omega); omega
        have hbj_2 : (b_cur[j]'(by omega)).deg = 2 := by
          have := (hb_all (b_cur[j]'(by omega)) (List.getElem_mem _)).1; omega
        have hb_le_c_tail : ∀ i (hi : i < M),
            (b_cur[i + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg := by
          intro i hi
          have hbi3 : (b_cur[i + 1]'(by omega)).deg ≤ 3 := hbtl_le3 _ (s5e1_getElem_mem_tail b_cur (i := i) (by omega))
          have hci2 : 2 ≤ (c_in[i + 1]'(by omega)).deg := (hc_all _ (List.getElem_mem _)).1
          by_cases hlt_i : i + 1 < j
          · have := list_pairwise_ge_getElem hcpw (i := i + 1) (j := j) (by omega) (by omega); omega
          · by_cases heq_i : i + 1 = j
            · subst heq_i; omega
            · have := list_pairwise_ge_getElem hbpw (i := j) (j := i + 1) (by omega) (by omega); omega
        have hcap_eq : s5DcapInt b_cur c_in = (b_cur.tail.map (fun it => it.deg - 2)).sum :=
          s5e1_list_zip_min_items_left b_cur.tail c_in.tail (by simp [hblen, hclen]) (fun i hi => by
            simp only [List.getElem_tail]; have := hb_le_c_tail i (by simp [hblen] at hi; omega); omega)
        have hb_s2 := list_sum_sub2_items b_cur.tail (fun it hit => (hb_all it (List.mem_of_mem_tail hit)).1)
        have hb_sp : (b_cur.map S5Item.deg).sum = (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum :=
          s5e1_map_deg_sum_cons b_cur (by omega)
        simp only [List.length_tail, hblen] at hb_s2
        have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by cases b_cur with | nil => simp at hblen | cons _ _ => rfl
        have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by cases c_in with | nil => simp at hclen | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c] at hall
        clear * - hall hcap_eq hb_s2 hb_sp hsum1 hb0_34 hc0_3' hc1; omega
      have hc_prev2 : (c_in[M - 1]'(by omega)).deg = 2 := by
        by_contra hne2
        have hc_prev3 : 3 ≤ (c_in[M - 1]'(by omega)).deg := by
          have := (hc_all (c_in[M - 1]'(by omega)) (List.getElem_mem _)).1; omega
        have hb_le_c_tail : ∀ i (hi : i < M),
            (b_cur[i + 1]'(by omega)).deg ≤ (c_in[i + 1]'(by omega)).deg := by
          intro i hi
          by_cases hlast : i = M - 1
          · subst hlast
            have h1 : (b_cur[M - 1 + 1]'(by omega)).deg = 2 := by
              rw [show (b_cur[M - 1 + 1]'(by omega)).deg = (b_cur[M + 1 - 1]'(by omega)).deg by congr 2; omega]
              exact hb_last2
            have h2 : (c_in[M - 1 + 1]'(by omega)).deg = 2 := by
              rw [show (c_in[M - 1 + 1]'(by omega)).deg = (c_in[M + 1 - 1]'(by omega)).deg by congr 2; omega]
              exact hc_last2
            omega
          · have hbi3 : (b_cur[i + 1]'(by omega)).deg ≤ 3 := hbtl_le3 _ (s5e1_getElem_mem_tail b_cur (i := i) (by omega))
            have hci3 : 3 ≤ (c_in[i + 1]'(by omega)).deg := by
              by_cases heq : i + 1 = M - 1
              · simpa [heq] using hc_prev3
              · have := list_pairwise_ge_getElem hcpw (i := i + 1) (j := M - 1) (by omega) (by omega); omega
            omega
        have hcap_eq : s5DcapInt b_cur c_in = (b_cur.tail.map (fun it => it.deg - 2)).sum :=
          s5e1_list_zip_min_items_left b_cur.tail c_in.tail (by simp [hblen, hclen]) (fun i hi => by
            simp only [List.getElem_tail]; have := hb_le_c_tail i (by simp [hblen] at hi; omega); omega)
        have hb_s2 := list_sum_sub2_items b_cur.tail (fun it hit => (hb_all it (List.mem_of_mem_tail hit)).1)
        have hb_sp : (b_cur.map S5Item.deg).sum = (b_cur[0]'(by omega)).deg + (b_cur.tail.map S5Item.deg).sum :=
          s5e1_map_deg_sum_cons b_cur (by omega)
        simp only [List.length_tail, hblen] at hb_s2
        have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(by omega) := by cases b_cur with | nil => simp at hblen | cons _ _ => rfl
        have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(by omega) := by cases c_in with | nil => simp at hclen | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c] at hall
        clear * - hall hcap_eq hb_s2 hb_sp hsum1 hb0_34 hc0_ge4 hc1; omega
      let idx3 := (List.finRange M).filter (fun u => decide ((b_cur[u.val + 1]'(by omega)).deg = 3))
      have hidx3_ne : idx3 ≠ [] := by
        intro hnil
        have hm : (⟨0, by omega⟩ : Fin M) ∈ idx3 := by
          refine List.mem_filter.mpr ⟨List.mem_finRange _, by simp; have := hbtl_le3 (b_cur[1]'(by omega)) (s5e1_getElem_mem_tail b_cur (i := 0) (by omega)); omega⟩
        rw [hnil] at hm; simp at hm
      let u_jb := idx3.getLast hidx3_ne
      have hu_mem : u_jb ∈ idx3 := List.getLast_mem hidx3_ne
      let jb := u_jb.val + 1
      have hjb_deg3 : (b_cur[jb]'(by omega)).deg = 3 := by
        have := (List.mem_filter.mp hu_mem).2; simpa [jb] using this
      have hbM2 : (b_cur[M]'(by omega)).deg = 2 := hb_last2
      have hcM2 : (c_in[M]'(by omega)).deg = 2 := hc_last2
      have hjb_ltM : jb < M := by
        by_contra hge
        have heq : jb = M := by omega
        have h1 : b_cur[jb]'(by omega) = b_cur[M]'(by omega) := by congr 1
        rw [h1] at hjb_deg3; omega
      have hjb_min_df : ∀ z ∈ b_cur, 3 ≤ z.deg → (b_cur[jb]'(by omega)).dF ≤ z.dF := by
        intro z hz hz3
        rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0
          exact hb3_df (b_cur[jb]'(by omega)) (s5e1_getElem_mem_tail b_cur (i := u_jb.val) (by omega)) hjb_deg3
        · have hi_deg3 : (b_cur[i]'(by omega)).deg = 3 := by
            have hmem_t : b_cur[i]'(by omega) ∈ b_cur.tail := by
              have h := s5e1_getElem_mem_tail b_cur (i := i - 1) (by omega)
              convert h using 2; omega
            have := hbtl_le3 _ hmem_t
            omega
          have hmem_i : (⟨i - 1, by omega⟩ : Fin M) ∈ idx3 :=
            List.mem_filter.mpr ⟨List.mem_finRange _, by simp [show i - 1 + 1 = i by omega, hi_deg3]⟩
          have hle_idx : i - 1 ≤ u_jb.val := by
            have hpw_idx : List.Pairwise (fun a b : Fin M => a.val < b.val) idx3 := by
              have hfr : List.Pairwise (fun a b : Fin M => a.val < b.val) (List.finRange M) :=
                List.pairwise_iff_getElem.mpr (fun a b ha hb hab => by simp [hab])
              exact hfr.filter _
            rcases List.mem_iff_getElem.mp hmem_i with ⟨p, hp, hpeq⟩
            by_cases hlast : p = idx3.length - 1
            · have heq : idx3[p]'hp = u_jb := by
                dsimp only [u_jb]; rw [List.getLast_eq_getElem]; congr 1
              rw [hpeq] at heq; exact le_of_eq (congrArg Fin.val heq)
            · have hlt := List.pairwise_iff_getElem.mp hpw_idx p (idx3.length - 1) hp (by omega) (by omega)
              rw [hpeq, ← List.getLast_eq_getElem hidx3_ne] at hlt
              exact Nat.le_of_lt hlt
          by_cases heqi : i = jb
          · subst heqi; exact le_rfl
          · have hrel := List.pairwise_iff_getElem.mp hbpw_lex i jb (by omega) (by omega) (by omega)
            dsimp only [s5LexItems] at hrel; omega
      rcases s5_pk_step_pairC_lex (Y_top := 2) (jb := jb) (jc := M) b_cur c_in (by omega) hblen hclen
        hb_all hc_all (by omega) (by omega) (by omega) ⟨0, by omega, by omega, by omega⟩
        (by rw [hjb_deg3, hcM2]; omega) (by rw [hjb_deg3, hcM2]; omega)
        (by rw [hjb_deg3]; omega) hsum1 hsum2 hsrc (fun _ => hsrb)
        (by have h0 : c_in.filter (fun it : S5Item => decide (it.deg < 2)) = [] :=
              List.filter_eq_nil_iff.mpr (fun x hx => by have := (hc_all x hx).1; simp; omega)
            rw [h0]; simp) with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn_hd, hcnlex, hcn_all, hcn_hd, hbn_eq, hcn_eq,
         hs1', hs2', hwms, hcms, hds', hdF', hsrc', _, hsrb', _, _⟩
      rw [Nat.add_sub_cancel] at hbnl hcnl hs1' hsrc' hsrb'
      have hb_sub : ∀ it ∈ bn, it ∈ b_cur := fun it hit => by
        have hm : it ∈ (b_cur[jb]'(by omega) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
      have hsr_sub : sr - ((b_cur[jb]'(by omega)).deg - 2) = sr - 1 := by rw [hjb_deg3]
      rw [hsr_sub] at hs1' hds' hsrc' hsrb'
      have hb0_in_bn : b_cur[0]'(by omega) ∈ bn := by
        classical
        have hcard := congrArg (Multiset.count (b_cur[0]'(by omega))) hbn_eq
        by_cases heq : b_cur[0]'(by omega) = b_cur[jb]'(by omega)
        · have h2 : 2 ≤ Multiset.count (b_cur[0]'(by omega)) (b_cur : Multiset S5Item) := by
            have hle : (b_cur[0]'(by omega) ::ₘ b_cur[jb]'(by omega) ::ₘ 0) ≤ (b_cur : Multiset S5Item) := by
              have hpop := (listPopAt_props b_cur (j := jb) (by omega)).2
              have h0in : b_cur[0]'(by omega) ∈ listPopAt b_cur jb := by
                dsimp only [listPopAt]; apply List.mem_append_left
                exact List.mem_iff_getElem.mpr ⟨0, by simp [hblen]; omega, by simp⟩
              have h1 : (b_cur[0]'(by omega) ::ₘ 0) ≤ (listPopAt b_cur jb : Multiset S5Item) :=
                Multiset.singleton_le.mpr (Multiset.mem_coe.mpr h0in)
              rw [← hpop, ← Multiset.cons_coe, Multiset.cons_swap]
              exact Multiset.cons_le_cons (b_cur[jb]'(by omega)) h1
            have := Multiset.count_le_of_le (b_cur[0]'(by omega)) hle
            rw [← heq] at this
            simp only [Multiset.count_cons_self, Multiset.count_zero] at this
            omega
          rw [← heq] at hcard
          simp only [Multiset.count_cons_self] at hcard
          exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by omega))
        · have h1 : 1 ≤ Multiset.count (b_cur[0]'(by omega)) (b_cur : Multiset S5Item) :=
            Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.getElem_mem _))
          rw [Multiset.count_cons_of_ne heq] at hcard
          exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by omega))
      have hbn0_degdf : (bn[0]'(by omega)).deg = (b_cur[0]'(by omega)).deg ∧
          (bn[0]'(by omega)).dF = (b_cur[0]'(by omega)).dF := by
        have h1 : s5LexItems (b_cur[0]'(by omega)) (bn[0]'(by omega)) := by
          rcases List.mem_iff_getElem.mp (hb_sub _ (List.getElem_mem _)) with ⟨i, hi, heq⟩
          rw [← heq]; by_cases hi0 : i = 0; subst hi0; dsimp only [s5LexItems]; omega
          exact List.pairwise_iff_getElem.mp hbpw_lex 0 i (by omega) (by omega) (by omega)
        have h2 : s5LexItems (bn[0]'(by omega)) (b_cur[0]'(by omega)) := by
          rcases List.mem_iff_getElem.mp hb0_in_bn with ⟨i, hi, heq⟩
          rw [← heq]; by_cases hi0 : i = 0; subst hi0; dsimp only [s5LexItems]; omega
          exact List.pairwise_iff_getElem.mp hbnlex 0 i (by omega) (by omega) (by omega)
        dsimp only [s5LexItems] at h1 h2; omega
      have hbn_tl3 : ∀ z ∈ bn.tail, z.deg ≤ 3 := by
        intro z hz
        rcases List.mem_iff_getElem.mp hz with ⟨i, hi, rfl⟩
        simp only [List.getElem_tail]
        by_contra hgt
        have hz4 : (bn[i + 1]'(by simp [hbnl] at hi; omega)).deg = 4 := by
          have hm := hb_sub (bn[i + 1]'(by simp [hbnl] at hi; omega)) (List.getElem_mem _)
          rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hkeq⟩
          by_cases hk0 : k = 0
          · subst hk0; rw [← hkeq] at hgt ⊢; clear * - hb0_34 hgt; omega
          · have hmt : b_cur[k]'hk ∈ b_cur.tail := by
              have h := s5e1_getElem_mem_tail b_cur (i := k - 1) (by omega)
              convert h using 2; omega
            have := hbtl_le3 _ hmt; rw [hkeq] at this; clear * - this hgt; omega
        have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn :=
          hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
        have h0_4 : 4 ≤ (bn[0]'(by clear * - hbnl hM4; omega)).deg := by
          have := list_pairwise_ge_getElem hbn_pw (i := 0) (j := i + 1) (Nat.zero_lt_succ _) (by simp [hbnl] at hi; omega)
          clear * - this hz4; omega
        have h1_4 : 4 ≤ (bn[1]'(by clear * - hbnl hM4; omega)).deg := by
          by_cases hi0 : i = 0
          · subst hi0; exact le_of_eq hz4.symm
          · have := list_pairwise_ge_getElem hbn_pw (i := 1) (j := i + 1) (by omega) (by simp [hbnl] at hi; omega)
            clear * - this hz4; omega
        have h2_ge4 : 2 ≤ (bn.filter (fun it => decide (4 ≤ it.deg))).length :=
          s5e1_filter_ge4_ge2 bn (by clear * - hbnl hM4; omega) h0_4 h1_4
        have h1_ge4 : (b_cur.filter (fun it => decide (4 ≤ it.deg))).length ≤ 1 :=
          s5e1_filter_ge4_le1 b_cur hbtl_le3
        have hflt := congrArg (fun m => (m.filter (fun it : S5Item => 4 ≤ it.deg)).card) hbn_eq
        rw [Multiset.filter_cons_of_neg (bn : Multiset S5Item) (by rw [hjb_deg3]; omega)] at hflt
        simp only [Multiset.filter_coe, Multiset.coe_card] at hflt
        clear * - hflt h2_ge4 h1_ge4; omega
      have hbn_last2 : (bn[M - 1]'(by omega)).deg = 2 := by
        have hlast_in : b_cur[M]'(by omega) ∈ bn := by
          classical
          have hne : b_cur[M]'(by omega) ≠ b_cur[jb]'(by omega) := fun h => by
            have := congrArg S5Item.deg h; clear * - this hbM2 hjb_deg3; omega
          have hcard := congrArg (Multiset.count (b_cur[M]'(by omega))) hbn_eq
          have h1 : 1 ≤ Multiset.count (b_cur[M]'(by omega)) (b_cur : Multiset S5Item) :=
            Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.getElem_mem _))
          rw [Multiset.count_cons_of_ne hne] at hcard
          exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by omega))
        rcases List.mem_iff_getElem.mp hlast_in with ⟨i, hi, heq⟩
        have hge2 := (hbn_all (bn[M - 1]'(by omega)) (List.getElem_mem _)).1
        have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn :=
          hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
        by_cases hlast : i = M - 1
        · subst hlast; rw [heq]; simpa using hb_last2
        · have := list_pairwise_ge_getElem hbn_pw (i := i) (j := M - 1) (by omega) (by omega)
          rw [heq] at this; omega
      have hcn_last2 : (cn[M - 1]'(by omega)).deg = 2 := by
        have hcnt2 : 2 ≤ (c_in.filter (fun it => it.deg = 2)).length := by
          have h1 : (c_in[M - 1]'(by omega)).deg = 2 := hc_prev2
          have h2 : (c_in[M]'(by omega)).deg = 2 := by simpa using hc_last2
          have hle : (c_in[M - 1]'(by omega) ::ₘ c_in[M]'(by omega) ::ₘ 0) ≤ (c_in : Multiset S5Item) := by
            have hpop := (listPopAt_props c_in (j := M) (by omega)).2
            have hm : c_in[M - 1]'(by omega) ∈ listPopAt c_in M := by
              dsimp only [listPopAt]; apply List.mem_append_left
              exact List.mem_iff_getElem.mpr ⟨M - 1, by simp [hclen]; omega, by simp⟩
            rw [← hpop, ← Multiset.cons_coe, Multiset.cons_swap]
            exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr (Multiset.mem_coe.mpr hm))
          have hf := Multiset.card_le_card (Multiset.filter_le_filter (fun it : S5Item => it.deg = 2) hle)
          simp only [Multiset.filter_cons, Multiset.filter_zero, Multiset.filter_coe, Multiset.coe_card,
            h1, h2, ↓reduceIte] at hf
          exact hf
        have hflt := congrArg (fun m => (m.filter (fun it : S5Item => it.deg = 2)).card) hcn_eq
        simp only [Multiset.filter_cons, Multiset.filter_coe] at hflt
        have hc0'_ge3 : (c_in[0]'(by omega)).deg - ((b_cur[jb]'(by omega)).deg - (c_in[M]'(by omega)).deg) ≥ 3 := by
          rw [hjb_deg3, hcM2]; omega
        have hcn_cnt2 : 1 ≤ (cn.filter (fun it => it.deg = 2)).length := by
          split_ifs at hflt <;> simp at hflt <;> omega
        rcases List.exists_mem_of_length_pos hcn_cnt2 with ⟨x, hx⟩
        rcases List.mem_filter.mp hx with ⟨hxm, hx2⟩; simp at hx2
        rcases List.mem_iff_getElem.mp hxm with ⟨i, hi, rfl⟩
        have hge2 := (hcn_all (cn[M - 1]'(by omega)) (List.getElem_mem _)).1
        have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn :=
          hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
        by_cases hlast : i = M - 1
        · subst hlast; exact hx2
        · have := list_pairwise_ge_getElem hcn_pw (i := i) (j := M - 1) (by omega) (by omega); omega
      have hcn_c2_nil : ∀ it ∈ cn, it.deg = 2 → it.ops = [] := fun it hit h2 => by
        have hm : it ∈ (c_in[M]'(by omega) ::ₘ c_in[0]'(by omega) ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hcur
        · dsimp only at h2; rw [hjb_deg3, hcM2] at h2; omega
        · exact hc2_nil it (Multiset.mem_coe.mp hcur) h2
      have hcn_ops : ∀ it ∈ cn, ∀ op ∈ it.ops, 2 ≤ s5OpDF op ∧
          ∀ z ∈ bn, 3 ≤ z.deg → s5OpDF op ≤ 2 + z.dF := fun it hit op hop => by
        have hm : it ∈ (c_in[M]'(by omega) ::ₘ c_in[0]'(by omega) ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hcur
        · rcases List.mem_cons.mp hop with rfl | hop0
          · have hcm_nil : (c_in[M]'(by omega)).ops = [] := hc2_nil _ (List.getElem_mem _) (by simpa using hc_last2)
            have hdf_eq : s5OpDF (S5Op.pairC (b_cur[jb]'(by omega)).deg (c_in[M]'(by omega)).deg
                (b_cur[jb]'(by omega)).ops (c_in[M]'(by omega)).ops) = 2 + (b_cur[jb]'(by omega)).dF := by
              simp [S5Item.dF, s5OpDF, hcm_nil, s5OpsDF]
            rw [hdf_eq]
            exact ⟨by omega, fun z hz hz3 => by have := hjb_min_df z (hb_sub z hz) hz3; omega⟩
          · have h0 := hc_ops (c_in[0]'(by omega)) (List.getElem_mem _) op hop0
            exact ⟨h0.1, fun z hz hz3 => h0.2 z (hb_sub z hz) hz3⟩
        · have h0 := hc_ops it (Multiset.mem_coe.mp hcur) op hop
          exact ⟨h0.1, fun z hz hz3 => h0.2 z (hb_sub z hz) hz3⟩
      have hbn_df_ge : s5ItemsDF b_cur + s5ItemsDF c_in ≤ s5ItemsDF bn + s5ItemsDF cn := by omega
      have hcn0_3 : 3 ≤ (cn[0]'(by omega)).deg := by
        have hne : cn ≠ [] := by intro h; rw [h] at hcnl; simp at hcnl; omega
        simpa [List.head_eq_getElem hne] using hcn_hd hne
      have hdc_eq_n : (cn.tail.filter (fun it => 3 ≤ it.deg)).length +
          (if (bn[0]'(by clear * - hbnl hM4; omega)).deg = 4 ∧ 4 ≤ (cn[0]'(by clear * - hcnl hM4; omega)).deg then 1 else 0) = dc :=
        s5_pk_phase1_b4_dc_eq b_cur c_in bn cn hM4 hb1 hblen hclen hbnl hcnl hc_all hcnlex
          hc0_3 hcn0_3 hc0_ge4 hcM2 hjb_ltM hjb_deg3 hbn0_degdf.1 hcn_eq hsum1 hsum2 (Nat.lt_of_not_le hall) hdcap_eq_dc
      have hcn_shape : ∀ it ∈ cn, s5C2Shape it := fun it hit op hop => by
        have hm : it ∈ (c_in[M]'(by omega) ::ₘ c_in[0]'(by omega) ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hcur
        · rcases List.mem_cons.mp hop with rfl | hop0
          · have hcm_nil : (c_in[M]'(by omega)).ops = [] := hc2_nil _ (List.getElem_mem _) (by simpa using hc_last2)
            have hjb_eq := s5_eq_repP21_of_all (b_cur[jb]'(by omega)).ops ((hb_shape _ (List.getElem_mem _)).2 (by omega))
            exact ⟨(b_cur[jb]'(by omega)).ops.length, by conv_lhs => rw [hjb_deg3, hcM2, hcm_nil, hjb_eq]⟩
          · exact hc_shape _ (List.getElem_mem _) op hop0
        · exact hc_shape it (Multiset.mem_coe.mp hcur) op hop
      rcases ih bn cn (sr - 1) (by omega) hb1 hc1 hbnl hcnl hbnlex hbn_all
        (by rw [hbn0_degdf.1]; exact hb0_34) hbn_tl3 hbn_last2
        (fun z hz hz3 => by
          rw [hbn0_degdf.2]
          rcases List.mem_iff_getElem.mp (hb_sub z (List.mem_of_mem_tail hz)) with ⟨i, hi, rfl⟩
          by_cases hi0 : i = 0
          · subst hi0; exact le_rfl
          · have hmt : b_cur[i]'(by omega) ∈ b_cur.tail := by
              have h := s5e1_getElem_mem_tail b_cur (i := i - 1) (by omega)
              convert h using 2; omega
            exact hb3_df _ hmt hz3)
        (fun h4 => by rw [hbn0_degdf.2]; exact hb0_deg4 (by rw [← hbn0_degdf.1]; exact h4))
        (fun it hit h3 => hb_ge3_1 it (hb_sub it hit) h3)
        (fun it hit h2 => by
          rcases hb2_1big it (hb_sub it hit) h2 with hall1 | ⟨op0, rest, hops, h3op, h3df, hle3, hr1, hrge, hr0⟩
          · exact Or.inl hall1
          · exact Or.inr ⟨op0, rest, hops, h3op, by omega, fun z hz hz3 => hle3 z (hb_sub z hz) hz3, hr1, hrge,
              by rw [hbn0_degdf.2]; exact hr0⟩)
        hcnlex hcn_all hcn0_3 hcn_last2 hcn_c2_nil hcn_ops
        hs1' hs2' hsrc' (hsrb' hsrb) (by rw [hdc_eq_n]; clear * - hall hdcap_eq_dc; omega)
        (fun it hit => hb_shape it (hb_sub it hit)) hcn_shape with
        ⟨bf, cf, srf, hbf3, hcfl, hbfl, hallf, hbflex, hbf_all, hbf0_34, hbftl, hbf1, hbflast, hbf3df,
         hbf04, hbfge3, hbf2big, hcflex, hcf_all, hcf03, hcflast, hcf2nil, hcfops, hs1f, hs2f,
         hwmsf, hcmsf, hdsf, hdff, hsrcf, hsrbf, hbf1_sr, hbf_eq, hbf_lt, hbf_sub, hbf_df0,
         hsrf_eq_dc, hbf_len_eq, hgt1_f, hdm3_f, hbf_shape, hcf_shape⟩
      have hcap_dec : s5DcapAll bn cn ≤ s5DcapAll b_cur c_in :=
        s5_pk_phase1_b4_cap_dec b_cur c_in bn cn hM4 hblen hclen hbnl hcnl hbpw hcpw hbnlex hcnlex
          hjb_ltM hjb_deg3 hcM2 hc0_ge4 hbn_eq hcn_eq
      have hbf_sr1 : 1 ≤ sr → 3 ≤ (bf[1]'(by clear * - hbf3; omega)).deg :=
        s5_pk_phase1_b4_bf1_sr b_cur c_in bn bf hM4 hblen hclen hbnl hbf3 hb0_34 hbn0_degdf.1
          hbn_tl3 hc0_ge4 (Nat.lt_of_not_le hall) hbf0_34 (fun h => hbf1 (Or.inr h)) hbf_sub hbf1_sr
      have hgt1_step := s5_pk_phase1_b4_gt1_step b_cur c_in bn cn hblen hclen hjb_ltM hjb_deg3
        hcM2 hb_ge3_1 hc2_nil hbn_eq hcn_eq
      exact ⟨bf, cf, srf, hbf3, hcfl, by clear * - hbfl; omega, hallf, hbflex, hbf_all, hbf0_34, hbftl, hbf1, hbflast, hbf3df,
        hbf04, hbfge3, hbf2big, hcflex, hcf_all, hcf03, hcflast, hcf2nil, hcfops, hs1f, hs2f,
        hwmsf.trans hwms, hcmsf.trans hcms, hdsf.trans hds', by clear * - hdff hdF'; omega, hsrcf, hsrbf,
        hbf_sr1, fun h => by clear * - hbfl h; omega, fun _ => by
          by_cases hlt' : bf.length < M
          · exact hbf_lt hlt'
          · rcases hbf_eq (by clear * - hbfl hlt'; omega) with ⟨rfl, rfl, rfl⟩; clear * - hall hallf hcap_dec; omega,
        le_trans hbf_sub (Multiset.le_iff_exists_add.mpr ⟨{b_cur[jb]'(by clear * - hjb_ltM hblen; omega)}, by
          rw [add_comm, Multiset.singleton_add]; exact hbn_eq.symm⟩),
        by rw [hbf_df0, hbn0_degdf.2],
        by rw [hsrf_eq_dc, hdc_eq_n],
        by have hsrf_lt : srf < sr := by rw [hsrf_eq_dc, hdc_eq_n]; clear * - hall hdcap_eq_dc; omega
           clear * - hbf_len_eq hsrf_lt; omega,
        by have hsrf_lt : srf < sr := by rw [hsrf_eq_dc, hdc_eq_n]; clear * - hall hdcap_eq_dc; omega
           clear * - hgt1_f hgt1_step hsrf_lt; omega,
        fun ⟨it, hit, h2, op, hop, h3⟩ => hdm3_f ⟨it, by
          have hm : it ∈ (b_cur[jb]'(by clear * - hjb_ltM hblen; omega) ::ₘ (bn : Multiset S5Item)) := by
            rw [hbn_eq]; exact Multiset.mem_coe.mpr hit
          rcases Multiset.mem_cons.mp hm with heq | hbnm
          · exfalso; rw [heq, hjb_deg3] at h2; omega
          · exact Multiset.mem_coe.mp hbnm, h2, op, hop, h3⟩, hbf_shape, hcf_shape⟩



private lemma s5_exitC2_setup_dirty_p21 {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) (hdA : p + q + t + s = d)
    (hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card) (hrc : (b.filter (2 ≤ ·)).card ≤ (c.filter (2 ≤ ·)).card)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hb_ge3 : ∃ x ∈ b, 3 ≤ x)
    (hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3)
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hco_pos : 0 < ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2)
    (hsr_pos : 0 < ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1)
    (hY2_card : (c.filter (3 ≤ ·)).card < bL.length)
    (hsr_ge : ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2 +
      (((cL.take bL.length).tail.filter (3 ≤ ·)).length + min (cL.headD 3 - 3) 1) ≤
      ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1)
    (hdirty_st : ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.2 +
      (((cL.take bL.length).tail.filter (3 ≤ ·)).length +
        if ((((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3) then 1 else 0) <
      ((cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)).2.1) :
    let st := (cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)
    let kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
    let dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
    let u0 := st.1.foldl (fun m x => if x.1 = (st.1.headD (3, 0)).1 then max m x.2 else m) 0
    let Mf := bL.length - (st.2.1 - dc)
    ∃ (bf cf : List S5Item) (b₁_fin sr_fin : ℕ) (hMf3 : 3 ≤ Mf) (hbf_l : bf.length = Mf) (hcf_l : cf.length = Mf),
      1 ≤ b₁_fin ∧ 1 ≤ c.count 1 ∧ sr_fin = s5DcapAll bf cf ∧
      List.Pairwise s5LexItems bf ∧ (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ bf, s5B2Shape it) ∧
      ((bf[0]'(by clear * - hMf3 hbf_l; omega)).deg = 3 ∨ (bf[0]'(by clear * - hMf3 hbf_l; omega)).deg = 4) ∧
      (∀ z ∈ bf.tail, z.deg ≤ 3) ∧
      3 ≤ (bf[1]'(by clear * - hMf3 hbf_l; omega)).deg ∧
      (∀ z ∈ bf.tail, z.deg = 3 → z.dF ≤ (bf[0]'(by clear * - hMf3 hbf_l; omega)).dF) ∧
      (bf[0]'(by clear * - hMf3 hbf_l; omega)).dF = u0 ∧
      (∀ it ∈ bf, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ bf, it.deg = 2 →
        (∀ op ∈ it.ops, s5OpDF op = 1) ∨
          ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
            3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF bf + s5ItemsDF cf + 6 ∧
            (∀ z ∈ bf, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
            (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
            s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧ s5OpsDF ops_rest ≤ (bf[0]'(by clear * - hMf3 hbf_l; omega)).dF) ∧
      (∀ it ∈ bf, it.deg = 2 → (∀ op ∈ it.ops, s5OpDF op = 1) → it.dF ≤ (bf[0]'(by clear * - hMf3 hbf_l; omega)).dF + 1) ∧
      List.Pairwise s5LexItems cf ∧ (∀ it ∈ cf, it.valid false) ∧ (∀ it ∈ cf, s5C2Shape it) ∧
      3 ≤ (cf[0]'(by clear * - hMf3 hcf_l; omega)).deg ∧
      (∀ it ∈ cf, it.deg = 2 → it.ops = []) ∧
      (∀ it ∈ cf, ∀ op ∈ it.ops, 2 ≤ s5OpDF op ∧ ∀ z ∈ bf, 3 ≤ z.deg → s5OpDF op ≤ 2 + z.dF) ∧
      (bf.map S5Item.deg).sum = (2 * Mf + 1) + sr_fin + c.count 1 ∧
      (bf.map S5Item.deg).sum + b₁_fin = (cf.map S5Item.deg).sum + c.count 1 ∧
      p + q + t = (2 * Mf + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁_fin + c.count 1 ∧
      d = p + q + t + sr_fin + s5ItemsDS bf + s5ItemsDS cf ∧
      (∃ it ∈ cf, it.ops ≠ []) ∧
      (((bf.map S5Item.ops).flatten ++ (cf.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
        st.2.1 - dc ∧
      ((∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr_fin + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
        fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁_fin 1 ∧
        fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate (c.count 1) 1 ∧
        x * y * z = 1 ∧ Transitive x y z) →
       ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z) := by
  intro st kc dc u0 Mf
  have hblc : bL.length ≤ cL.length := by
    have h1 := congrArg Multiset.card hbL_ms; have h2 := congrArg Multiset.card hcL_ms; simp at h1 h2; omega
  rcases s5_stage1_setup_core_p21 hb hc heuler hab hac ha_eq hdA hbr3 hrc h1b h1c hb_ge3 hc_nu3
      hbL_pw hbL_ms hcL_pw hcL_ms with
    ⟨b1, c_in, co1, b₁_fin, sr1, hM3, hb1_len, hcin_len, hcin_deg, hb1_lex, hb1_all, hb1_hd,
     hcin_lex, hcin_all, hcin_hd, hcin_nu3, hcopw, hco_bd, hb1_pos, hc1, hsum1, hsum2, hsum_f, hd1,
     hcin_df0, hcin_ds0, hops_bd, _, _, _, hstop_cond, hst_sr, hst_co, _, hu0_b1, _, hb1_hd_st, hb1_d2_le1_fn, hwrap⟩
  have hco1_ne : co1 ≠ [] := by intro h; rw [h] at hst_co; simp at hst_co; clear * - hst_co hco_pos; omega
  have hco1_pos : 1 ≤ co1.length := List.length_pos_of_ne_nil hco1_ne
  have hsr1_pos : 1 ≤ sr1 := by clear * - hst_sr hsr_pos; omega
  have hb1_ne : b1 ≠ [] := by intro h; rw [h] at hb1_len; simp at hb1_len; omega
  have hcin_ne : c_in ≠ [] := by intro h; rw [h] at hcin_len; simp at hcin_len; omega
  have hstop : ∀ hne : b1 ≠ [],
      ((b1.head hne).deg = 3 ∨ (b1.head hne).deg = 4) ∧
      (∀ z ∈ b1.tail, z.deg ≤ 3) ∧
      ((b1.head hne).deg = 4 → 0 < (b1.head hne).dF) ∧
      (∀ z ∈ b1.tail, z.deg = 3 → z.dF ≤ (b1.head hne).dF) := by
    rcases hstop_cond with hnil | h0 | h
    · exact (hco1_ne hnil).elim
    · omega
    · exact h
  have hcin_last2 : ∀ hne : c_in ≠ [], (c_in.getLast hne).deg = 2 :=
    s5_exitC_Y2_last2 hM3 hblc hcin_len hcin_deg hcin_lex hcin_all hcL_ms hY2_card
  have hcap_eq := s5_exitC_Y2_cap_eq hM3 hblc hcin_len hcin_deg
  set cap := kc + min (cL.headD 3 - 3) 1
  have hcap_c : (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 = cap := by
    dsimp only [cap, kc]; rw [hcap_eq.1, hcap_eq.2]
  have hcap_pos : 1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length + min ((c_in.headD ⟨3, []⟩).deg - 3) 1 := by
    have hnu := hcin_nu3 (by omega)
    have hhd_eq : (c_in.headD ⟨3, []⟩).deg = (c_in[0]'(by omega)).deg := by
      rcases List.exists_cons_of_ne_nil hcin_ne with ⟨u, us, hu⟩; simp [hu]
    rcases hnu with h4 | h3
    · rw [hhd_eq]; omega
    · have hm : c_in[1]'(by omega) ∈ c_in.tail := by
        have : c_in[1]'(by omega) = c_in.tail[0]'(by simp [hcin_len]; omega) := by simp [List.getElem_tail]
        rw [this]; exact List.getElem_mem _
      have hpos : 1 ≤ (c_in.tail.filter (fun it => 3 ≤ it.deg)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hm, by simp [h3]⟩)
      omega
  have hb1_all_p21 : ∀ it ∈ b1, ∀ op ∈ it.ops, op = S5Op.partC 2 1 := fun it hit op hop => by
    rcases hops_bd it hit op hop with ⟨y, k, rfl, hk1, hky, hy_le⟩
    have hy2 := hy_le _ (List.getLast_mem hcin_ne)
    rw [hcin_last2 hcin_ne] at hy2
    have hy_eq : y = 2 := by omega
    have hk_eq : k = 1 := by omega
    rw [hy_eq, hk_eq]
  have hb1_ops1 : ∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rw [hb1_all_p21 it hit op hop]; rfl
  have hb1_d2_le1 : ∀ it ∈ b1, it.deg = 2 → it.dF ≤ (b1[0]'(by omega)).dF + 1 := fun it hit h2 => by
    rcases hb1_d2_le1_fn hb1_ops1 it hit h2 with h0 | ⟨w, hwin, hw3, hwle⟩
    · omega
    · have hw_le : w.dF ≤ (b1[0]'(by omega)).dF := by
        have hcons : b1 = b1.head hb1_ne :: b1.tail := (List.cons_head_tail hb1_ne).symm
        rw [hcons] at hwin; rcases List.mem_cons.mp hwin with rfl | htl
        · rw [List.head_eq_getElem hb1_ne]
        · have hw3' : w.deg = 3 := le_antisymm ((hstop hb1_ne).2.1 w htl) hw3
          have := (hstop hb1_ne).2.2.2 w htl hw3'; rw [List.head_eq_getElem hb1_ne] at this; exact this
      omega
  let d3_loc := s5SortNatAsc ((b1.filter (fun it => it.deg == 3)).map S5Item.dF)
  rcases s5SortNatAsc_props ((b1.filter (fun it => it.deg == 3)).map S5Item.dF) with ⟨hd3l_ms, hd3l_pw⟩
  rcases s5_b4_looped12_loop_sim_p21 co1.length b1 c_in co1 b₁_fin sr1 d3_loc rfl (by rw [hb1_len]; exact hM3)
      hb1_pos hc1 (by rw [hb1_len, hcin_len]) hb1_lex hb1_all (fun hne => (hstop hne).1) (hstop hb1_ne).2.1
      (fun hne => (hstop hne).2.2.2) hcin_lex hcin_all hcin_hd hcap_pos hcopw hco_bd
      (by rw [hb1_len]; exact hsum1) hsum2 hd3l_pw hd3l_ms
      (fun it hit => ⟨Or.inl (hb1_all_p21 it hit), fun _ => hb1_all_p21 it hit⟩) with
    ⟨b2, c2, co2, sr2, hb2_3, hc2_len, hb2_len, hco2_len, hsr2_eq, hb2_lex, hb2_all, hb2_hd, hb2_tl3, hb2_dom,
     hc2_lex, hc2_all, hc2_0, hc2_kc, hc2_hd, _, _, hs1_2, hs2_2, hwms_2, hcms_2, hds_2, hdf_2,
     _, hb2_sub3, hsr2_1_fn, hb2_2, hc2_last2_fn, hb2_last2_fn, _, hgt1_2, _, _, _, _, _, hb2_shape⟩
  rw [hcap_c] at hb2_len hco2_len hsr2_eq hdf_2 hgt1_2 hb2_last2_fn
  have hdc_cap : dc ≤ cap := by
    dsimp only [dc, cap]; split_ifs with h; exact Nat.add_le_add_left (by clear * - h; omega) _; exact Nat.le_add_right _ _
  have hstp_co : (if sr1 ≤ cap then 0 else min co1.length (sr1 - cap)) = co1.length := by
    have hsr_ge' : co1.length + cap ≤ sr1 := by
      dsimp only [st, cap, kc] at hsr_ge ⊢; rw [hst_sr, hst_co] at hsr_ge; exact hsr_ge
    rw [if_neg (by clear * - hsr_ge' hco1_pos; omega), min_eq_left (by clear * - hsr_ge'; omega)]
  rw [hstp_co] at hb2_len hco2_len hsr2_eq hdf_2 hgt1_2 hb2_last2_fn
  have hco2_nil : co2 = [] := List.eq_nil_of_length_eq_zero (by rw [hco2_len]; clear * -; omega)
  subst hco2_nil
  simp only [List.length_nil, List.sum_nil, Multiset.coe_nil, add_zero] at hs1_2 hs2_2 hcms_2
  let M2 := b2.length
  have hsr2_1 : 1 ≤ sr2 := hsr2_1_fn hsr1_pos
  have hb2_ne : b2 ≠ [] := by intro h; rw [h] at hb2_3; simp at hb2_3
  have hc2_ne : c2 ≠ [] := by intro h; rw [h] at hc2_len; simp at hc2_len; omega
  have hb2_0 : (b2[0]'(by clear * - hb2_3; omega)).deg = 3 ∨ (b2[0]'(by clear * - hb2_3; omega)).deg = 4 := by
    rw [← List.head_eq_getElem hb2_ne, (hb2_hd hb2_ne).1]; exact (hstop hb1_ne).1
  have hb2_last2 : (b2[M2 - 1]'(by dsimp only [M2]; clear * - hb2_3; omega)).deg = 2 := by
    rw [← List.getLast_eq_getElem hb2_ne]; exact hb2_last2_fn hb1_ne (Or.inr (by clear * - hco1_pos; omega)) hb2_ne
  have hc2_last2 : (c2[M2 - 1]'(by omega)).deg = 2 := by
    have := hc2_last2_fn hcin_ne (hcin_last2 hcin_ne) hc2_ne
    rw [List.getLast_eq_getElem hc2_ne] at this; simpa [hc2_len, M2] using this
  have hb2_deg4 : (b2[0]'(by omega)).deg = 4 → 0 < (b2[0]'(by omega)).dF := fun h4 => by
    rw [← List.head_eq_getElem hb2_ne, (hb2_hd hb2_ne).1] at h4
    rw [← List.head_eq_getElem hb2_ne, (hb2_hd hb2_ne).2]; exact (hstop hb1_ne).2.2.1 h4
  have hb2_ge3_1 : ∀ it ∈ b2, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit h3 op hop =>
    hb1_ops1 it (hb2_sub3 it hit h3) op hop
  have hc2_df0 : s5ItemsDF c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hc2_all it hit).2, s5OpsDF])
  have hc2_ds0 : s5ItemsDS c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hc2_all it hit).2, s5OpsDS])
  have hc2_bext0 : s5ItemsBExt c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hc2_all it hit).2, s5OpsBExt])
  have hc2_cext0 : s5ItemsCExt c2 = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hc2_all it hit).2, s5OpsCExt])
  have hcin_bext0 : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hcin_all it hit).2, s5OpsBExt])
  have hcin_cext0 : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hcin_all it hit).2, s5OpsCExt])
  have hb2_1big : ∀ it ∈ b2, it.deg = 2 →
      (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
          3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF b2 + s5ItemsDF c2 + 6 ∧
          (∀ z ∈ b2, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
          (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
          s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧ s5OpsDF ops_rest ≤ (b2[0]'(by omega)).dF := fun it hit h2 => by
    rcases hb2_2 it hit h2 with hin1 | ⟨op0, rest, hops, h3, h3df, hle3, hr_in, hrge, hr0⟩
    · exact Or.inl (hb1_ops1 it hin1)
    · exact Or.inr ⟨op0, rest, hops, h3, by rw [hc2_df0, add_zero]; exact h3df, hle3,
        fun op hop => by rcases hr_in op hop with ⟨u, hu, _, hopu⟩; exact hb1_ops1 u hu op hopu,
        hrge, by rw [← List.head_eq_getElem hb2_ne]; exact hr0 hb2_ne⟩
  have hb2_df1 : ∀ it ∈ b2, it.deg = 2 → (∀ op ∈ it.ops, s5OpDF op = 1) →
      it.dF ≤ (b2[0]'(by omega)).dF + 1 := fun it hit h2 h1 => by
    rcases hb2_2 it hit h2 with hin1 | ⟨op0, _, hops, h3, _⟩
    · have := hb1_d2_le1 it hin1 h2
      have hhd := (hb2_hd hb2_ne).2
      rw [List.head_eq_getElem hb1_ne, List.head_eq_getElem hb2_ne] at hhd; omega
    · exfalso; have := h1 op0 (by rw [hops]; simp); omega
  have hsum_b2_le : (b2.map S5Item.deg).sum ≤ 3 * M2 := by
    have hof : (b2.map S5Item.deg).sum = ∑ i : Fin M2, (b2[i.val]'i.isLt).deg := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [M2]); intro i hi _; simp
    have hpt : ∀ i : Fin M2, (b2[i.val]'i.isLt).deg ≤
        3 + (if i.val = 0 then 1 else 0) - (if i.val = M2 - 1 then 1 else 0) := fun i => by
      by_cases h0 : i.val = 0
      · rw [if_pos h0, if_neg (by clear * - h0 hb2_3; omega)]; simp only [h0]; omega
      · by_cases hl : i.val = M2 - 1
        · rw [if_neg h0, if_pos hl]; simp only [hl]; omega
        · rw [if_neg h0, if_neg hl]
          have hmem : b2[i.val]'i.isLt ∈ b2.tail := by
            have : b2[i.val]'i.isLt = b2.tail[i.val - 1]'(by simp [M2]; have := i.isLt; omega) := by
              simp [List.getElem_tail, show i.val - 1 + 1 = i.val by omega]
            rw [this]; exact List.getElem_mem _
          exact hb2_tl3 _ hmem
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    have hrhs : (∑ i : Fin M2, (3 + (if i.val = 0 then 1 else 0) - (if i.val = M2 - 1 then 1 else 0))) = 3 * M2 := by
      have h1 : ∀ i : Fin M2, 3 + (if i.val = 0 then 1 else 0) - (if i.val = M2 - 1 then 1 else 0) +
          (if i.val = M2 - 1 then 1 else 0) = 3 + (if i.val = 0 then 1 else 0) := fun i => by split_ifs <;> omega
      have hs2 := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h1 i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs2
      have ha0 : ∑ i : Fin M2, (if i.val = 0 then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hne => by rw [if_neg (fun h => hne (Fin.ext h))]) (by simp)]; simp
      have hal : ∑ i : Fin M2, (if i.val = M2 - 1 then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨M2 - 1, by omega⟩ (fun i _ hne => by rw [if_neg (fun h => hne (Fin.ext h))]) (by simp)]; simp
      rw [ha0, hal] at hs2; clear * - hs2; omega
    rw [hof]; clear * - hs hrhs; omega
  have hsrc_2 : sr2 + 3 ≤ M2 + c.count 1 := by clear * - hsum_b2_le hs1_2 hc1; omega
  have hsrb_2 : sr2 + 3 ≤ M2 + b₁_fin := by clear * - hsum_b2_le hs1_2 hb1_pos hc1; omega
  have hdc_b2c2 : (c2.tail.filter (fun it => 3 ≤ it.deg)).length +
      (if (b2[0]'(by omega)).deg = 4 ∧ 4 ≤ (c2[0]'(by omega)).deg then 1 else 0) = dc := by
    have hc2_0_eq : (c2[0]'(by omega)).deg = cL.headD 3 := by
      have : c2.headD ⟨3, []⟩ = c2[0]'(by omega) := by
        rcases List.exists_cons_of_ne_nil hc2_ne with ⟨u, us, hu⟩; simp [hu]
      rw [← this, hc2_hd, hcap_eq.2]
    have hb2_0_eq : (b2[0]'(by omega)).deg = (st.1.headD (3, 0)).1 := by
      rw [← List.head_eq_getElem hb2_ne, (hb2_hd hb2_ne).1, hb1_hd_st hb1_ne]
    rw [hc2_kc, hcap_eq.1, hb2_0_eq, hc2_0_eq]
  have hdc_le_sr2 : (c2.tail.filter (fun it => 3 ≤ it.deg)).length +
      (if (b2[0]'(by clear * - hb2_3; omega)).deg = 4 ∧ 4 ≤ (c2[0]'(by clear * - hb2_3 hc2_len; omega)).deg then 1 else 0) ≤ sr2 := by
    rw [hdc_b2c2, hsr2_eq]
    have hsr_ge' : co1.length + cap ≤ sr1 := by
      dsimp only [st, cap, kc] at hsr_ge ⊢; rw [hst_sr, hst_co] at hsr_ge; exact hsr_ge
    clear * - hdc_cap hsr_ge'; omega
  rcases s5_pk_phase1_b4_sim_p21 M2 b2 c2 sr2 hb2_3 hb1_pos hc1 rfl hc2_len hb2_lex hb2_all hb2_0 hb2_tl3
      hb2_last2 (fun z hz hz3 => by rw [← List.head_eq_getElem hb2_ne]; exact hb2_dom hb2_ne z hz hz3) hb2_deg4
      hb2_ge3_1 hb2_1big hc2_lex (fun it hit => (hc2_all it hit).1)
      (by rw [← List.head_eq_getElem hc2_ne]; exact hc2_0 hc2_ne) hc2_last2
      (fun it hit _ => (hc2_all it hit).2)
      (fun it hit op hop => by rw [(hc2_all it hit).2] at hop; simp at hop)
      hs1_2 hs2_2 hsrc_2 hsrb_2 hdc_le_sr2 hb2_shape
      (fun it hit op hop => by rw [(hc2_all it hit).2] at hop; simp at hop) with
    ⟨bf, cf, sr_fin, hbf3, hcfl, hbfl_le, _, hbflex, hbf_all, hbf0_34, hbftl, _, _, hbf3df,
     _, hbfge3, hbf2big, hcflex, hcf_all, hcf03, _, hcf2nil, hcfops, hs1f, hs2f,
     hwmsf, hcmsf, hdsf, hdff, _, _, hbf1_sr, _, hbf_lt, hbf_sub, hbf_df0,
     hsrf_dc, hbf_len_eq, hgt1_f, _, hbf_shape, hcf_shape⟩
  rw [hdc_b2c2] at hsrf_dc
  have hbf_len_Mf : bf.length = Mf := by
    have hsr_ge' : co1.length + cap ≤ sr1 := by
      dsimp only [st, cap, kc] at hsr_ge ⊢; rw [hst_sr, hst_co] at hsr_ge; exact hsr_ge
    rw [hbf_len_eq, hsrf_dc]; dsimp only [M2, Mf]; rw [hb2_len, hb1_len, hsr2_eq, hst_sr]
    clear * - hdc_cap hsr_ge'; omega
  have hcf_len_Mf : cf.length = Mf := hcfl.trans hbf_len_Mf
  have hMf3 : 3 ≤ Mf := hbf_len_Mf ▸ hbf3
  have hb_sub : ∀ it ∈ bf, it ∈ b2 := fun it hit => Multiset.mem_coe.mp (Multiset.mem_of_le hbf_sub (Multiset.mem_coe.mpr hit))
  have hbf_lt_M2 : bf.length < M2 := by
    rw [hbf_len_eq, hsrf_dc]; dsimp only [M2]
    have hsr2_gt : dc < sr2 := by
      rw [hsr2_eq]; dsimp only [st, dc, kc] at hdirty_st ⊢; rw [hst_sr, hst_co] at hdirty_st; clear * - hdirty_st; omega
    clear * - hsr2_gt hb2_3; omega
  have hsr_eq_cap : sr_fin = s5DcapAll bf cf := hbf_lt hbf_lt_M2
  have hgt1_b1 : ((b1.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro op hop
    rcases List.mem_flatten.mp hop with ⟨ops, hops, hop_in⟩
    rcases List.mem_map.mp hops with ⟨it, hit, rfl⟩
    simp [hb1_ops1 it hit op hop_in]
  have hgt1_c2 : ((c2.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro op hop
    rcases List.mem_flatten.mp hop with ⟨ops, hops, hop_in⟩
    rcases List.mem_map.mp hops with ⟨it, hit, rfl⟩
    rw [(hc2_all it hit).2] at hop_in; simp at hop_in
  have hgt1_fin : (((bf.map S5Item.ops).flatten ++ (cf.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length =
      st.2.1 - dc := by
    rw [hgt1_f, List.filter_append, List.length_append, hgt1_2 (fun it hit _ => hb1_ops1 it hit),
      hgt1_b1, hgt1_c2, zero_add, add_zero, hsrf_dc, hsr2_eq]
    have hsr_ge' : co1.length + cap ≤ sr1 := by
      dsimp only [st, cap, kc] at hsr_ge ⊢; rw [hst_sr, hst_co] at hsr_ge; exact hsr_ge
    dsimp only [st]; rw [hst_sr]; clear * - hsr_ge' hdc_cap; omega
  have hcf_dirty : ∃ it ∈ cf, it.ops ≠ [] := by
    by_contra hcl; push Not at hcl
    have hcf_gt0 : ((cf.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro op hop
      rcases List.mem_flatten.mp hop with ⟨ops, hops, hop_in⟩
      rcases List.mem_map.mp hops with ⟨it, hit, rfl⟩
      rw [hcl it hit] at hop_in; simp at hop_in
    have hbf_le : ((bf.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length ≤
        ((b2.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length := by
      rcases Multiset.le_iff_exists_add.mp hbf_sub with ⟨rem, hrem⟩
      have h1 : ∀ L : List S5Item, ((L.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length =
          (L.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum := fun L => by
        induction L with | nil => simp | cons a r ih => simp only [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, List.sum_cons, ih]
      rw [h1 bf, h1 b2]
      have h2 := congrArg (fun m : Multiset S5Item => (m.map (fun it => (it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum) hrem
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h2; omega
    have h2_eq : ((b2.map S5Item.ops).flatten.filter (fun op => decide (2 ≤ s5OpDF op))).length = co1.length := by
      rw [hgt1_2 (fun it hit _ => hb1_ops1 it hit), hgt1_b1, zero_add]
    rw [List.filter_append, List.length_append, hcf_gt0, add_zero] at hgt1_fin
    dsimp only [st, dc, kc] at hdirty_st hgt1_fin; rw [hst_co] at hdirty_st
    clear * - hbf_le h2_eq hgt1_fin hdirty_st; omega
  have hbf_u0 : (bf[0]'(by clear * - hMf3 hbf_len_Mf; omega)).dF = u0 := by
    rw [hbf_df0, ← List.head_eq_getElem hb2_ne, (hb2_hd hb2_ne).2]; exact hu0_b1 hb1_ne
  refine ⟨bf, cf, b₁_fin, sr_fin, hMf3, hbf_len_Mf, hcf_len_Mf, hb1_pos, hc1, hsr_eq_cap,
    hbflex, hbf_all, fun it hit => (hbf_shape it hit).1,
    hbf0_34, hbftl, hbf1_sr hsr2_1, hbf3df, hbf_u0, hbfge3, hbf2big,
    fun it hit h2 h1 => by rw [hbf_df0]; exact hb2_df1 it (hb_sub it hit) h2 h1,
    hcflex, hcf_all, hcf_shape, hcf03, hcf2nil, hcfops,
    by rw [← hbf_len_Mf]; exact hs1f, hs2f,
    by rw [hc2_df0, add_zero] at hdff; dsimp only [M2] at hdff; clear * - hsum_f hdf_2 hdff hb2_len hb1_len hb2_3 hbf_len_Mf; omega,
    by rw [hc2_ds0, add_zero] at hdsf; clear * - hd1 hds_2 hdsf; omega,
    hcf_dirty, hgt1_fin, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  apply hwrap
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hcin_ds0, add_zero, hdsf, hc2_ds0, add_zero, hds_2]
  · rw [hy, hcin_bext0, add_zero, hwmsf, hc2_bext0, add_zero, hwms_2]
  · rw [hz, hcin_cext0, add_zero, hcmsf, hc2_cext0, add_zero]
    have h1 : s5ItemsCMs c2 + s5ItemsCExt b2 = s5ItemsCMs c_in + s5ItemsCExt b1 + (co1 : Multiset ℕ) := by
      have := hcms_2; rw [add_assoc (s5ItemsCMs c_in), add_comm (co1 : Multiset ℕ), ← add_assoc] at this; exact this
    rw [h1]

/-- Exit C2 (`1 <= u0`) dirty `c_fin` with `2 <= u0`. -/
def H1 : Prop :=
  ∀ (d M p q t r b c : ℕ) (B : List (ℕ × ℕ × ℕ)) (C : List (ℕ × List ℕ)),
  let df := fun u : ℕ × ℕ × ℕ => u.2.1 + u.2.2 + 2 * min u.2.2 1
  let cf := fun u : ℕ × List ℕ => (u.2.map (· + 2)).sum
  let E := (B.map df).sum; let F := (C.map cf).sum; let P := (B.map Prod.fst).sum
  let S := (B.map fun u => u.2.1 + u.2.2).sum; let T := (C.map fun u => (u.2.map (· + 1)).sum).sum
  let G := B.filter fun u => decide (0 < u.2.2); let R := Multiset.replicate
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b → 1 ≤ c →
  B.length = M → C.length = M →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ df x ≥ df y) B →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ cf x ≥ cf y) C →
  (∀ u ∈ B, 2 ≤ u.1) → (B[0]!.1 = 3 ∨ B[0]!.1 = 4) → (∀ z ∈ B.tail, z.1 ≤ 3) → 3 ≤ B[1]!.1 →
  (∀ z ∈ B.tail, z.1 = 3 → df z ≤ df B[0]!) → (∀ u ∈ B, 3 ≤ u.1 → u.2.2 = 0) →
  (∀ u ∈ B, u.1 = 2 → (u.2.2 = 0 → u.2.1 ≤ df B[0]! + 1) ∧ (0 < u.2.2 → 3 * (u.2.2 + 2) ≤ E + F + 6 ∧ (∀ z ∈ B, 3 ≤ z.1 → u.2.2 ≤ z.2.1 + 1) ∧ u.2.2 ≤ u.2.1 + 1 ∧ u.2.1 ≤ df B[0]!)) →
  3 ≤ C[0]!.1 → (∀ u ∈ C, 2 ≤ u.1 ∧ (u.1 = 2 → u.2 = []) ∧ ∀ h ∈ u.2, ∀ z ∈ B, 3 ≤ z.1 → h ≤ z.2.1) →
  P = 2 * M + 1 + r + c → P + b = (C.map Prod.fst).sum + c → p + q + t = 2 * M + 1 + E + F + b + c →
  r = min (B[0]!.1 - 3) (C[0]!.1 - 3) + ((B.tail.zip C.tail).map fun z => min (z.1.1 - 2) (z.2.1 - 2)).sum →
  (∃ u ∈ C, u.2 ≠ []) → 2 ≤ G.length + (C.map (·.2.length)).sum →
  2 ≤ B[0]!.2.1 → d = p + q + t + r + S + T →
  ∃ x y z : Perm (Fin d), fullCycleType x = t ::ₘ p ::ₘ q ::ₘ R (r + S + T) 1 ∧
  fullCycleType y = (B.map (fun u => u.1 + 2 * u.2.1 + min u.2.2 1) : Multiset ℕ) + (G.map (2 * ·.2.2 + 1) : Multiset ℕ) + ((C.map fun u => u.2.map (2 * · + 3)).flatten : Multiset ℕ) + R b 1 ∧
  fullCycleType z = (C.map (fun u => u.1 + u.2.length) : Multiset ℕ) + R ((B.map fun u => u.2.1 + u.2.2 + min u.2.2 1).sum + T) 2 + R c 1 ∧ x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`1 <= u0`) dirty `c_fin` with `u0 = 1` and all `b` `loop12` ops of `dF = 3`. -/
def H2 : Prop :=
  ∀ (d M p q t r b c : ℕ) (B : List (ℕ × ℕ × ℕ)) (C : List (ℕ × List ℕ)),
  let df := fun u : ℕ × ℕ × ℕ => u.2.1 + u.2.2 + 2 * min u.2.2 1
  let cf := fun u : ℕ × List ℕ => (u.2.map (· + 2)).sum
  let E := (B.map df).sum; let F := (C.map cf).sum; let P := (B.map Prod.fst).sum
  let S := (B.map fun u => u.2.1 + u.2.2).sum; let T := (C.map fun u => (u.2.map (· + 1)).sum).sum
  let G := B.filter fun u => decide (0 < u.2.2); let R := Multiset.replicate
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b → 1 ≤ c →
  B.length = M → C.length = M →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ df x ≥ df y) B →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ cf x ≥ cf y) C →
  (∀ u ∈ B, 2 ≤ u.1) → (B[0]!.1 = 3 ∨ B[0]!.1 = 4) → (∀ z ∈ B.tail, z.1 ≤ 3) → 3 ≤ B[1]!.1 →
  (∀ z ∈ B.tail, z.1 = 3 → df z ≤ df B[0]!) → (∀ u ∈ B, 3 ≤ u.1 → u.2.2 = 0) →
  (∀ u ∈ B, u.1 = 2 → (u.2.2 = 0 → u.2.1 ≤ df B[0]! + 1) ∧ (0 < u.2.2 → 3 * (u.2.2 + 2) ≤ E + F + 6 ∧ (∀ z ∈ B, 3 ≤ z.1 → u.2.2 ≤ z.2.1 + 1) ∧ u.2.2 ≤ u.2.1 + 1 ∧ u.2.1 ≤ df B[0]!)) →
  3 ≤ C[0]!.1 → (∀ u ∈ C, 2 ≤ u.1 ∧ (u.1 = 2 → u.2 = []) ∧ ∀ h ∈ u.2, ∀ z ∈ B, 3 ≤ z.1 → h ≤ z.2.1) →
  P = 2 * M + 1 + r + c → P + b = (C.map Prod.fst).sum + c → p + q + t = 2 * M + 1 + E + F + b + c →
  r = min (B[0]!.1 - 3) (C[0]!.1 - 3) + ((B.tail.zip C.tail).map fun z => min (z.1.1 - 2) (z.2.1 - 2)).sum →
  (∃ u ∈ C, u.2 ≠ []) → 2 ≤ G.length + (C.map (·.2.length)).sum →
  (B[0]!.2.1 = 1 ∧ ∀ u ∈ B, u.2.2 ≤ 1) → d = p + q + t + r + S + T →
  ∃ x y z : Perm (Fin d), fullCycleType x = t ::ₘ p ::ₘ q ::ₘ R (r + S + T) 1 ∧
  fullCycleType y = (B.map (fun u => u.1 + 2 * u.2.1 + min u.2.2 1) : Multiset ℕ) + (G.map (2 * ·.2.2 + 1) : Multiset ℕ) + ((C.map fun u => u.2.map (2 * · + 3)).flatten : Multiset ℕ) + R b 1 ∧
  fullCycleType z = (C.map (fun u => u.1 + u.2.length) : Multiset ℕ) + R ((B.map fun u => u.2.1 + u.2.2 + min u.2.2 1).sum + T) 2 + R c 1 ∧ x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`1 <= u0`) dirty `c_fin` with `u0 = 1`, some `dF = 4` `b` op, and no `dF = 3` `b` op. -/
def H3 : Prop :=
  ∀ (d M p q t r b c : ℕ) (B : List (ℕ × ℕ × ℕ)) (C : List (ℕ × List ℕ)),
  let df := fun u : ℕ × ℕ × ℕ => u.2.1 + u.2.2 + 2 * min u.2.2 1
  let cf := fun u : ℕ × List ℕ => (u.2.map (· + 2)).sum
  let E := (B.map df).sum; let F := (C.map cf).sum; let P := (B.map Prod.fst).sum
  let S := (B.map fun u => u.2.1 + u.2.2).sum; let T := (C.map fun u => (u.2.map (· + 1)).sum).sum
  let G := B.filter fun u => decide (0 < u.2.2); let R := Multiset.replicate
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b → 1 ≤ c →
  B.length = M → C.length = M →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ df x ≥ df y) B →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ cf x ≥ cf y) C →
  (∀ u ∈ B, 2 ≤ u.1) → (B[0]!.1 = 3 ∨ B[0]!.1 = 4) → (∀ z ∈ B.tail, z.1 ≤ 3) → 3 ≤ B[1]!.1 →
  (∀ z ∈ B.tail, z.1 = 3 → df z ≤ df B[0]!) → (∀ u ∈ B, 3 ≤ u.1 → u.2.2 = 0) →
  (∀ u ∈ B, u.1 = 2 → (u.2.2 = 0 → u.2.1 ≤ df B[0]! + 1) ∧ (0 < u.2.2 → 3 * (u.2.2 + 2) ≤ E + F + 6 ∧ (∀ z ∈ B, 3 ≤ z.1 → u.2.2 ≤ z.2.1 + 1) ∧ u.2.2 ≤ u.2.1 + 1 ∧ u.2.1 ≤ df B[0]!)) →
  3 ≤ C[0]!.1 → (∀ u ∈ C, 2 ≤ u.1 ∧ (u.1 = 2 → u.2 = []) ∧ ∀ h ∈ u.2, ∀ z ∈ B, 3 ≤ z.1 → h ≤ z.2.1) →
  P = 2 * M + 1 + r + c → P + b = (C.map Prod.fst).sum + c → p + q + t = 2 * M + 1 + E + F + b + c →
  r = min (B[0]!.1 - 3) (C[0]!.1 - 3) + ((B.tail.zip C.tail).map fun z => min (z.1.1 - 2) (z.2.1 - 2)).sum →
  (∃ u ∈ C, u.2 ≠ []) → 2 ≤ G.length + (C.map (·.2.length)).sum →
  (B[0]!.2.1 = 1 ∧ (∃ u ∈ B, 2 ≤ u.2.2) ∧ ∀ u ∈ B, u.2.2 ≠ 1) → d = p + q + t + r + S + T →
  ∃ x y z : Perm (Fin d), fullCycleType x = t ::ₘ p ::ₘ q ::ₘ R (r + S + T) 1 ∧
  fullCycleType y = (B.map (fun u => u.1 + 2 * u.2.1 + min u.2.2 1) : Multiset ℕ) + (G.map (2 * ·.2.2 + 1) : Multiset ℕ) + ((C.map fun u => u.2.map (2 * · + 3)).flatten : Multiset ℕ) + R b 1 ∧
  fullCycleType z = (C.map (fun u => u.1 + u.2.length) : Multiset ℕ) + R ((B.map fun u => u.2.1 + u.2.2 + min u.2.2 1).sum + T) 2 + R c 1 ∧ x * y * z = 1 ∧ Transitive x y z

/-- Exit C2 (`1 <= u0`) dirty `c_fin` with `u0 = 1`, some `dF = 4` `b` op, and some `dF = 3` `b` op. -/
def H4 : Prop :=
  ∀ (d M p q t r b c : ℕ) (B : List (ℕ × ℕ × ℕ)) (C : List (ℕ × List ℕ)),
  let df := fun u : ℕ × ℕ × ℕ => u.2.1 + u.2.2 + 2 * min u.2.2 1
  let cf := fun u : ℕ × List ℕ => (u.2.map (· + 2)).sum
  let E := (B.map df).sum; let F := (C.map cf).sum; let P := (B.map Prod.fst).sum
  let S := (B.map fun u => u.2.1 + u.2.2).sum; let T := (C.map fun u => (u.2.map (· + 1)).sum).sum
  let G := B.filter fun u => decide (0 < u.2.2); let R := Multiset.replicate
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b → 1 ≤ c →
  B.length = M → C.length = M →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ df x ≥ df y) B →
  List.Pairwise (fun x y => x.1 > y.1 ∨ x.1 = y.1 ∧ cf x ≥ cf y) C →
  (∀ u ∈ B, 2 ≤ u.1) → (B[0]!.1 = 3 ∨ B[0]!.1 = 4) → (∀ z ∈ B.tail, z.1 ≤ 3) → 3 ≤ B[1]!.1 →
  (∀ z ∈ B.tail, z.1 = 3 → df z ≤ df B[0]!) → (∀ u ∈ B, 3 ≤ u.1 → u.2.2 = 0) →
  (∀ u ∈ B, u.1 = 2 → (u.2.2 = 0 → u.2.1 ≤ df B[0]! + 1) ∧ (0 < u.2.2 → 3 * (u.2.2 + 2) ≤ E + F + 6 ∧ (∀ z ∈ B, 3 ≤ z.1 → u.2.2 ≤ z.2.1 + 1) ∧ u.2.2 ≤ u.2.1 + 1 ∧ u.2.1 ≤ df B[0]!)) →
  3 ≤ C[0]!.1 → (∀ u ∈ C, 2 ≤ u.1 ∧ (u.1 = 2 → u.2 = []) ∧ ∀ h ∈ u.2, ∀ z ∈ B, 3 ≤ z.1 → h ≤ z.2.1) →
  P = 2 * M + 1 + r + c → P + b = (C.map Prod.fst).sum + c → p + q + t = 2 * M + 1 + E + F + b + c →
  r = min (B[0]!.1 - 3) (C[0]!.1 - 3) + ((B.tail.zip C.tail).map fun z => min (z.1.1 - 2) (z.2.1 - 2)).sum →
  (∃ u ∈ C, u.2 ≠ []) → 2 ≤ G.length + (C.map (·.2.length)).sum →
  (B[0]!.2.1 = 1 ∧ (∃ u ∈ B, 2 ≤ u.2.2) ∧ ∃ u ∈ B, u.2.2 = 1) → d = p + q + t + r + S + T →
  ∃ x y z : Perm (Fin d), fullCycleType x = t ::ₘ p ::ₘ q ::ₘ R (r + S + T) 1 ∧
  fullCycleType y = (B.map (fun u => u.1 + 2 * u.2.1 + min u.2.2 1) : Multiset ℕ) + (G.map (2 * ·.2.2 + 1) : Multiset ℕ) + ((C.map fun u => u.2.map (2 * · + 3)).flatten : Multiset ℕ) + R b 1 ∧
  fullCycleType z = (C.map (fun u => u.1 + u.2.length) : Multiset ℕ) + R ((B.map fun u => u.2.1 + u.2.2 + min u.2.2 1).sum + T) 2 + R c 1 ∧ x * y * z = 1 ∧ Transitive x y z

section

private lemma h3_h3_h3_h4_dispatch (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4) {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_lex : List.Pairwise s5LexItems bf) (hcf_lex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_shape : ∀ it ∈ bf, s5B2Shape it) (hcf_shape : ∀ it ∈ cf, s5C2Shape it)
    (hbf_0 : (bf[0]'(by clear * - hM3 hbfl; omega)).deg = 3 ∨ (bf[0]'(by clear * - hM3 hbfl; omega)).deg = 4)
    (hbf_tl3 : ∀ z ∈ bf.tail, z.deg ≤ 3) (hbf_1 : 3 ≤ (bf[1]'(by clear * - hM3 hbfl; omega)).deg)
    (hbf_dom : ∀ z ∈ bf.tail, z.deg = 3 → z.dF ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF)
    (hbf_ge3_1 : ∀ it ∈ bf, 3 ≤ it.deg → ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbf_1big : ∀ it ∈ bf, it.deg = 2 →
      (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op0 ops_rest, it.ops = op0 :: ops_rest ∧
          3 ≤ s5OpDF op0 ∧ 3 * s5OpDF op0 ≤ s5ItemsDF bf + s5ItemsDF cf + 6 ∧
          (∀ z ∈ bf, 3 ≤ z.deg → s5OpDF op0 ≤ 3 + z.dF) ∧
          (∀ op ∈ ops_rest, s5OpDF op = 1) ∧
          s5OpDF op0 - 3 ≤ s5OpsDF ops_rest ∧ s5OpsDF ops_rest ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF)
    (hbf_df1 : ∀ it ∈ bf, it.deg = 2 → (∀ op ∈ it.ops, s5OpDF op = 1) →
      it.dF ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + 1)
    (hcf_0 : 3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg)
    (hcf_2nil : ∀ it ∈ cf, it.deg = 2 → it.ops = [])
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 2 ≤ s5OpDF op ∧ ∀ z ∈ bf, 3 ≤ z.deg → s5OpDF op ≤ 2 + z.dF)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsr_eq : sr = s5DcapAll bf cf)
    (hcf_dirty : ∃ it ∈ cf, it.ops ≠ [])
    (hu0_pos : 1 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF)
    (hgt2 : 2 ≤ (((bf.map S5Item.ops).flatten ++ (cf.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let bS := bf.map s5ItemToB2
  let cS := cf.map s5ItemToC2
  have hbf_rt : bS.map s5B2ToItem = bf := by
    dsimp only [bS]; rw [List.map_map]
    conv_rhs => rw [← List.map_id bf]
    exact List.map_congr_left (fun it hit => s5B2_roundtrip it (hbf_shape it hit))
  have hcf_rt : cS.map s5C2ToItem = cf := by
    dsimp only [cS]; rw [List.map_map]
    conv_rhs => rw [← List.map_id cf]
    exact List.map_congr_left (fun it hit => s5C2_roundtrip it (hcf_shape it hit))
  have hbS_2 : ∀ u ∈ bS, 2 ≤ u.1 := fun u hu => by
    rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩
    have h1 := (hbf_all it hit).1
    dsimp only [s5ItemToB2]; cases it.ops with | nil => exact h1 | cons o r => cases o <;> exact h1
  have hcS_2 : ∀ u ∈ cS, 2 ≤ u.1 := fun u hu => by
    rcases List.mem_map.mp hu with ⟨it, hit, rfl⟩; exact (hcf_all it hit).1
  rcases s5B2Items_eval bS hbS_2 with ⟨_, hb_deg, _, hb_df, hb_ds, hb_wm, hb_be, hb_ce, hb_flt⟩
  rcases s5C2Items_eval cS hcS_2 with ⟨_, hc_deg, _, hc_df, hc_ds, hc_cm, hc_be, hc_ce, hc_flt⟩
  rw [hbf_rt] at hb_deg hb_df hb_ds hb_wm hb_be hb_ce hb_flt
  rw [hcf_rt] at hc_deg hc_df hc_ds hc_cm hc_be hc_ce hc_flt
  have hbSl : bS.length = M := by simp [bS, hbfl]
  have hcSl : cS.length = M := by simp [cS, hcfl]
  have hbS_get : ∀ i (hi : i < M), s5B2ToItem bS[i]! = bf[i]'(hbfl.symm ▸ hi) := fun i hi => by
    rw [getElem!_pos bS i (by omega)]; simp only [bS, List.getElem_map]
    exact s5B2_roundtrip _ (hbf_shape _ (List.getElem_mem _))
  have hcS_get : ∀ i (hi : i < M), s5C2ToItem cS[i]! = cf[i]'(hcfl.symm ▸ hi) := fun i hi => by
    rw [getElem!_pos cS i (by omega)]; simp only [cS, List.getElem_map]
    exact s5C2_roundtrip _ (hcf_shape _ (List.getElem_mem _))
  have hbS_eval_at : ∀ u ∈ bS, (s5B2ToItem u).deg = u.1 ∧
      (s5B2ToItem u).dF = u.2.1 + u.2.2 + 2 * min u.2.2 1 := fun u hu =>
    ⟨(s5B2ToItem_eval u (hbS_2 u hu)).1, (s5B2ToItem_eval u (hbS_2 u hu)).2.2.1⟩
  have hcS_eval_at : ∀ u ∈ cS, (s5C2ToItem u).deg = u.1 ∧
      (s5C2ToItem u).dF = (u.2.map (· + 2)).sum := fun u hu =>
    ⟨(s5C2ToItem_eval u (hcS_2 u hu)).1, (s5C2ToItem_eval u (hcS_2 u hu)).2.2.1⟩
  have hbS_at_get : ∀ i (hi : i < M),
      bS[i]!.1 = (bf[i]'(hbfl.symm ▸ hi)).deg ∧
      bS[i]!.2.1 + bS[i]!.2.2 + 2 * min bS[i]!.2.2 1 = (bf[i]'(hbfl.symm ▸ hi)).dF := fun i hi => by
    have hmem : bS[i]! ∈ bS := by rw [getElem!_pos bS i (by omega)]; exact List.getElem_mem _
    have he := hbS_eval_at _ hmem; rw [hbS_get i hi] at he; exact ⟨he.1.symm, he.2.symm⟩
  have hcS_at_get : ∀ i (hi : i < M), cS[i]!.1 = (cf[i]'(hcfl.symm ▸ hi)).deg := fun i hi => by
    have hmem : cS[i]! ∈ cS := by rw [getElem!_pos cS i (by omega)]; exact List.getElem_mem _
    have he := hcS_eval_at _ hmem; rw [hcS_get i hi] at he; exact he.1.symm
  have hbS_pw : List.Pairwise (fun a b : ℕ × ℕ × ℕ =>
      a.1 > b.1 ∨ (a.1 = b.1 ∧ a.2.1 + a.2.2 + 2 * min a.2.2 1 ≥ b.2.1 + b.2.2 + 2 * min b.2.2 1)) bS := by
    have h1 := hbf_lex; rw [← hbf_rt, List.pairwise_map] at h1
    exact h1.imp_of_mem (fun {a b} ha hb h => by
      have ea := hbS_eval_at a ha; have eb := hbS_eval_at b hb
      dsimp only [s5LexItems] at h; rw [ea.1, eb.1, ea.2, eb.2] at h; exact h)
  have hcS_pw : List.Pairwise (fun a b : ℕ × List ℕ =>
      a.1 > b.1 ∨ (a.1 = b.1 ∧ (a.2.map (· + 2)).sum ≥ (b.2.map (· + 2)).sum)) cS := by
    have h1 := hcf_lex; rw [← hcf_rt, List.pairwise_map] at h1
    exact h1.imp_of_mem (fun {a b} ha hb h => by
      have ea := hcS_eval_at a ha; have eb := hcS_eval_at b hb
      dsimp only [s5LexItems] at h; rw [ea.1, eb.1, ea.2, eb.2] at h; exact h)
  have hbS_tl3 : ∀ z ∈ bS.tail, z.1 ≤ 3 := fun z hz => by
    have hmem : s5B2ToItem z ∈ bf.tail := by
      rw [← hbf_rt, ← List.map_tail]; exact List.mem_map_of_mem hz
    rw [← (hbS_eval_at z (List.mem_of_mem_tail hz)).1]; exact hbf_tl3 _ hmem
  have hbS_dom : ∀ z ∈ bS.tail, z.1 = 3 →
      z.2.1 + z.2.2 + 2 * min z.2.2 1 ≤ bS[0]!.2.1 + bS[0]!.2.2 + 2 * min bS[0]!.2.2 1 := fun z hz hz3 => by
    have hmem : s5B2ToItem z ∈ bf.tail := by
      rw [← hbf_rt, ← List.map_tail]; exact List.mem_map_of_mem hz
    have ez := hbS_eval_at z (List.mem_of_mem_tail hz)
    rw [← ez.2, (hbS_at_get 0 (by omega)).2]; exact hbf_dom _ hmem (by rw [ez.1]; exact hz3)
  have hbS_ge3_zero : ∀ u ∈ bS, 3 ≤ u.1 → u.2.2 = 0 := fun u hu h3 => by
    cases hk : u.2.2 with
    | zero => rfl
    | succ h =>
      exfalso
      have hmem : s5B2ToItem u ∈ bf := by rw [← hbf_rt]; exact List.mem_map_of_mem hu
      have h1 := hbf_ge3_1 _ hmem (by rw [(hbS_eval_at u hu).1]; exact h3) (.loop12 (s5RepP21 h))
        (by simp [s5B2ToItem, hk])
      simp only [s5OpDF, (s5RepP21_eval h).2.1] at h1; omega
  have hbS_0_zero : bS[0]!.2.2 = 0 :=
    hbS_ge3_zero _ (by rw [getElem!_pos bS 0 (by omega)]; exact List.getElem_mem _)
      (by rw [(hbS_at_get 0 (by omega)).1]; omega)
  have hbS_0_u0 : bS[0]!.2.1 = (bf[0]'(by clear * - hM3 hbfl; omega)).dF := by
    have := (hbS_at_get 0 (by omega)).2; rw [hbS_0_zero] at this; simpa using this
  have hbS_deg2 : ∀ u ∈ bS, u.1 = 2 →
      (u.2.2 = 0 → u.2.1 ≤ bS[0]!.2.1 + bS[0]!.2.2 + 2 * min bS[0]!.2.2 1 + 1) ∧
      (0 < u.2.2 → 3 * (u.2.2 + 2) ≤ (bS.map (fun u => u.2.1 + u.2.2 + 2 * min u.2.2 1)).sum +
          (cS.map (fun u => (u.2.map (· + 2)).sum)).sum + 6 ∧
        (∀ z ∈ bS, 3 ≤ z.1 → u.2.2 ≤ z.2.1 + 1) ∧ u.2.2 ≤ u.2.1 + 1 ∧
        u.2.1 ≤ bS[0]!.2.1 + bS[0]!.2.2 + 2 * min bS[0]!.2.2 1) := fun u hu h2 => by
    have hmem : s5B2ToItem u ∈ bf := by rw [← hbf_rt]; exact List.mem_map_of_mem hu
    have eu := hbS_eval_at u hu
    refine ⟨fun hk0 => ?_, fun hkpos => ?_⟩
    · have hall1 : ∀ op ∈ (s5B2ToItem u).ops, s5OpDF op = 1 := fun op hop => by
        simp only [s5B2ToItem, hk0] at hop
        rw [(s5RepP21_eval u.2.1).2.2.2.2.2.2.2 op hop]; rfl
      have hle := hbf_df1 _ hmem (by rw [eu.1]; exact h2) hall1
      rw [eu.2, hk0] at hle; rw [(hbS_at_get 0 (by omega)).2]; simpa using hle
    · obtain ⟨h, hk⟩ : ∃ h, u.2.2 = h + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      rcases hbf_1big _ hmem (by rw [eu.1]; exact h2) with hall1 | ⟨op0, rest, hops, _, h3df, hle3, _, hsub, hr0⟩
      · exfalso
        have h1 := hall1 (.loop12 (s5RepP21 h)) (by simp [s5B2ToItem, hk])
        simp only [s5OpDF, (s5RepP21_eval h).2.1] at h1; omega
      · simp only [s5B2ToItem, hk, List.cons.injEq] at hops
        rcases hops with ⟨rfl, rfl⟩
        have hdf0 : s5OpDF (.loop12 (s5RepP21 h)) = 3 + h := by simp [s5OpDF, (s5RepP21_eval h).2.1]
        have hdfr : s5OpsDF (s5RepP21 u.2.1) = u.2.1 := (s5RepP21_eval u.2.1).2.1
        refine ⟨by rw [← hb_df, ← hc_df]; rw [hdf0] at h3df; omega, fun z hz hz3 => ?_, by rw [hdf0, hdfr] at hsub; omega,
          by rw [hdfr] at hr0; rw [(hbS_at_get 0 (by omega)).2]; exact hr0⟩
        have hz_mem : s5B2ToItem z ∈ bf := by rw [← hbf_rt]; exact List.mem_map_of_mem hz
        have hzn := hbS_ge3_zero z hz hz3
        have hzle := hle3 _ hz_mem (by rw [(hbS_eval_at z hz).1]; exact hz3)
        rw [hdf0, (hbS_eval_at z hz).2, hzn] at hzle; simp at hzle; omega
  have hcS_all_props : ∀ u ∈ cS, 2 ≤ u.1 ∧ (u.1 = 2 → u.2 = []) ∧ ∀ h ∈ u.2, ∀ z ∈ bS, 3 ≤ z.1 → h ≤ z.2.1 := fun u hu => by
    have hmem : s5C2ToItem u ∈ cf := by rw [← hcf_rt]; exact List.mem_map_of_mem hu
    refine ⟨hcS_2 u hu, fun h2 => ?_, fun h hh z hz hz3 => ?_⟩
    · have h0 := hcf_2nil _ hmem (by rw [(hcS_eval_at u hu).1]; exact h2)
      simp only [s5C2ToItem, List.map_eq_nil_iff] at h0; exact h0
    · have hop : .pairC 3 2 (s5RepP21 h) [] ∈ (s5C2ToItem u).ops := List.mem_map_of_mem hh
      have hz_mem : s5B2ToItem z ∈ bf := by rw [← hbf_rt]; exact List.mem_map_of_mem hz
      have hzn := hbS_ge3_zero z hz hz3
      have hle := (hcf_ops _ hmem _ hop).2 _ hz_mem (by rw [(hbS_eval_at z hz).1]; exact hz3)
      simp only [s5OpDF, (s5RepP21_eval h).2.1, s5OpsDF, add_zero] at hle
      rw [(hbS_eval_at z hz).2, hzn] at hle; simp at hle; omega
  have hdcap_eq : s5DcapAll bf cf = min (bS[0]!.1 - 3) (cS[0]!.1 - 3) +
      ((bS.tail.zip cS.tail).map fun z => min (z.1.1 - 2) (z.2.1 - 2)).sum := by
    dsimp only [s5DcapAll, s5DcapInt]
    have hhb : (bf.headD ⟨3, []⟩).deg = bS[0]!.1 := by
      have hne : bf ≠ [] := by intro h; rw [h] at hbfl; simp at hbfl; omega
      rcases List.exists_cons_of_ne_nil hne with ⟨u, us, hu⟩
      have h0 := (hbS_at_get 0 (by omega)).1; simp [hu] at h0 ⊢; exact h0.symm
    have hhc : (cf.headD ⟨3, []⟩).deg = cS[0]!.1 := by
      have hne : cf ≠ [] := by intro h; rw [h] at hcfl; simp at hcfl; omega
      rcases List.exists_cons_of_ne_nil hne with ⟨u, us, hu⟩
      have h0 := hcS_at_get 0 (by omega); simp [hu] at h0 ⊢; exact h0.symm
    rw [hhb, hhc]; congr 1
    have hzip : ((bf.tail.zip cf.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))) =
        ((bS.tail.zip cS.tail).map (fun z => min (z.1.1 - 2) (z.2.1 - 2))) := by
      apply List.ext_getElem (by simp [hbfl, hcfl, hbSl, hcSl])
      intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_tail]
      have hiM : i + 1 < M := by simp [hbfl, hcfl] at hi; omega
      have h1 := (hbS_at_get (i + 1) hiM).1; rw [getElem!_pos bS (i + 1) (by omega)] at h1
      have h2 := hcS_at_get (i + 1) hiM; rw [getElem!_pos cS (i + 1) (by omega)] at h2
      rw [h1, h2]
    exact congrArg List.sum hzip
  have hcS_dirty : ∃ u ∈ cS, u.2 ≠ [] := by
    rcases hcf_dirty with ⟨it, hit, hne⟩
    refine ⟨s5ItemToC2 it, List.mem_map_of_mem hit, ?_⟩
    simp [s5ItemToC2, hne]
  have hgt2_S : 2 ≤ (bS.filter fun u => decide (0 < u.2.2)).length + (cS.map fun u => u.2.length).sum := by
    rw [List.filter_append, List.length_append, hb_flt, hc_flt] at hgt2; exact hgt2
  have hret : (∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + (bS.map fun u => u.2.1 + u.2.2).sum + (cS.map fun u => (u.2.map (· + 1)).sum).sum) 1 ∧
      fullCycleType y = (bS.map (fun u => u.1 + 2 * u.2.1 + min u.2.2 1) : Multiset ℕ) +
        (((bS.filter fun u => decide (0 < u.2.2)).map (2 * ·.2.2 + 1)) : Multiset ℕ) +
        ((cS.map fun u => u.2.map (2 * · + 3)).flatten : Multiset ℕ) + Multiset.replicate b₁ 1 ∧
      fullCycleType z = (cS.map (fun u => u.1 + u.2.length) : Multiset ℕ) +
        Multiset.replicate ((bS.map fun u => u.2.1 + u.2.2 + min u.2.2 1).sum + (cS.map fun u => (u.2.map (· + 1)).sum).sum) 2 +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
        fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
        fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    rintro ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hb_ds, hc_ds], by rw [hy, hb_wm, hb_be, hc_be],
      by rw [hz, hc_cm, hb_ce, hc_ce, Multiset.replicate_add, ← add_assoc], hxyz, htr⟩
  apply hret
  by_cases hu2 : 2 ≤ bS[0]!.2.1
  · exact hH1 d M p q t sr b₁ c₁ bS cS hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcSl hbS_pw hcS_pw
      hbS_2 (by rw [(hbS_at_get 0 (by omega)).1]; exact hbf_0) hbS_tl3
      (by rw [(hbS_at_get 1 (by omega)).1]; exact hbf_1) hbS_dom hbS_ge3_zero hbS_deg2
      (by rw [hcS_at_get 0 (by omega)]; exact hcf_0) hcS_all_props
      (by rw [← hb_deg]; exact hs1) (by rw [← hb_deg, ← hc_deg]; exact hs2)
      (by rw [← hb_df, ← hc_df]; exact hsum_f) (by rw [← hdcap_eq]; exact hsr_eq)
      hcS_dirty hgt2_S hu2 (by rw [← hb_ds, ← hc_ds]; exact hd)
  · have hu1 : bS[0]!.2.1 = 1 := by rw [hbS_0_u0] at hu2 ⊢; clear * - hu2 hu0_pos; omega
    by_cases hall1 : ∀ u ∈ bS, u.2.2 ≤ 1
    · exact hH2 d M p q t sr b₁ c₁ bS cS hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcSl hbS_pw hcS_pw
        hbS_2 (by rw [(hbS_at_get 0 (by omega)).1]; exact hbf_0) hbS_tl3
        (by rw [(hbS_at_get 1 (by omega)).1]; exact hbf_1) hbS_dom hbS_ge3_zero hbS_deg2
        (by rw [hcS_at_get 0 (by omega)]; exact hcf_0) hcS_all_props
        (by rw [← hb_deg]; exact hs1) (by rw [← hb_deg, ← hc_deg]; exact hs2)
        (by rw [← hb_df, ← hc_df]; exact hsum_f) (by rw [← hdcap_eq]; exact hsr_eq)
        hcS_dirty hgt2_S ⟨hu1, hall1⟩ (by rw [← hb_ds, ← hc_ds]; exact hd)
    · push Not at hall1
      rcases hall1 with ⟨u1, hu1_m, hgt1⟩
      have hex2 : ∃ u ∈ bS, 2 ≤ u.2.2 := ⟨u1, hu1_m, by omega⟩
      by_cases hno1 : ∀ u ∈ bS, u.2.2 ≠ 1
      · exact hH3 d M p q t sr b₁ c₁ bS cS hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcSl hbS_pw hcS_pw
          hbS_2 (by rw [(hbS_at_get 0 (by omega)).1]; exact hbf_0) hbS_tl3
          (by rw [(hbS_at_get 1 (by omega)).1]; exact hbf_1) hbS_dom hbS_ge3_zero hbS_deg2
          (by rw [hcS_at_get 0 (by omega)]; exact hcf_0) hcS_all_props
          (by rw [← hb_deg]; exact hs1) (by rw [← hb_deg, ← hc_deg]; exact hs2)
          (by rw [← hb_df, ← hc_df]; exact hsum_f) (by rw [← hdcap_eq]; exact hsr_eq)
          hcS_dirty hgt2_S ⟨hu1, hex2, hno1⟩ (by rw [← hb_ds, ← hc_ds]; exact hd)
      · push Not at hno1
        exact hH4 d M p q t sr b₁ c₁ bS cS hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hbSl hcSl hbS_pw hcS_pw
          hbS_2 (by rw [(hbS_at_get 0 (by omega)).1]; exact hbf_0) hbS_tl3
          (by rw [(hbS_at_get 1 (by omega)).1]; exact hbf_1) hbS_dom hbS_ge3_zero hbS_deg2
          (by rw [hcS_at_get 0 (by omega)]; exact hcf_0) hcS_all_props
          (by rw [← hb_deg]; exact hs1) (by rw [← hb_deg, ← hc_deg]; exact hs2)
          (by rw [← hb_df, ← hc_df]; exact hsum_f) (by rw [← hdcap_eq]; exact hsr_eq)
          hcS_dirty hgt2_S ⟨hu1, hex2, hno1⟩ (by rw [← hb_ds, ← hc_ds]; exact hd)

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c bL cL ha hb hc heuler hab hac hp2 hpq hq3 hqt hs1 ha_eq hdA
    hbr3 hrc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  have _ := ha; have _ := hs1; have _ := hge4
  dsimp only at hcond
  rcases hcond with ⟨hco_pos, hsr_pos, hY2_card, hsr_ge, hu0_pos, hMt1, hMpq, hgt2_st, hdirty_st⟩
  rcases s5_exitC2_setup_dirty_p21 hb hc heuler hab hac ha_eq hdA hbr3 hrc h1b h1c hb_ge3 hc_nu3
      hbL_pw hbL_ms hcL_pw hcL_ms hco_pos hsr_pos hY2_card hsr_ge hdirty_st with
    ⟨bf, cf, b₁_fin, sr_fin, hM3, hbfl, hcfl, hb1_pos, hc1, hsr_eq, hbf_lex, hbf_all, hbf_shape,
     hbf_0, hbf_tl3, hbf_1, hbf_dom, hbf_u0, hbf_ge3_1, hbf_1big, hbf_df1,
     hcf_lex, hcf_all, hcf_shape, hcf_0, hcf_2nil, hcf_ops, hs1, hs2, hsum_f, hd_f, hcf_dirty, hgt2_f, hwrap⟩
  set st := (cL.drop bL.length).foldl stage1Step (bL.map (·, 0), s, 0)
  set kc := ((cL.take bL.length).tail.filter (3 ≤ ·)).length
  set dc := kc + if (st.1.headD (3, 0)).1 = 4 ∧ 4 ≤ cL.headD 3 then 1 else 0
  change dc + 2 ≤ st.2.1 at hgt2_st
  change (((bf.map S5Item.ops).flatten ++ (cf.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length = st.2.1 - dc at hgt2_f
  apply hwrap
  have hgt2 : 2 ≤ (((bf.map S5Item.ops).flatten ++ (cf.map S5Item.ops).flatten).filter (fun op => decide (2 ≤ s5OpDF op))).length := by
    rw [hgt2_f]; clear * - hgt2_st; omega
  exact h3_h3_h3_h4_dispatch hH1 hH2 hH3 hH4 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1_pos hc1 bf cf hbfl hcfl
    hbf_lex hcf_lex hbf_all hcf_all hbf_shape hcf_shape hbf_0 hbf_tl3 hbf_1 hbf_dom hbf_ge3_1 hbf_1big hbf_df1
    hcf_0 hcf_2nil hcf_ops hs1 hs2 hsum_f hsr_eq hcf_dirty (by rw [hbf_u0]; exact hu0_pos) hgt2 hd_f

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
