import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1.H4.R1.H2.R1 for Exit A Over-Cap F3-A

Runs Stage 1 attachment (`m_fin <= 1`), converts `partC` to `attachC`, runs `s5_F3A_phase1a`,
and exports the resulting flat `(bF, cF) : List (ℕ × List ℕ)` state into four independent subcases:
- H1: Phase 1a terminal exit (`sr <= dcap ∨ M = 3`).
- H2: Both-dirty or E1 exit (oriented `bL.1 <= cL.1`).
- H3: Head `<= 4` exit (oriented `bH.1 <= 4 ∧ bH.1 <= cH.1`).
- H4: `5 <= bH.1 ∧ 5 <= cH.1` exit (oriented `3 <= bL.1`).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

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



private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]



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
  private def s5OpDAdd : S5Op → ℕ
    | .partC y _ => y
    | .loop12 ws => 4 + s5OpsDAdd ws
    | .pairW _ y ws cs => y + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachC x cs => x + s5OpsDAdd cs
    | .pairC x _ ws cs => x + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachW x ws => x + s5OpsDAdd ws
    | .b2c1 ws => 2 + s5OpsDAdd ws

  private def s5OpsDAdd : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDAdd op + s5OpsDAdd rest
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

private structure S5Item where
  deg : ℕ
  ops : List S5Op


private def S5Item.valid (side : Bool) (it : S5Item) : Prop :=
  2 ≤ it.deg ∧ s5OpsValid side it.ops


private def S5Item.dF (it : S5Item) : ℕ := s5OpsDF it.ops

private def S5Item.ds (it : S5Item) : ℕ := s5OpsDS it.ops

private def S5Item.dbw (it : S5Item) : ℕ := s5OpsDBW it.ops

private def S5Item.dbc (it : S5Item) : ℕ := s5OpsDBC it.ops

private def S5Item.dAdd (it : S5Item) : ℕ := s5OpsDAdd it.ops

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

/-- Sorting both `b` and `c` via `s5SortItems` never decreases `∑ min(deg - 2)`. -/

private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt0_ge2 {M n : ℕ} (h1 : n = M) (h2 : 2 ≤ M) : 0 < n := by omega

private lemma s5g_lt0_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt1_ge2 {M n : ℕ} (h1 : n = M) (h2 : 2 ≤ M) : 1 < n := by omega

private lemma s5g_lt1_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 1 < n := by omega

private lemma s5g_lt_pred_ge2 {M n : ℕ} (h1 : n = M) (h2 : 2 ≤ M) : M - 1 < n := by omega

private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private lemma s5g_lt_pred_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : M - 1 < n := by omega

private lemma s5g_lt_sub1 {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i < n := by omega

private lemma s5g_lt0_ge3 {n : ℕ} (h : 3 ≤ n) : 0 < n := by omega

private lemma s5g_lt1_ge3 {n : ℕ} (h : 3 ≤ n) : 1 < n := by omega

private lemma s5g_lt_pred_ge3 {n : ℕ} (h : 3 ≤ n) : n - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it

/-- Universal high-regime (`¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)`) terminal closer for any `co = []`
    state with `sr ≤ s5DcapAll bf cf ∨ M = 3`: dispatches `p + q - 1 ≤ min M t` to `s5_3A_universal`,
    `M = t` to `s5_originA1_Mt_finish`, and `t < M` to `s5_pk_phase2_all (Y_top := 2)` followed by
    `s5_originA1_Mt_finish` (`b_fin.length = t`) or `s5_t_lt_M_universal` (`t < b_fin.length`). -/

private lemma list_set_pop_mem {α : Type*} (L : List α) {jh jp : ℕ}
    (hjh : jh < L.length) (hjp : jp < L.length) (hne : jp ≠ jh) (x' : α) :
    x' ∈ listPopAt (L.set jh x') jp := by
  dsimp only [listPopAt]
  by_cases hlt : jh < jp
  · apply List.mem_append_left
    exact List.mem_iff_getElem.mpr ⟨jh, by simp; clear * - hjh hjp hlt; omega,
      by rw [List.getElem_take, List.getElem_set_self]⟩
  · apply List.mem_append_right
    exact List.mem_iff_getElem.mpr ⟨jh - (jp + 1), by simp; clear * - hjh hjp hlt hne; omega,
      by simp only [List.getElem_drop, show jp + 1 + (jh - (jp + 1)) = jh by clear * - hlt hne; omega,
        List.getElem_set_self]⟩

/-- Helper: any item at `k ≠ jh, k ≠ jp` survives in `listPopAt (L.set jh x') jp`. -/

private lemma list_set_pop_mem_other {α : Type*} (L : List α) {jh jp k : ℕ}
    (_hjh : jh < L.length) (hjp : jp < L.length) (hk : k < L.length)
    (hkjh : k ≠ jh) (hkjp : k ≠ jp) (x' : α) :
    L[k]'hk ∈ listPopAt (L.set jh x') jp := by
  dsimp only [listPopAt]
  by_cases hlt : k < jp
  · apply List.mem_append_left
    exact List.mem_iff_getElem.mpr ⟨k, by simp; clear * - hk hjp hlt; omega,
      by rw [List.getElem_take, List.getElem_set_ne (Ne.symm hkjh)]⟩
  · apply List.mem_append_right
    exact List.mem_iff_getElem.mpr ⟨k - (jp + 1), by simp; clear * - hk hjp hlt hkjp; omega,
      by simp only [List.getElem_drop, show jp + 1 + (k - (jp + 1)) = k by clear * - hlt hkjp; omega,
        List.getElem_set_ne (Ne.symm hkjh)]⟩

/-- A `pairW` step from `s5DcapAll b c < sr` with `hsrc : sr + 3 ≤ M + c₁` can never reach
    all-`3`s with `sr' = M' - 2`. -/

private lemma s5_no_all3_M2_pairXY {M sr c₁ : ℕ} (b b' : List S5Item) (b0 bj cj b0' : S5Item)
    (hM4 : 4 ≤ M) (hblen : b.length = M)
    (hsum1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsrc : sr + 3 ≤ M + c₁)
    (hbn_eq : (bj ::ₘ b0 ::ₘ (b' : Multiset S5Item)) = (b0' ::ₘ (b : Multiset S5Item)))
    (hb0'_in : b0' ∈ b') (hbj2 : 2 ≤ bj.deg) (hcj2 : 2 ≤ cj.deg)
    (hb0'_deg : b0'.deg = b0.deg - cj.deg) (hb0_ge : 2 + cj.deg ≤ b0.deg)
    (hsr_ge : bj.deg + cj.deg - 2 ≤ sr)
    (hb3' : ∀ it ∈ b', it.deg = 3)
    (hsr'_eq : sr - (bj.deg + cj.deg - 2) = (M - 1) - 2) : False := by
  have hbl' : b'.length = M - 1 := by
    have := congrArg Multiset.card hbn_eq; simp [hblen] at this; clear * - this hM4; omega
  have hb0'_3 : b0'.deg = 3 := hb3' b0' hb0'_in
  have hb'_sum : (b'.map S5Item.deg).sum = 3 * (M - 1) := by
    have : b'.map S5Item.deg = List.replicate (M - 1) 3 := by
      apply List.ext_getElem (by simp [hbl']); intro i hi _; simp; exact hb3' _ (List.getElem_mem _)
    rw [this, List.sum_replicate, smul_eq_mul]; omega
  have hb_sum : (b.map S5Item.deg).sum = 3 * (M - 1) + bj.deg + cj.deg := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    clear * - h1 hb'_sum hb0'_3 hb0'_deg hb0_ge; omega
  have hsr_eq : sr = M + bj.deg + cj.deg - 5 := by clear * - hsr'_eq hsr_ge hbj2 hcj2 hM4; omega
  have hc1_eq : c₁ = 1 := by clear * - hsum1 hb_sum hsr_eq hM4 hbj2 hcj2; omega
  clear * - hsrc hsr_eq hc1_eq hbj2 hcj2 hM4; omega

/-! ###### Part 5g.2: Arbitrary-Host Packing Steps & `F3-A` `Phase 1a` Loop -/

/-- Clean `pairXY` step onto arbitrary hosts `hb ≠ jb` and `hc ≠ jc` (popping clean items
    `b[jb]` and `c[jc]`), returning exact multiset equations and survival of `b0'`, `c0'`. -/

private lemma s5_pk_step_pairXY_host {M c₁ b₁ sr hb jb hc jc : ℕ}
    (b_cur c_in : List S5Item)
    (hM4 : 4 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hhbM : hb < M) (hjbM : jb < M) (hjb_ne : jb ≠ hb)
    (hhcM : hc < M) (hjcM : jc < M) (hjc_ne : jc ≠ hc)
    (hbj_nil : (b_cur[jb]'(hblen.symm ▸ hjbM)).ops = [])
    (hcj_nil : (c_in[jc]'(hclen.symm ▸ hjcM)).ops = [])
    (hb0_ge : 2 + (c_in[jc]'(hclen.symm ▸ hjcM)).deg ≤ (b_cur[hb]'(hblen.symm ▸ hhbM)).deg)
    (hc0_ge : 2 + (b_cur[jb]'(hblen.symm ▸ hjbM)).deg ≤ (c_in[hc]'(hclen.symm ▸ hhcM)).deg)
    (hb_keep3 : 3 + (c_in[jc]'(hclen.symm ▸ hjcM)).deg ≤ (b_cur[hb]'(hblen.symm ▸ hhbM)).deg ∨
      ∃ kb, ∃ hkbM : kb < M, kb ≠ hb ∧ kb ≠ jb ∧ 3 ≤ (b_cur[kb]'(hblen.symm ▸ hkbM)).deg)
    (hc_keep3 : 3 + (b_cur[jb]'(hblen.symm ▸ hjbM)).deg ≤ (c_in[hc]'(hclen.symm ▸ hhcM)).deg ∨
      ∃ kc, ∃ hkcM : kc < M, kc ≠ hc ∧ kc ≠ jc ∧ 3 ≤ (c_in[kc]'(hclen.symm ▸ hkcM)).deg)
    (hsr_ge : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg + (c_in[jc]'(hclen.symm ▸ hjcM)).deg - 2 ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
    let b0 := b_cur[hb]'(hblen.symm ▸ hhbM)
    let bj := b_cur[jb]'(hblen.symm ▸ hjbM)
    let c0 := c_in[hc]'(hclen.symm ▸ hhcM)
    let cj := c_in[jc]'(hclen.symm ▸ hjcM)
    let opW : S5Op := S5Op.attachC cj.deg []
    let opC : S5Op := S5Op.attachW bj.deg []
    let b0' : S5Item := ⟨b0.deg - cj.deg, opW :: b0.ops⟩
    let c0' : S5Item := ⟨c0.deg - bj.deg, opC :: c0.ops⟩
    let ds_step := bj.deg + cj.deg - 2
    ∃ (b_next c_next : List S5Item) (hbn : b_next.length = M - 1) (hcn : c_next.length = M - 1),
      List.Pairwise s5LexItems b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
      (3 ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbn hM4)).deg) ∧
      List.Pairwise s5LexItems c_next ∧ (∀ it ∈ c_next, it.valid false) ∧
      (3 ≤ (c_next[0]'(s5g_lt0_sub1_ge4 hcn hM4)).deg) ∧
      b0' ∈ b_next ∧ c0' ∈ c_next ∧
      (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b_cur : Multiset S5Item)) ∧
      (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - ds_step) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - ds_step) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - ds_step) + 3 ≤ (M - 1) + c₁ ∧
      (sr - ds_step) + 3 ≤ (M - 1) + b₁ ∧
      s5ItemsU1 b_next = s5ItemsU1 b_cur + 1 ∧
      s5ItemsU1 c_next = s5ItemsU1 c_in + 1 := by
  intro b0 bj c0 cj opW opC b0' c0' ds_step
  have hbj2 : 2 ≤ bj.deg := (hb_all bj (List.getElem_mem _)).1
  have hcj2 : 2 ≤ cj.deg := (hc_all cj (List.getElem_mem _)).1
  have hb0'_val : b0'.valid true :=
    ⟨by dsimp only [b0', b0, cj]; clear * - hb0_ge; omega, rfl, ⟨hcj2, trivial⟩, (hb_all b0 (List.getElem_mem _)).2⟩
  have hc0'_val : c0'.valid false :=
    ⟨by dsimp only [c0', c0, bj]; clear * - hc0_ge; omega, rfl, ⟨hbj2, trivial⟩, (hc_all c0 (List.getElem_mem _)).2⟩
  rcases list_set_pop_ms b_cur (jh := hb) (jp := jb) (by clear * - hhbM hblen; omega)
    (by clear * - hjbM hblen; omega) hjb_ne b0' with ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt (b_cur.set hb b0') jb)
  rcases s5SortItems_props (listPopAt (b_cur.set hb b0') jb) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt (b_cur.set hb b0') jb)
  change b_next.length = _ at hbnl
  have hbn_len : b_next.length = M - 1 := by clear * - hbnl hbpl hblen; omega
  have hbn_eq : (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b_cur : Multiset S5Item)) := by
    rw [hbnms]; exact hbpms
  have hb0'_in : b0' ∈ b_next := Multiset.mem_coe.mp (hbnms ▸ Multiset.mem_coe.mpr
    (list_set_pop_mem b_cur (by clear * - hhbM hblen; omega) (by clear * - hjbM hblen; omega) hjb_ne b0'))
  rcases list_set_pop_ms c_in (jh := hc) (jp := jc) (by clear * - hhcM hclen; omega)
    (by clear * - hjcM hclen; omega) hjc_ne c0' with ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt (c_in.set hc c0') jc)
  rcases s5SortItems_props (listPopAt (c_in.set hc c0') jc) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt (c_in.set hc c0') jc)
  change c_next.length = _ at hcnl
  have hcn_len : c_next.length = M - 1 := by clear * - hcnl hcpl hclen; omega
  have hcn_eq : (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) := by
    rw [hcnms]; exact hcpms
  have hc0'_in : c0' ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
    (list_set_pop_mem c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega) hjc_ne c0'))
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hb0'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hc0'_val; exact hc_all it (Multiset.mem_coe.mp hcur)
  have hbn0 : 3 ≤ (b_next[0]'(by clear * - hbn_len hM4; omega)).deg := by
    have hne : b_next ≠ [] := by intro h; rw [h] at hbn_len; simp at hbn_len; clear * - hbn_len hM4; omega
    rw [← List.head_eq_getElem_zero hne]
    rcases hb_keep3 with h03 | ⟨kb, hkbM, hkb_hb, hkb_jb, hkb3⟩
    · rcases list_head_rel_of_pairwise hbnpw hne hb0'_in with heq | hrel
      · rw [← heq]; dsimp [b0', b0, cj]; clear * - h03; omega
      · change b0'.deg ≤ (b_next.head hne).deg at hrel
        have hb0'_d : b0'.deg = b0.deg - cj.deg := rfl
        rw [hb0'_d] at hrel; dsimp only [b0, cj] at hrel; clear * - h03 hrel; omega
    · have hkb_in : b_cur[kb]'(by clear * - hkbM hblen; omega) ∈ b_next := Multiset.mem_coe.mp (hbnms ▸ Multiset.mem_coe.mpr
        (list_set_pop_mem_other b_cur (by clear * - hhbM hblen; omega) (by clear * - hjbM hblen; omega)
          (by clear * - hkbM hblen; omega) hkb_hb hkb_jb b0'))
      rcases list_head_rel_of_pairwise hbnpw hne hkb_in with heq | hrel
      · rw [← heq]; exact hkb3
      · exact le_trans hkb3 hrel
  have hcn0 : 3 ≤ (c_next[0]'(by clear * - hcn_len hM4; omega)).deg := by
    have hne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; clear * - hcn_len hM4; omega
    rw [← List.head_eq_getElem_zero hne]
    rcases hc_keep3 with h03 | ⟨kc, hkcM, hkc_hc, hkc_jc, hkc3⟩
    · rcases list_head_rel_of_pairwise hcnpw hne hc0'_in with heq | hrel
      · rw [← heq]; dsimp [c0', c0, bj]; clear * - h03; omega
      · change c0'.deg ≤ (c_next.head hne).deg at hrel
        have hc0'_d : c0'.deg = c0.deg - bj.deg := rfl
        rw [hc0'_d] at hrel; dsimp only [c0, bj] at hrel; clear * - h03 hrel; omega
    · have hkc_in : c_in[kc]'(by clear * - hkcM hclen; omega) ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
        (list_set_pop_mem_other c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega)
          (by clear * - hkcM hclen; omega) hkc_hc hkc_jc c0'))
      rcases list_head_rel_of_pairwise hcnpw hne hkc_in with heq | hrel
      · rw [← heq]; exact hkc3
      · exact le_trans hkc3 hrel
  have hb_dsum : (b_next.map S5Item.deg).sum + bj.deg + cj.deg = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, b0'] at h1
    dsimp only [b0, bj, cj] at h1 ⊢; clear * - h1 hb0_ge; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + bj.deg + cj.deg = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
    dsimp only [c0, bj, cj] at h1 ⊢; clear * - h1 hc0_ge; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hbj_df : bj.dF = 0 := by simp [bj, S5Item.dF, hbj_nil, s5OpsDF]
  have hcj_df : cj.dF = 0 := by simp [cj, S5Item.dF, hcj_nil, s5OpsDF]
  have hb0'_df : b0'.dF = 1 + b0.dF := by simp [b0', opW, S5Item.dF, s5OpsDF, s5OpDF]
  have hc0'_df : c0'.dF = 1 + c0.dF := by simp [c0', opC, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hbj_ds : bj.ds = 0 := by simp [bj, S5Item.ds, hbj_nil, s5OpsDS]
  have hcj_ds : cj.ds = 0 := by simp [cj, S5Item.ds, hcj_nil, s5OpsDS]
  have hb0'_ds : b0'.ds = (cj.deg - 1) + b0.ds := by simp [b0', opW, S5Item.ds, s5OpsDS, s5OpDS]
  have hc0'_ds : c0'.ds = (bj.deg - 1) + c0.ds := by simp [c0', opC, S5Item.ds, s5OpsDS, s5OpDS]
  have hbj_dbw : bj.dbw = 0 := by simp [bj, S5Item.dbw, hbj_nil, s5OpsDBW]
  have hcj_dbc : cj.dbc = 0 := by simp [cj, S5Item.dbc, hcj_nil, s5OpsDBC]
  have hbj_bext : bj.bExt = 0 := by simp [bj, S5Item.bExt, hbj_nil, s5OpsBExt]
  have hcj_bext : cj.bExt = 0 := by simp [cj, S5Item.bExt, hcj_nil, s5OpsBExt]
  have hbj_cext : bj.cExt = 0 := by simp [bj, S5Item.cExt, hbj_nil, s5OpsCExt]
  have hcj_cext : cj.cExt = 0 := by simp [cj, S5Item.cExt, hcj_nil, s5OpsCExt]
  have hu1_b : s5ItemsU1 b_next = s5ItemsU1 b_cur + 1 := by
    have h1 := congrArg (fun m => (m.map s5ItemU1).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hbj_u : s5ItemU1 bj = 0 := by simp [bj, s5ItemU1, hbj_nil]
    have hb0'_u : s5ItemU1 b0' = s5ItemU1 b0 + 1 := by simp [b0', opW, s5ItemU1, s5OpDF, s5OpsDF]
    dsimp only [s5ItemsU1]; clear * - h1 hbj_u hb0'_u; omega
  have hu1_c : s5ItemsU1 c_next = s5ItemsU1 c_in + 1 := by
    have h1 := congrArg (fun m => (m.map s5ItemU1).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcj_u : s5ItemU1 cj = 0 := by simp [cj, s5ItemU1, hcj_nil]
    have hc0'_u : s5ItemU1 c0' = s5ItemU1 c0 + 1 := by simp [c0', opC, s5ItemU1, s5OpDF, s5OpsDF]
    dsimp only [s5ItemsU1]; clear * - h1 hcj_u hc0'_u; omega
  refine ⟨b_next, c_next, hbn_len, hcn_len, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
    hb0'_in, hc0'_in, hbn_eq, hcn_eq,
    by dsimp only [ds_step, bj, cj] at hb_dsum hbj2 hcj2 ⊢; clear * - hb_dsum hsum1 hsr_ge hbj2 hcj2 hM4; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS, ds_step, bj, cj] at hds_b hds_c hbj_ds hcj_ds hb0'_ds hc0'_ds hbj2 hcj2 ⊢; clear * - hds_b hds_c hbj_ds hcj_ds hb0'_ds hc0'_ds hsr_ge hbj2 hcj2; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hbj_df hcj_df hb0'_df hc0'_df hM4; omega,
    by dsimp only [ds_step]; clear * - hsrc hbj2 hcj2 hM4; omega,
    by dsimp only [ds_step]; clear * - hsrb hbj2 hcj2 hM4; omega, hu1_b, hu1_c⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : b0'.deg + b0'.dbw = b0.deg + b0.dbw := by
      simp only [b0', opW, S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [b0, cj]; clear * - hb0_ge; omega
    rw [h0eq] at h1
    have h1' : s5ItemsWMs b_next + {bj.deg} = s5ItemsWMs b_cur := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      simpa [s5ItemsWMs, hbj_dbw, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (b0.deg + b0.dbw)).mp h1s
    have hb'_eq : b0'.bExt = b0.bExt := by simp [b0', opW, S5Item.bExt, s5OpsBExt, s5OpBExt]
    have hc'_eq : c0'.bExt = bj.deg ::ₘ c0.bExt := by simp [c0', opC, S5Item.bExt, s5OpsBExt, s5OpBExt, s5OpsDBW]
    rw [hb'_eq, hbj_bext, zero_add] at h2; rw [hc'_eq, hcj_bext, zero_add, ← Multiset.singleton_add] at h3
    have h23' := add_left_cancel (show (b0.bExt + c0.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (b0.bExt + c0.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {bj.deg}) by
      dsimp only [s5ItemsBExt] at *; calc _ = (b0.bExt + (b_next.map S5Item.bExt).sum) + (c0.bExt + (c_next.map S5Item.bExt).sum) := by abel
        _ = (b0.bExt + (b_cur.map S5Item.bExt).sum) + (({bj.deg} + c0.bExt) + (c_in.map S5Item.bExt).sum) := by rw [h2, h3]
        _ = _ := by abel)
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {bj.deg}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {bj.deg}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
      simp only [c0', opC, S5Item.dbc, s5OpsDBC, s5OpDBC]; dsimp only [c0, bj]; clear * - hc0_ge; omega
    rw [h0eq] at h1
    have h1' : s5ItemsCMs c_next + {cj.deg} = s5ItemsCMs c_in := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      simpa [s5ItemsCMs, hcj_dbc, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
    have hb'_eq : b0'.cExt = cj.deg ::ₘ b0.cExt := by simp [b0', opW, S5Item.cExt, s5OpsCExt, s5OpCExt, s5OpsDBC]
    have hc'_eq : c0'.cExt = c0.cExt := by simp [c0', opC, S5Item.cExt, s5OpsCExt, s5OpCExt]
    rw [hb'_eq, hbj_cext, zero_add, ← Multiset.singleton_add] at h2; rw [hc'_eq, hcj_cext, zero_add] at h3
    have h23' := add_left_cancel (show (b0.cExt + c0.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (b0.cExt + c0.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg}) by
      dsimp only [s5ItemsCExt] at *; calc _ = (b0.cExt + (b_next.map S5Item.cExt).sum) + (c0.cExt + (c_next.map S5Item.cExt).sum) := by abel
        _ = (({cj.deg} + b0.cExt) + (b_cur.map S5Item.cExt).sum) + (c0.cExt + (c_in.map S5Item.cExt).sum) := by rw [h2, h3]
        _ = _ := by abel)
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {cj.deg}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']

/-- Arbitrary-host `pairC` step onto `hc ≠ jc` in `c_in`, popping `jb` from `b_cur` and `jc` from `c_in`. -/

private lemma s5_lex_min_df_max_deg {M : ℕ} (L : List S5Item) (hM2 : 2 ≤ M) (hL : L.length = M)
    (_hlex : List.Pairwise s5LexItems L)
    (hlt : (L[M - 1]'(s5g_lt_pred_ge2 hL hM2)).deg < (L[0]'(s5g_lt0_ge2 hL hM2)).deg) :
    ∃ h, ∃ hh : h < M - 1,
      (L[h]'(s5g_lt_sub1 hL hh)).deg = (L[0]'(s5g_lt0_ge2 hL hM2)).deg ∧
      (∀ i (hi : i < M), (L[i]'(hL.symm ▸ hi)).deg = (L[0]'(s5g_lt0_ge2 hL hM2)).deg →
        (L[h]'(s5g_lt_sub1 hL hh)).dF ≤ (L[i]'(hL.symm ▸ hi)).dF) ∧
      ((L[1]'(s5g_lt1_ge2 hL hM2)).deg = (L[0]'(s5g_lt0_ge2 hL hM2)).deg →
        ∃ k, ∃ hk : k < M - 1, k ≠ h ∧
          (L[k]'(s5g_lt_sub1 hL hk)).deg = (L[0]'(s5g_lt0_ge2 hL hM2)).deg ∧
          (L[h]'(s5g_lt_sub1 hL hh)).dF ≤ (L[k]'(s5g_lt_sub1 hL hk)).dF) := by
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => (L[i.val]'(by clear * - i hL; omega)).deg = (L[0]'(by clear * - hM2 hL; omega)).deg)
  have hS_ne : S.Nonempty := ⟨⟨0, by clear * - hM2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rcases Finset.exists_min_image S (fun i : Fin M => (L[i.val]'(by clear * - i hL; omega)).dF) hS_ne with ⟨h, hhS, hmin⟩
  have hh_deg : (L[h.val]'(by clear * - h hL; omega)).deg = (L[0]'(by clear * - hM2 hL; omega)).deg := (Finset.mem_filter.mp hhS).2
  have hh_lt : h.val < M - 1 := by
    by_contra hge
    have heq : h.val = M - 1 := by clear * - h hge; omega
    have hidx : L[M - 1]'(by clear * - hM2 hL; omega) = L[h.val]'(by clear * - h hL; omega) := by
      congr 1; exact heq.symm
    have : (L[M - 1]'(by clear * - hM2 hL; omega)).deg = (L[0]'(by clear * - hM2 hL; omega)).deg :=
      (congrArg S5Item.deg hidx).trans hh_deg
    clear * - this hlt; omega
  refine ⟨h.val, hh_lt, hh_deg, fun i hi hdeg => hmin ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩), fun h1eq => ?_⟩
  by_cases hh0 : h.val = 0
  · refine ⟨1, ?_, by clear * - hh0; omega, h1eq, hmin ⟨1, by clear * - hM2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1eq⟩)⟩
    by_contra hge
    have h1last : 1 = M - 1 := by clear * - hM2 hge; omega
    have hidx : L[M - 1]'(by clear * - hM2 hL; omega) = L[1]'(by clear * - hM2 hL; omega) := by
      congr 1; exact h1last.symm
    have : (L[M - 1]'(by clear * - hM2 hL; omega)).deg = (L[0]'(by clear * - hM2 hL; omega)).deg :=
      (congrArg S5Item.deg hidx).trans h1eq
    clear * - this hlt; omega
  · exact ⟨0, by clear * - hM2; omega, Ne.symm hh0, rfl, hmin ⟨0, by clear * - hM2; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)⟩

/-- Helper: preserving `hb_d2` and `hb_d2_top` across one clean `pairXY` step in `Phase 1a`. -/

private lemma s5_phase1a_step_deg2 {M yc yc_next : ℕ} (b b_next : List S5Item) (b0 bj b0' : S5Item)
    (hM4 : 4 ≤ M) (hblen : b.length = M) (hbnl : b_next.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (hbnlex : List.Pairwise s5LexItems b_next)
    (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (_hbj_nil : bj.ops = [])
    (hyc1 : 1 ≤ yc) (hyc_le : yc ≤ yc_next)
    (hbn_eq : (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b : Multiset S5Item)))
    (hb0'_in : b0' ∈ b_next) (hb0'_deg : b0'.deg = b0.deg - yc) (hb0'_dF : b0'.dF = b0.dF + 1)
    (hb0_eq : b0.deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg)
    (hb0_ge : (b[M - 1]'(s5g_lt_pred_ge4 hblen hM4)).deg + yc ≤ b0.deg)
    (hguard : b0.deg ≥ (b[M - 1]'(s5g_lt_pred_ge4 hblen hM4)).deg + yc + 1 ∨
      ∃ w ∈ b_next, w.deg = b0.deg ∧ b0.dF ≤ w.dF ∧ w ≠ b0')
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ≤ it.deg + yc)
    (hb_d2_top : ∀ z ∈ b, z.deg = 2 → z.ops ≠ [] → (b[0]'(s5g_lt0_ge4 hblen hM4)).deg = 2 + yc →
      z.dF ≤ (b[0]'(s5g_lt0_ge4 hblen hM4)).dF + 1)
    (hstay_top : (b[1]'(s5g_lt1_ge4 hblen hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg →
      (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ∧
      (b[0]'(s5g_lt0_ge4 hblen hM4)).dF ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF) :
    (∀ z ∈ b_next, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b_next, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) ∧
    (∀ z ∈ b_next, z.deg = 2 → z.ops ≠ [] → (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg = 2 + yc_next →
      z.dF ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF + 1) := by
  have hb_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b := hblex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_next := hbnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hbn0_le : (b_next[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hblen; omega)).deg := by
    have hm : b_next[0]'(by clear * - hM4 hbnl; omega) ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp
    rw [hbn_eq] at hm
    rcases Multiset.mem_cons.mp hm with heq | hcur
    · rw [heq]; clear * - hb0'_deg hb0_eq; omega
    · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, hi_eq⟩
      rw [← hi_eq]; cases i with | zero => exact le_rfl | succ k =>
        exact list_pairwise_ge_getElem hb_pw (i := 0) (j := k + 1) (by omega) (by clear * - hi; omega)
  have hbn_dom_lex : ∀ w ∈ b_next, w.deg = (b_next[0]'(by clear * - hM4 hbnl; omega)).deg →
      w.dF ≤ (b_next[0]'(by clear * - hM4 hbnl; omega)).dF := fun w hw hwd => by
    rcases List.getElem_of_mem hw with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ k =>
      have hrel := List.pairwise_iff_getElem.mp hbnlex 0 (k + 1) (by clear * - hM4 hbnl; omega) (by clear * - hi; omega) (by omega)
      dsimp only [s5LexItems] at hrel; clear * - hrel hwd; omega
  have hmem_case : ∀ z ∈ b_next, z = b0' ∨ z ∈ b := fun z hz => by
    have hm : z ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hz]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hc; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hc)
  have hne_bn : b_next ≠ [] := by intro h; rw [h] at hbnl; simp at hbnl; clear * - hbnl hM4; omega
  constructor
  · intro z hz hz2
    by_cases hznil : z.ops = []
    · left; simp [S5Item.dF, hznil, s5OpsDF]
    · right
      rcases hmem_case z hz with rfl | hzb
      · have hxb2 : 2 ≤ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg := hb2 _ (List.getElem_mem _)
        have hnotgt : ¬ (b0.deg ≥ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg + yc + 1) := by
          clear * - hz2 hb0'_deg hxb2; omega
        rcases hguard.resolve_left hnotgt with ⟨w, hw_in, hw_deg, hw_dF, _⟩
        exact ⟨w, hw_in, by clear * - hw_deg hb0_ge hxb2 hyc1; omega, by clear * - hb0'_dF hw_dF; omega⟩
      · have hxb_eq2 : (b[M - 1]'(by clear * - hM4 hblen; omega)).deg = 2 := by
          have hlo : 2 ≤ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg := hb2 _ (List.getElem_mem _)
          rcases List.getElem_of_mem hzb with ⟨i, hi, rfl⟩
          by_cases he : i = M - 1; subst he; exact hz2
          have hge := list_pairwise_ge_getElem hb_pw (i := i) (j := M - 1) (by clear * - hi he hblen; omega) (by clear * - hM4 hblen; omega)
          clear * - hlo hge hz2; omega
        have hb0_2yc : (b[0]'(by clear * - hM4 hblen; omega)).deg = 2 + yc := by
          have h1 := hb_gap z hzb hznil; clear * - h1 hz2 hb0_ge hb0_eq hxb_eq2; omega
        have hnotgt : ¬ (b0.deg ≥ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg + yc + 1) := by
          clear * - hb0_2yc hb0_eq hxb_eq2; omega
        rcases hguard.resolve_left hnotgt with ⟨w, hw_in, hw_deg, _, _⟩
        have hb1_eq : (b[1]'(by clear * - hM4 hblen; omega)).deg = (b[0]'(by clear * - hM4 hblen; omega)).deg := by
          have hbm : w ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hw_in]
          rw [hbn_eq] at hbm
          have hw_in_b : w ∈ b := by
            rcases Multiset.mem_cons.mp hbm with rfl | hc
            · exfalso; clear * - hw_deg hb0'_deg hb0_2yc hb0_eq hyc1; omega
            · exact Multiset.mem_coe.mp hc
          have hcnt : 2 ≤ (b.filter (fun it => decide (it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg))).length := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun it => it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg)).card) hbn_eq
            simp only [Multiset.filter_cons, Multiset.filter_coe] at h1
            have hb0'_ne : b0'.deg ≠ (b[0]'(by clear * - hM4 hblen; omega)).deg := by
              clear * - hb0'_deg hb0_2yc hb0_eq hyc1; omega
            have hpos : 1 ≤ (b_next.filter (fun it => decide (it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg))).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hw_in, by simp [hw_deg, hb0_eq]⟩)
            simp only [hb0_eq, hb0'_ne, ↓reduceIte] at h1
            split_ifs at h1 <;> simp at h1 <;> clear * - h1 hpos <;> omega
          have hb1_le := list_pairwise_ge_getElem hb_pw (i := 0) (j := 1) (by omega) (by clear * - hM4 hblen; omega)
          by_contra hne1
          have hlt1 : (b[1]'(by clear * - hM4 hblen; omega)).deg < (b[0]'(by clear * - hM4 hblen; omega)).deg := by clear * - hb1_le hne1; omega
          have htl0 : ((b.tail).filter (fun it => decide (it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx; rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
            rw [List.getElem_tail]
            have hle1 : (b[k + 1]'(by simp [hblen] at hk; clear * - hk hblen; omega)).deg ≤ (b[1]'(by clear * - hM4 hblen; omega)).deg := by
              cases k with | zero => exact le_rfl | succ m =>
                exact list_pairwise_ge_getElem hb_pw (i := 1) (j := m + 2) (by omega) (by simp [hblen] at hk; clear * - hk hblen; omega)
            simp; clear * - hle1 hlt1; omega
          cases hb_eq : b with
          | nil => simp [hb_eq] at hblen; clear * - hblen hM4; omega
          | cons hd tl =>
            simp only [hb_eq, List.tail_cons, List.filter_cons] at hcnt htl0
            split_ifs at hcnt
            · simp only [List.length_cons] at hcnt; clear * - hcnt htl0; omega
            · clear * - hcnt htl0; omega
        rcases hstay_top hb1_eq with ⟨hdeg_eq, hdf_le⟩
        have hzd := hb_d2_top z hzb hz2 hznil hb0_2yc
        exact ⟨b_next[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _,
          by clear * - hdeg_eq hb0_2yc hyc1; omega, by clear * - hzd hdf_le; omega⟩
  · intro z hz hz2 hznil htop
    have hb0_2yc : (b[0]'(by clear * - hM4 hblen; omega)).deg = 2 + yc ∧ yc = yc_next := by
      have hxb_le : (b[M - 1]'(by clear * - hM4 hblen; omega)).deg ≥ 2 := hb2 _ (List.getElem_mem _)
      rcases hmem_case z hz with rfl | hzb
      · clear * - hz2 hb0'_deg hb0_eq hbn0_le htop hyc_le; omega
      · have h1 := hb_gap z hzb hznil; clear * - h1 hz2 hbn0_le htop hyc_le; omega
    rcases hmem_case z hz with rfl | hzb
    · have hnotgt : ¬ (b0.deg ≥ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg + yc + 1) := by
        have hxb2 : 2 ≤ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg := hb2 _ (List.getElem_mem _)
        clear * - hz2 hb0'_deg hxb2; omega
      rcases hguard.resolve_left hnotgt with ⟨w, hw_in, hw_deg, hw_dF, _⟩
      have hwd : w.deg = (b_next[0]'(by clear * - hM4 hbnl; omega)).deg := by clear * - hw_deg hb0_eq hb0_2yc htop; omega
      have hle := hbn_dom_lex w hw_in hwd
      clear * - hb0'_dF hw_dF hle; omega
    · have hxb_eq2 : (b[M - 1]'(by clear * - hM4 hblen; omega)).deg = 2 := by
        have hlo : 2 ≤ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg := hb2 _ (List.getElem_mem _)
        rcases List.getElem_of_mem hzb with ⟨i, hi, rfl⟩
        by_cases he : i = M - 1; subst he; exact hz2
        have hge := list_pairwise_ge_getElem hb_pw (i := i) (j := M - 1) (by clear * - hi he hblen; omega) (by clear * - hM4 hblen; omega)
        clear * - hlo hge hz2; omega
      have hnotgt : ¬ (b0.deg ≥ (b[M - 1]'(by clear * - hM4 hblen; omega)).deg + yc + 1) := by
        clear * - hb0_2yc hb0_eq hxb_eq2; omega
      rcases hguard.resolve_left hnotgt with ⟨w, hw_in, hw_deg, _, _⟩
      have hb1_eq : (b[1]'(by clear * - hM4 hblen; omega)).deg = (b[0]'(by clear * - hM4 hblen; omega)).deg := by
        have hcnt : 2 ≤ (b.filter (fun it => decide (it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg))).length := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun it => it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg)).card) hbn_eq
          simp only [Multiset.filter_cons, Multiset.filter_coe] at h1
          have hb0'_ne : b0'.deg ≠ (b[0]'(by clear * - hM4 hblen; omega)).deg := by clear * - hb0'_deg hb0_2yc hb0_eq hyc1; omega
          have hpos : 1 ≤ (b_next.filter (fun it => decide (it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hw_in, by simp [hw_deg, hb0_eq]⟩)
          simp only [hb0_eq, hb0'_ne, ↓reduceIte] at h1
          split_ifs at h1 <;> simp at h1 <;> clear * - h1 hpos <;> omega
        have hb1_le := list_pairwise_ge_getElem hb_pw (i := 0) (j := 1) (by omega) (by clear * - hM4 hblen; omega)
        by_contra hne1
        have hlt1 : (b[1]'(by clear * - hM4 hblen; omega)).deg < (b[0]'(by clear * - hM4 hblen; omega)).deg := by clear * - hb1_le hne1; omega
        have htl0 : ((b.tail).filter (fun it => decide (it.deg = (b[0]'(by clear * - hM4 hblen; omega)).deg))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro x hx; rcases List.getElem_of_mem hx with ⟨k, hk, rfl⟩
          rw [List.getElem_tail]
          have hle1 : (b[k + 1]'(by simp [hblen] at hk; clear * - hk hblen; omega)).deg ≤ (b[1]'(by clear * - hM4 hblen; omega)).deg := by
            cases k with | zero => exact le_rfl | succ m =>
              exact list_pairwise_ge_getElem hb_pw (i := 1) (j := m + 2) (by omega) (by simp [hblen] at hk; clear * - hk hblen; omega)
          simp; clear * - hle1 hlt1; omega
        cases hb_eq : b with
        | nil => simp [hb_eq] at hblen; clear * - hblen hM4; omega
        | cons hd tl =>
          simp only [hb_eq, List.tail_cons, List.filter_cons] at hcnt htl0
          split_ifs at hcnt
          · simp only [List.length_cons] at hcnt; clear * - hcnt htl0; omega
          · clear * - hcnt htl0; omega
      rcases hstay_top hb1_eq with ⟨_, hdf_le⟩
      have hzd := hb_d2_top z hzb hz2 hznil hb0_2yc.1
      clear * - hzd hdf_le; omega

/-- Helper: preserves `h5_d2` and `hbc_d2_gap` across one `Phase 1a` `pairXY` step. -/

private lemma s5_phase1a_step_extra {M b₁ sr xb yc : ℕ}
    (b b_next c c_next : List S5Item) (b0 bj b0' c0 cj c0' : S5Item)
    (hM4 : 4 ≤ M) (hblen : b.length = M) (hbnl : b_next.length = M - 1)
    (hclen : c.length = M) (hcnl : c_next.length = M - 1)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b)
    (_hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (_hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_next)
    (hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_next)
    (hxb_eq : xb = (b[M - 1]'(s5g_lt_pred_ge4 hblen hM4)).deg)
    (_hyc_eq : yc = ((c)[M - 1]'(s5g_lt_pred_ge4 hclen hM4)).deg)
    (hxb2 : 2 ≤ xb) (hyc2 : 2 ≤ yc) (hsr_ge : xb + yc - 2 ≤ sr)
    (hbn_eq : (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b : Multiset S5Item)))
    (hcn_eq : (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)))
    (hb0_eq : b0.deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg)
    (hc0_eq : c0.deg = ((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg)
    (hb0'_deg : b0'.deg = b0.deg - yc) (hc0'_deg : c0'.deg = c0.deg - xb)
    (hb0'_in : b0' ∈ b_next) (hc0'_in : c0' ∈ c_next)
    (hb_big : (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ≥ xb + yc + 1 ∨
      ((b[0]'(s5g_lt0_ge4 hblen hM4)).deg = xb + yc ∧
        (b[1]'(s5g_lt1_ge4 hblen hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg))
    (hc_big : ((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg ≥ xb + yc + 1 ∨
      (((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg = xb + yc ∧
        ((c)[1]'(s5g_lt1_ge4 hclen hM4)).deg = ((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg))
    (hbn0_le : (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ (b[0]'(s5g_lt0_ge4 hblen hM4)).deg)
    (hstay_c : ((c)[1]'(s5g_lt1_ge4 hclen hM4)).deg = ((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg →
      (c_next[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg = ((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ≤ it.deg + yc)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] → ((c)[0]'(s5g_lt0_ge4 hclen hM4)).deg ≤ it.deg + xb)
    (h5_d2b : 5 ≤ (b[0]'(s5g_lt0_ge4 hblen hM4)).deg →
      3 + sr + 2 * (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + b₁) :
    (5 ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg →
      3 + (sr - (xb + yc - 2)) + 2 * (b_next.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ (M - 1) + b₁) ∧
    ((∃ z ∈ b_next, z.deg = 2 ∧ z.ops ≠ []) →
      ∀ w ∈ c_next, w.ops ≠ [] →
        (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ w.deg + 1 ∨
        (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ (c_next[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) := by
  constructor
  · intro h5n
    have h5o : 5 ≤ (b[0]'(by clear * - hM4 hblen; omega)).deg := le_trans h5n hbn0_le
    have h5old := h5_d2b h5o
    have hcnt := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 2 ∧ z.ops ≠ [])).card) hbn_eq
    simp only [Multiset.filter_cons, Multiset.filter_coe] at hcnt
    by_cases hb0'_2 : b0'.deg = 2
    · have hyc3 : 3 ≤ yc := by clear * - hb0'_2 hb0'_deg hb0_eq h5o; omega
      have hle1 : (b_next.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤
          (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length + 1 := by
        split_ifs at hcnt <;> simp at hcnt ⊢ <;> clear * - hcnt <;> omega
      clear * - h5old hle1 hyc3 hxb2 hsr_ge hM4; omega
    · have hle0 : (b_next.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤
          (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
        have hnot : ¬ (b0'.deg = 2 ∧ b0'.ops ≠ []) := fun h => hb0'_2 h.1
        simp only [hnot, ↓reduceIte] at hcnt
        split_ifs at hcnt <;> simp at hcnt ⊢ <;> clear * - hcnt <;> omega
      clear * - h5old hle0 hxb2 hyc2 hsr_ge hM4; omega
  · rintro ⟨z, hz_in, hz2, hzne⟩ w hw_in hwne
    have hzm : z ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hz_in]
    rw [hbn_eq] at hzm
    have hxb_eq2 : xb = 2 ∧ (b[0]'(by clear * - hM4 hblen; omega)).deg ≤ 2 + yc := by
      rcases Multiset.mem_cons.mp hzm with rfl | hzb
      · clear * - hz2 hb0'_deg hb0_eq hb_big hxb2; omega
      · have hzb' : z ∈ b := Multiset.mem_coe.mp hzb
        have h1 := hb_gap z hzb' hzne
        have h2 : xb ≤ z.deg := by
          rcases List.getElem_of_mem hzb' with ⟨i, hi, rfl⟩
          rw [hxb_eq]; by_cases hl : i = M - 1; subst hl; exact le_rfl
          exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi hl hblen; omega) (by clear * - hM4 hblen; omega)
        clear * - h1 h2 hz2 hxb2; omega
    by_cases hcn0_ge : (b[0]'(by clear * - hM4 hblen; omega)).deg ≤ (c_next[0]'(by clear * - hM4 hcnl; omega)).deg
    · right; exact le_trans hbn0_le hcn0_ge
    · left
      have hc0'_le : c0'.deg ≤ (c_next[0]'(by clear * - hM4 hcnl; omega)).deg := by
        rcases List.getElem_of_mem hc0'_in with ⟨i, hi, hi_eq⟩
        rw [← hi_eq]; cases i with | zero => exact le_rfl | succ k =>
          exact list_pairwise_ge_getElem hcn_pw (i := 0) (j := k + 1) (by omega) (by clear * - hi; omega)
      have hc0_eq_2yc1 : ((c)[0]'(by clear * - hM4 hclen; omega)).deg = 2 + yc + 1 := by
        rcases hc_big with hgt | ⟨heq, h1eq⟩
        · clear * - hcn0_ge hc0'_le hc0'_deg hc0_eq hgt hxb_eq2; omega
        · have hst := hstay_c h1eq; clear * - hcn0_ge hst heq hxb_eq2; omega
      have hwm : w ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hw_in]
      rw [hcn_eq] at hwm
      rcases Multiset.mem_cons.mp hwm with rfl | hwc
      · clear * - hbn0_le hxb_eq2 hc0'_deg hc0_eq hc0_eq_2yc1; omega
      · have h1 := hc_gap w (Multiset.mem_coe.mp hwc) hwne
        clear * - hbn0_le hxb_eq2 h1 hc0_eq_2yc1; omega

/-- Helper: proves `hstay` and `hguard` for one side of a `Phase 1a` `pairXY` step. -/

private lemma s5_phase1a_step_stay_guard {M hb xb yc : ℕ} (b b_next : List S5Item) (b0' : S5Item)
    (hM4 : 4 ≤ M) (hblen : b.length = M) (hbnl : b_next.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (hbnlex : List.Pairwise s5LexItems b_next)
    (hhb_lt : hb < M - 1) (hhb_deg : (b[hb]'(s5g_lt_sub1 hblen hhb_lt)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg)
    (hhb_min : ∀ i (hi : i < M), (b[i]'(hblen.symm ▸ hi)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg →
      (b[hb]'(s5g_lt_sub1 hblen hhb_lt)).dF ≤ (b[i]'(hblen.symm ▸ hi)).dF)
    (hhb_tie : (b[1]'(s5g_lt1_ge4 hblen hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg →
      ∃ k, ∃ hk : k < M - 1, k ≠ hb ∧
        (b[k]'(s5g_lt_sub1 hblen hk)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ∧
        (b[hb]'(s5g_lt_sub1 hblen hhb_lt)).dF ≤ (b[k]'(s5g_lt_sub1 hblen hk)).dF)
    (hbn_eq : (b[M - 1]'(s5g_lt_pred_ge4 hblen hM4) ::ₘ b[hb]'(s5g_lt_sub1 hblen hhb_lt) ::ₘ
      (b_next : Multiset S5Item)) = (b0' ::ₘ (b : Multiset S5Item)))
    (hb0'_deg : b0'.deg = (b[hb]'(s5g_lt_sub1 hblen hhb_lt)).deg - yc)
    (hbn0_le : (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ (b[0]'(s5g_lt0_ge4 hblen hM4)).deg)
    (hyc2 : 2 ≤ yc)
    (hb_big : (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ≥ xb + yc + 1 ∨
      ((b[0]'(s5g_lt0_ge4 hblen hM4)).deg = xb + yc ∧
        (b[1]'(s5g_lt1_ge4 hblen hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg)) :
    ((b[1]'(s5g_lt1_ge4 hblen hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg →
      (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg = (b[0]'(s5g_lt0_ge4 hblen hM4)).deg ∧
      (b[0]'(s5g_lt0_ge4 hblen hM4)).dF ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF) ∧
    ((b[hb]'(s5g_lt_sub1 hblen hhb_lt)).deg ≥ xb + yc + 1 ∨
      ∃ w ∈ b_next, w.deg = (b[hb]'(s5g_lt_sub1 hblen hhb_lt)).deg ∧
        (b[hb]'(s5g_lt_sub1 hblen hhb_lt)).dF ≤ w.dF ∧ w ≠ b0') := by
  have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_next :=
    hbnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
  have hms_eq : (b_next : Multiset S5Item) = (listPopAt (b.set hb b0') (M - 1) : Multiset S5Item) := by
    have hms := (list_set_pop_ms b (jh := hb) (jp := M - 1) (by clear * - hhb_lt hblen; omega)
      (by clear * - hM4 hblen; omega) (by clear * - hhb_lt; omega) b0').2
    exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (hbn_eq.trans hms.symm))
  constructor
  · intro h1eq
    have hsurv : ∃ k, ∃ hk : k < M - 1, k ≠ hb ∧
        (b[k]'(by clear * - hk hblen; omega)).deg = (b[0]'(by clear * - hM4 hblen; omega)).deg ∧
        (b[0]'(by clear * - hM4 hblen; omega)).dF ≤ (b[k]'(by clear * - hk hblen; omega)).dF := by
      by_cases hh0 : hb = 0
      · refine ⟨1, by clear * - hM4; omega, by clear * - hh0; omega, h1eq, ?_⟩
        have hmin1 := hhb_min 1 (by clear * - hM4; omega) h1eq
        have h01 := List.pairwise_iff_getElem.mp hblex 0 1 (by clear * - hM4 hblen; omega) (by clear * - hM4 hblen; omega) (by omega)
        dsimp only [s5LexItems] at h01; subst hh0; clear * - hmin1 h01 h1eq; omega
      · exact ⟨0, by clear * - hM4; omega, Ne.symm hh0, rfl, le_rfl⟩
    rcases hsurv with ⟨k, hk, hkne, hk_deg, hk_df⟩
    have hkin : b[k]'(by clear * - hk hblen; omega) ∈ b_next :=
      Multiset.mem_coe.mp (hms_eq ▸ Multiset.mem_coe.mpr
        (list_set_pop_mem_other b (by clear * - hhb_lt hblen; omega) (by clear * - hM4 hblen; omega)
          (by clear * - hk hblen; omega) hkne (by clear * - hk; omega) b0'))
    rcases List.getElem_of_mem hkin with ⟨j, hj, hj_eq⟩
    have hdeg_ge : (b[k]'(by clear * - hk hblen; omega)).deg ≤ (b_next[0]'(by clear * - hM4 hbnl; omega)).deg := by
      rw [← hj_eq]; cases j with | zero => exact le_rfl | succ m =>
        exact list_pairwise_ge_getElem hbn_pw (i := 0) (j := m + 1) (by omega) (by clear * - hj; omega)
    have hdeg_eq : (b_next[0]'(by clear * - hM4 hbnl; omega)).deg = (b[0]'(by clear * - hM4 hblen; omega)).deg := by
      clear * - hdeg_ge hbn0_le hk_deg; omega
    have hdf_ge : (b[k]'(by clear * - hk hblen; omega)).dF ≤ (b_next[0]'(by clear * - hM4 hbnl; omega)).dF := by
      rw [← hj_eq]; cases j with | zero => exact le_rfl | succ m =>
        have hrel := List.pairwise_iff_getElem.mp hbnlex 0 (m + 1) (by clear * - hM4 hbnl; omega) (by clear * - hj; omega) (by omega)
        dsimp only [s5LexItems] at hrel
        have hdj : (b_next[m + 1]'hj).deg = (b[0]'(by clear * - hM4 hblen; omega)).deg := by rw [hj_eq, hk_deg]
        clear * - hrel hdj hdeg_eq; omega
    exact ⟨hdeg_eq, le_trans hk_df hdf_ge⟩
  · rcases hb_big with hgt | ⟨heq, h1eq⟩
    · exact Or.inl (by clear * - hhb_deg hgt; omega)
    · rcases hhb_tie h1eq with ⟨kb, hkb_lt, hkb_ne, hkb_deg, hkb_df⟩
      have hkin : b[kb]'(by clear * - hkb_lt hblen; omega) ∈ b_next :=
        Multiset.mem_coe.mp (hms_eq ▸ Multiset.mem_coe.mpr
          (list_set_pop_mem_other b (by clear * - hhb_lt hblen; omega) (by clear * - hM4 hblen; omega)
            (by clear * - hkb_lt hblen; omega) hkb_ne (by clear * - hkb_lt; omega) b0'))
      refine Or.inr ⟨b[kb]'(by clear * - hkb_lt hblen; omega), hkin, by clear * - hkb_deg hhb_deg; omega, hkb_df, fun h => ?_⟩
      have := congrArg S5Item.deg h; clear * - this hb0'_deg hkb_deg hhb_deg hyc2 heq; omega

/-- `F3-A` `Phase 1a`: clean `pairXY` onto min-`dF` max-deg hosts while `M ≥ 4 ∧ sr > s5DcapAll`,
    both tails are clean, `xb + yc - 2 ≤ sr`, `¬(b[0]=4 ∧ c[0]=4 ∧ xb=2 ∧ yc=2)`, and both heads
    satisfy `head ≥ xb + yc + 1 ∨ (head = xb + yc ∧ second = head)`. -/

private lemma s5_F3A_phase1a :
    ∀ (k_steps : ℕ) {M b₁ c₁ sr : ℕ} (b_cur c_in : List S5Item)
      (_ : M ≤ k_steps) (hM3 : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁)
      (hbl : b_cur.length = M) (hcl : c_in.length = M),
      List.Pairwise s5LexItems b_cur → List.Pairwise s5LexItems c_in →
      (∀ it ∈ b_cur, it.valid true) → (∀ it ∈ c_in, it.valid false) →
      (3 ≤ (b_cur[0]'(s5_lt0 hbl hM3)).deg) → (3 ≤ (c_in[0]'(s5_lt0 hcl hM3)).deg) →
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) →
      (∀ it ∈ c_in, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) →
      (∀ it ∈ b_cur, it.ops ≠ [] → (b_cur[0]'(s5_lt0 hbl hM3)).deg ≤ it.deg + (c_in[M - 1]'(s5g_lt_pred hcl hM3)).deg) →
      (∀ it ∈ c_in, it.ops ≠ [] → (c_in[0]'(s5_lt0 hcl hM3)).deg ≤ it.deg + (b_cur[M - 1]'(s5g_lt_pred hbl hM3)).deg) →
      (∀ z ∈ b_cur, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b_cur, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) →
      (∀ z ∈ c_in, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ c_in, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) →
      (∀ z ∈ b_cur, z.deg = 2 → z.ops ≠ [] → (b_cur[0]'(s5_lt0 hbl hM3)).deg = 2 + (c_in[M - 1]'(s5g_lt_pred hcl hM3)).deg →
        z.dF ≤ (b_cur[0]'(s5_lt0 hbl hM3)).dF + 1) →
      (∀ z ∈ c_in, z.deg = 2 → z.ops ≠ [] → (c_in[0]'(s5_lt0 hcl hM3)).deg = 2 + (b_cur[M - 1]'(s5g_lt_pred hbl hM3)).deg →
        z.dF ≤ (c_in[0]'(s5_lt0 hcl hM3)).dF + 1) →
      ((∀ z ∈ b_cur, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ c_in, z.deg = 2 → z.ops = [])) →
      (5 ≤ (b_cur[0]'(s5_lt0 hbl hM3)).deg →
        3 + sr + 2 * (b_cur.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + b₁) →
      (5 ≤ (c_in[0]'(s5_lt0 hcl hM3)).deg →
        3 + sr + 2 * (c_in.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁) →
      ((∃ z ∈ b_cur, z.deg = 2 ∧ z.ops ≠ []) →
        ∀ w ∈ c_in, w.ops ≠ [] → (b_cur[0]'(s5_lt0 hbl hM3)).deg ≤ w.deg + 1 ∨ (b_cur[0]'(s5_lt0 hbl hM3)).deg ≤ (c_in[0]'(s5_lt0 hcl hM3)).deg) →
      ((∃ z ∈ c_in, z.deg = 2 ∧ z.ops ≠ []) →
        ∀ w ∈ b_cur, w.ops ≠ [] → (c_in[0]'(s5_lt0 hcl hM3)).deg ≤ w.deg + 1 ∨ (c_in[0]'(s5_lt0 hcl hM3)).deg ≤ (b_cur[0]'(s5_lt0 hbl hM3)).deg) →
      (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      (3 + sr + s5ItemsU1 b_cur ≤ M + b₁) →
      (3 + sr + s5ItemsU1 c_in ≤ M + c₁) →
      (3 + sr + s5ItemsDS b_cur ≤ M + b₁) →
      (3 + sr + s5ItemsDS c_in ≤ M + c₁) →
      s5ItemsU1 c_in ≤ s5ItemsU1 b_cur →
      ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
      (s5ItemsDF b_cur + s5ItemsDF c_in = 0 →
        ¬ ((b_cur[0]'(s5_lt0 hbl hM3)).deg = 3 ∧ (c_in[0]'(s5_lt0 hcl hM3)).deg = 3)) →
      ∃ (bf cf : List S5Item) (srf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
        bf.length ≤ M ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (3 ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).deg) ∧ (3 ≤ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∧
        (∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge3 hbf3)).deg ≤ it.deg + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg) ∧
        (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg ≤ it.deg + (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg) ∧
        (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) ∧
        (∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1) ∧
        (∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → (bf[0]'(s5g_lt0_ge3 hbf3)).deg = 2 + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg →
          z.dF ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).dF + 1) ∧
        (∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg = 2 + (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg →
          z.dF ≤ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).dF + 1) ∧
        ((∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = [])) ∧
        (5 ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).deg →
          3 + srf + 2 * (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ bf.length + b₁) ∧
        (5 ≤ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg →
          3 + srf + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ bf.length + c₁) ∧
        ((∃ z ∈ bf, z.deg = 2 ∧ z.ops ≠ []) →
          ∀ w ∈ cf, w.ops ≠ [] → (bf[0]'(s5g_lt0_ge3 hbf3)).deg ≤ w.deg + 1 ∨ (bf[0]'(s5g_lt0_ge3 hbf3)).deg ≤ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg) ∧
        ((∃ z ∈ cf, z.deg = 2 ∧ z.ops ≠ []) →
          ∀ w ∈ bf, w.ops ≠ [] → (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg ≤ w.deg + 1 ∨ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).deg) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf =
          s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf =
          s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf =
          (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsU1 bf ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsU1 cf ≤ bf.length + c₁ ∧
        3 + srf + s5ItemsDS bf ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDS cf ≤ bf.length + c₁ ∧
        s5ItemsU1 cf ≤ s5ItemsU1 bf ∧
        ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ srf = bf.length - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
        (s5ItemsDF bf + s5ItemsDF cf = 0 →
          ¬ ((bf[0]'(s5g_lt0_ge3 hbf3)).deg = 3 ∧ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg = 3)) ∧
        (bf.length = 3 ∨ srf ≤ s5DcapAll bf cf ∨
          (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).ops ≠ [] ∨ (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).ops ≠ [] ∨
          srf < (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg - 2 ∨
          ((bf[0]'(s5g_lt0_ge3 hbf3)).deg = 4 ∧ (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg = 4 ∧
            (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg = 2 ∧ (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg = 2) ∨
          ((bf[0]'(s5g_lt0_ge3 hbf3)).deg < (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∨
            ((bf[0]'(s5g_lt0_ge3 hbf3)).deg = (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∧
              (bf[1]'(s5g_lt1_ge3 hbf3)).deg < (bf[0]'(s5g_lt0_ge3 hbf3)).deg)) ∨
          ((cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg < (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∨
            ((cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg = (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcf_l.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∧
              (cf[1]'(hcf_l.symm ▸ s5g_lt1_ge3 hbf3)).deg < (cf[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg))) := by
  intro k_steps
  induction k_steps with
  | zero => intro M _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M b₁ c₁ sr b_cur c_in hMk hM3 hb1 hc1 hblen hclen hblex hclex hb_all hc_all hb0 hc0
      hb_att hc_att hb_gap hc_gap hb_d2 hc_d2 hb_d2t hc_d2t hone2 h5_d2b h5_d2c hbc_d2g hcb_d2g
      hsum1 hsum2 hsrc hsrb hub_b hub_c hds_b hds_c hule hna3 hn33
    by_cases hexit : M = 3 ∨ sr ≤ s5DcapAll b_cur c_in ∨
        (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).ops ≠ [] ∨
        (c_in[M - 1]'(by clear * - hM3 hclen; omega)).ops ≠ [] ∨
        sr < (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).deg + (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg - 2 ∨
        ((b_cur[0]'(by clear * - hM3 hblen; omega)).deg = 4 ∧ (c_in[0]'(by clear * - hM3 hclen; omega)).deg = 4 ∧
          (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).deg = 2 ∧ (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg = 2) ∨
        ((b_cur[0]'(by clear * - hM3 hblen; omega)).deg < (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).deg + (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg ∨
          ((b_cur[0]'(by clear * - hM3 hblen; omega)).deg = (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).deg + (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg ∧
            (b_cur[1]'(by clear * - hM3 hblen; omega)).deg < (b_cur[0]'(by clear * - hM3 hblen; omega)).deg)) ∨
        ((c_in[0]'(by clear * - hM3 hclen; omega)).deg < (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).deg + (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg ∨
          ((c_in[0]'(by clear * - hM3 hclen; omega)).deg = (b_cur[M - 1]'(by clear * - hM3 hblen; omega)).deg + (c_in[M - 1]'(by clear * - hM3 hclen; omega)).deg ∧
            (c_in[1]'(by clear * - hM3 hclen; omega)).deg < (c_in[0]'(by clear * - hM3 hclen; omega)).deg))
    · exact ⟨b_cur, c_in, sr, by clear * - hM3 hblen; omega, by clear * - hblen hclen; omega, by clear * - hblen; omega,
        hblex, hclex, hb_all, hc_all, hb0, hc0, hb_att, hc_att,
        by simpa [hblen] using hb_gap, by simpa [hblen] using hc_gap, hb_d2, hc_d2,
        by simpa [hblen] using hb_d2t, by simpa [hblen] using hc_d2t, hone2,
        by simpa [hblen] using h5_d2b, by simpa [hblen] using h5_d2c,
        hbc_d2g, hcb_d2g,
        by simpa [hblen] using hsum1, hsum2, rfl, rfl, rfl, by simp [hblen],
        by simpa [hblen] using hsrc, by simpa [hblen] using hsrb,
        by simpa [hblen] using hub_b, by simpa [hblen] using hub_c,
        by simpa [hblen] using hds_b, by simpa [hblen] using hds_c,
        hule,
        by simpa [hblen] using hna3, hn33, by simpa [hblen] using hexit⟩
    have hM4 : 4 ≤ M := by
      have : M ≠ 3 := fun h => hexit (Or.inl h)
      clear * - hM3 this; omega
    have hover : s5DcapAll b_cur c_in < sr := by
      have : ¬ (sr ≤ s5DcapAll b_cur c_in) := fun h => hexit (Or.inr (Or.inl h))
      clear * - this; omega
    let xb := (b_cur[M - 1]'(by clear * - hM4 hblen; omega)).deg
    let yc := (c_in[M - 1]'(by clear * - hM4 hclen; omega)).deg
    have hxb2 : 2 ≤ xb := (hb_all _ (List.getElem_mem _)).1
    have hyc2 : 2 ≤ yc := (hc_all _ (List.getElem_mem _)).1
    have hbt_nil : (b_cur[M - 1]'(by clear * - hM4 hblen; omega)).ops = [] :=
      Classical.not_not.mp (fun h => hexit (Or.inr (Or.inr (Or.inl h))))
    have hct_nil : (c_in[M - 1]'(by clear * - hM4 hclen; omega)).ops = [] :=
      Classical.not_not.mp (fun h => hexit (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hsr_ge : xb + yc - 2 ≤ sr := by
      have : ¬ (sr < xb + yc - 2) := fun h => hexit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      clear * - this; omega
    have hEQ4 : ¬ ((b_cur[0]'(by clear * - hM4 hblen; omega)).deg = 4 ∧
        (c_in[0]'(by clear * - hM4 hclen; omega)).deg = 4 ∧ xb = 2 ∧ yc = 2) :=
      fun h => hexit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur := hblex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in := hclex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hb_big : (b_cur[0]'(by clear * - hM4 hblen; omega)).deg ≥ xb + yc + 1 ∨
        ((b_cur[0]'(by clear * - hM4 hblen; omega)).deg = xb + yc ∧
          (b_cur[1]'(by clear * - hM4 hblen; omega)).deg = (b_cur[0]'(by clear * - hM4 hblen; omega)).deg) := by
      have hb1_le := list_pairwise_ge_getElem hbpw (i := 0) (j := 1) (by omega) (by clear * - hM4 hblen; omega)
      by_contra hnb
      exact hexit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - hnb hb1_le; omega))))))))
    have hc_big : (c_in[0]'(by clear * - hM4 hclen; omega)).deg ≥ xb + yc + 1 ∨
        ((c_in[0]'(by clear * - hM4 hclen; omega)).deg = xb + yc ∧
          (c_in[1]'(by clear * - hM4 hclen; omega)).deg = (c_in[0]'(by clear * - hM4 hclen; omega)).deg) := by
      have hc1_le := list_pairwise_ge_getElem hcpw (i := 0) (j := 1) (by omega) (by clear * - hM4 hclen; omega)
      by_contra hnc
      exact hexit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by clear * - hnc hc1_le; omega))))))))
    rcases s5_lex_min_df_max_deg b_cur (by clear * - hM4; omega) hblen hblex (by clear * - hb_big hyc2; omega) with
      ⟨hb, hhb_lt, hhb_deg, hhb_min, hhb_tie⟩
    rcases s5_lex_min_df_max_deg c_in (by clear * - hM4; omega) hclen hclex (by clear * - hc_big hxb2; omega) with
      ⟨hc, hhc_lt, hhc_deg, hhc_min, hhc_tie⟩
    have hb_k3 : 3 + yc ≤ (b_cur[hb]'(by clear * - hhb_lt hblen; omega)).deg ∨
        ∃ kb, ∃ hkbM : kb < M, kb ≠ hb ∧ kb ≠ M - 1 ∧ 3 ≤ (b_cur[kb]'(by clear * - hkbM hblen; omega)).deg := by
      rcases hb_big with hgt | ⟨heq, h1eq⟩
      · left; clear * - hhb_deg hgt hxb2; omega
      · rcases hhb_tie h1eq with ⟨kb, hkb_lt, hkb_ne, hkb_deg, _⟩
        exact Or.inr ⟨kb, by clear * - hkb_lt hM4; omega, hkb_ne, by clear * - hkb_lt; omega, by clear * - hkb_deg heq hxb2 hyc2; omega⟩
    have hc_k3 : 3 + xb ≤ (c_in[hc]'(by clear * - hhc_lt hclen; omega)).deg ∨
        ∃ kc, ∃ hkcM : kc < M, kc ≠ hc ∧ kc ≠ M - 1 ∧ 3 ≤ (c_in[kc]'(by clear * - hkcM hclen; omega)).deg := by
      rcases hc_big with hgt | ⟨heq, h1eq⟩
      · left; clear * - hhc_deg hgt hyc2; omega
      · rcases hhc_tie h1eq with ⟨kc, hkc_lt, hkc_ne, hkc_deg, _⟩
        exact Or.inr ⟨kc, by clear * - hkc_lt hM4; omega, hkc_ne, by clear * - hkc_lt; omega, by clear * - hkc_deg heq hxb2 hyc2; omega⟩
    rcases s5_pk_step_pairXY_host b_cur c_in hM4 hblen hclen hb_all hc_all
        (by clear * - hhb_lt hM4; omega) (by clear * - hM4; omega) (by clear * - hhb_lt; omega)
        (by clear * - hhc_lt hM4; omega) (by clear * - hM4; omega) (by clear * - hhc_lt; omega)
        hbt_nil hct_nil (by clear * - hhb_deg hb_big hxb2; omega) (by clear * - hhc_deg hc_big hyc2; omega)
        hb_k3 hc_k3 hsr_ge hsum1 hsum2 hsrc hsrb with
      ⟨b_next, c_next, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
       hb0'_in, hc0'_in, hbn_eq, hcn_eq, hsum1', hsum2', hwm', hcm', hds', hdf', hsrc', hsrb', hu1_b', hu1_c'⟩
    let b0 := b_cur[hb]'(by clear * - hhb_lt hblen; omega)
    let bj := b_cur[M - 1]'(by clear * - hM4 hblen; omega)
    let c0 := c_in[hc]'(by clear * - hhc_lt hclen; omega)
    let cj := c_in[M - 1]'(by clear * - hM4 hclen; omega)
    let b0' : S5Item := ⟨b0.deg - cj.deg, S5Op.attachC cj.deg [] :: b0.ops⟩
    let c0' : S5Item := ⟨c0.deg - bj.deg, S5Op.attachW bj.deg [] :: c0.ops⟩
    have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_next := hbnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_next := hcnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hxb_le : xb ≤ (b_next[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := by
      have hm : b_next[M - 1 - 1]'(by clear * - hM4 hbnl; omega) ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp
      rw [hbn_eq] at hm
      rcases Multiset.mem_cons.mp hm with heq | hcur
      · rw [heq]; dsimp [b0', b0, cj, xb, yc] at hb_big ⊢; clear * - hhb_deg hb_big; omega
      · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, hi_eq⟩
        rw [← hi_eq]; by_cases hlast : i = M - 1; subst hlast; exact le_rfl
        exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi hlast hblen; omega) (by clear * - hM4 hblen; omega)
    have hyc_le : yc ≤ (c_next[M - 1 - 1]'(by clear * - hM4 hcnl; omega)).deg := by
      have hm : c_next[M - 1 - 1]'(by clear * - hM4 hcnl; omega) ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp
      rw [hcn_eq] at hm
      rcases Multiset.mem_cons.mp hm with heq | hcur
      · rw [heq]; dsimp [c0', c0, bj, xb, yc] at hc_big ⊢; clear * - hhc_deg hc_big; omega
      · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, hi_eq⟩
        rw [← hi_eq]; by_cases hlast : i = M - 1; subst hlast; exact le_rfl
        exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi hlast hclen; omega) (by clear * - hM4 hclen; omega)
    have hbn0_le : (b_next[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b_cur[0]'(by clear * - hM4 hblen; omega)).deg := by
      have hm : b_next[0]'(by clear * - hM4 hbnl; omega) ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp
      rw [hbn_eq] at hm
      rcases Multiset.mem_cons.mp hm with heq | hcur
      · rw [heq]; dsimp [b0', b0, cj]; clear * - hhb_deg; omega
      · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, hi_eq⟩
        rw [← hi_eq]; cases i with | zero => exact le_rfl | succ m =>
          exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) (by clear * - hi; omega)
    have hcn0_le : (c_next[0]'(by clear * - hM4 hcnl; omega)).deg ≤ (c_in[0]'(by clear * - hM4 hclen; omega)).deg := by
      have hm : c_next[0]'(by clear * - hM4 hcnl; omega) ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp
      rw [hcn_eq] at hm
      rcases Multiset.mem_cons.mp hm with heq | hcur
      · rw [heq]; dsimp [c0', c0, bj]; clear * - hhc_deg; omega
      · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, hi_eq⟩
        rw [← hi_eq]; cases i with | zero => exact le_rfl | succ m =>
          exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (by omega) (by clear * - hi; omega)
    have hb_att' : ∀ it ∈ b_next, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
      have hm : it ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · rcases List.mem_cons.mp hop with rfl | hrest; exact ⟨cj.deg, rfl⟩; exact hb_att b0 (List.getElem_mem _) op hrest
      · exact hb_att it (Multiset.mem_coe.mp hcur) op hop
    have hc_att' : ∀ it ∈ c_next, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
      have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · rcases List.mem_cons.mp hop with rfl | hrest; exact ⟨bj.deg, rfl⟩; exact hc_att c0 (List.getElem_mem _) op hrest
      · exact hc_att it (Multiset.mem_coe.mp hcur) op hop
    have hb_gap' : ∀ it ∈ b_next, it.ops ≠ [] → (b_next[0]'(by clear * - hM4 hbnl; omega)).deg ≤
        it.deg + (c_next[M - 1 - 1]'(by clear * - hM4 hcnl; omega)).deg := fun it hit hne => by
      have hm : it ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · dsimp [b0', b0, cj, yc] at hyc_le hb_big ⊢; clear * - hbn0_le hhb_deg hyc_le hb_big; omega
      · have := hb_gap it (Multiset.mem_coe.mp hcur) hne; dsimp only [yc] at hyc_le; clear * - this hbn0_le hyc_le; omega
    have hc_gap' : ∀ it ∈ c_next, it.ops ≠ [] → (c_next[0]'(by clear * - hM4 hcnl; omega)).deg ≤
        it.deg + (b_next[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := fun it hit hne => by
      have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · dsimp [c0', c0, bj, xb] at hxb_le hc_big ⊢; clear * - hcn0_le hhc_deg hxb_le hc_big; omega
      · have := hc_gap it (Multiset.mem_coe.mp hcur) hne; dsimp only [xb] at hxb_le; clear * - this hcn0_le hxb_le; omega
    rcases s5_phase1a_step_stay_guard b_cur b_next b0' hM4 hblen hbnl hblex hbnlex hhb_lt hhb_deg hhb_min hhb_tie
        hbn_eq rfl hbn0_le hyc2 hb_big with ⟨hstay_b, hguard_b⟩
    rcases s5_phase1a_step_stay_guard (xb := yc) (yc := xb) c_in c_next c0' hM4 hclen hcnl hclex hcnlex hhc_lt hhc_deg hhc_min hhc_tie
        hcn_eq rfl hcn0_le hxb2 (by simpa [add_comm] using hc_big) with ⟨hstay_c, hguard_c⟩
    rcases s5_phase1a_step_deg2 b_cur b_next b0 bj b0' hM4 hblen hbnl hblex hbnlex (fun x hx => (hb_all x hx).1) hbt_nil (by clear * - hyc2; omega) hyc_le
        hbn_eq hb0'_in rfl (by simp [b0', S5Item.dF, s5OpsDF, s5OpDF]; omega) hhb_deg
        (by dsimp only [b0, xb, yc] at hb_big ⊢; clear * - hhb_deg hb_big; omega) hguard_b hb_gap hb_d2t hstay_b with ⟨hb_d2', hb_d2t'⟩
    rcases s5_phase1a_step_deg2 c_in c_next c0 cj c0' hM4 hclen hcnl hclex hcnlex
        (fun x hx => (hc_all x hx).1) hct_nil (by clear * - hxb2; omega) hxb_le
        hcn_eq hc0'_in rfl (by simp [c0', S5Item.dF, s5OpsDF, s5OpDF]; omega) hhc_deg
        (by dsimp only [c0, xb, yc] at hc_big ⊢; clear * - hhc_deg hc_big; omega) hguard_c hc_gap hc_d2t hstay_c with ⟨hc_d2', hc_d2t'⟩
    have hone2' : (∀ z ∈ b_next, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ c_next, z.deg = 2 → z.ops = []) := by
      have hnew_b2 : b0'.deg ≠ 2 ∨ c0'.deg ≠ 2 := by
        by_contra hboth; push Not at hboth; rcases hboth with ⟨h1, h2⟩
        dsimp [b0', c0', b0, c0, bj, cj] at h1 h2
        apply hEQ4; refine ⟨?_, ?_, ?_, ?_⟩
        · clear * - h1 h2 hhb_deg hhc_deg hb_big hc_big hxb2 hyc2; omega
        · clear * - h1 h2 hhb_deg hhc_deg hb_big hc_big hxb2 hyc2; omega
        · clear * - h1 h2 hhb_deg hhc_deg hb_big hc_big hxb2 hyc2; omega
        · clear * - h1 h2 hhb_deg hhc_deg hb_big hc_big hxb2 hyc2; omega
      rcases hone2 with hb_c2 | hc_c2
      · by_cases hb0'_2 : b0'.deg = 2
        · right; intro z hz hz2
          have hm : z ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hz]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; exact (hnew_b2.resolve_left (by simp [hb0'_2])) hz2
          · by_contra hzne
            have h1 := hc_gap z (Multiset.mem_coe.mp hcur) hzne
            have hxb_eq2 : xb = 2 := by dsimp [b0', b0, cj] at hb0'_2; clear * - hb0'_2 hhb_deg hb_big hxb2; omega
            have hyc_eq2 : yc = 2 := by
              have hlo := hyc2
              rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, rfl⟩
              by_cases he : i = M - 1; subst he; exact hz2
              have hge := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hclen; omega) (by clear * - hM4 hclen; omega)
              dsimp only [yc]; clear * - hlo hge hz2; omega
            apply hEQ4; refine ⟨?_, ?_, hxb_eq2, hyc_eq2⟩
            · dsimp [b0', b0, cj] at hb0'_2; clear * - hb0'_2 hhb_deg hyc_eq2; omega
            · clear * - h1 hz2 hxb_eq2 hc_big hyc_eq2; omega
        · left; intro z hz hz2
          have hm : z ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hz]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; exact hb0'_2 hz2
          · exact hb_c2 z (Multiset.mem_coe.mp hcur) hz2
      · by_cases hc0'_2 : c0'.deg = 2
        · left; intro z hz hz2
          have hm : z ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hz]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; exact (hnew_b2.resolve_right (by simp [hc0'_2])) hz2
          · by_contra hzne
            have h1 := hb_gap z (Multiset.mem_coe.mp hcur) hzne
            have hyc_eq2 : yc = 2 := by dsimp [c0', c0, bj] at hc0'_2; clear * - hc0'_2 hhc_deg hc_big hyc2; omega
            have hxb_eq2 : xb = 2 := by
              have hlo := hxb2
              rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨i, hi, rfl⟩
              by_cases he : i = M - 1; subst he; exact hz2
              have hge := list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hblen; omega) (by clear * - hM4 hblen; omega)
              dsimp only [xb]; clear * - hlo hge hz2; omega
            apply hEQ4; refine ⟨?_, ?_, hxb_eq2, hyc_eq2⟩
            · clear * - h1 hz2 hyc_eq2 hb_big hxb_eq2; omega
            · dsimp [c0', c0, bj] at hc0'_2; clear * - hc0'_2 hhc_deg hxb_eq2; omega
        · right; intro z hz hz2
          have hm : z ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hz]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; exact hc0'_2 hz2
          · exact hc_c2 z (Multiset.mem_coe.mp hcur) hz2
    rcases s5_phase1a_step_extra b_cur b_next c_in c_next b0 bj b0' c0 cj c0' hM4 hblen hbnl hclen hcnl
        hbpw hcpw hbn_pw hcn_pw rfl rfl hxb2 hyc2 hsr_ge hbn_eq hcn_eq hhb_deg hhc_deg rfl rfl hb0'_in hc0'_in
        hb_big hc_big hbn0_le (fun h1 => (hstay_c h1).1) hb_gap hc_gap h5_d2b with ⟨h5_d2b', hbc_d2g'⟩
    rcases s5_phase1a_step_extra c_in c_next b_cur b_next c0 cj c0' b0 bj b0' hM4 hclen hcnl hblen hbnl
        hcpw hbpw hcn_pw hbn_pw rfl rfl hyc2 hxb2 (by clear * - hsr_ge; omega) hcn_eq hbn_eq hhc_deg hhb_deg rfl rfl
        hc0'_in hb0'_in (by simpa [add_comm] using hc_big) (by simpa [add_comm] using hb_big) hcn0_le
        (fun h1 => (hstay_b h1).1) hc_gap hb_gap h5_d2c with ⟨h5_d2c', hcb_d2g'⟩
    have hna3' : ¬ ((∀ it ∈ b_next, it.deg = 3) ∧ (∀ it ∈ c_next, it.deg = 3) ∧
        sr - (xb + yc - 2) = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨hb3', _, hsr'_eq, _, _⟩
      exact s5_no_all3_M2_pairXY b_cur b_next b0 bj cj b0' hM4 hblen hsum1 hsrc hbn_eq hb0'_in
        hxb2 hyc2 rfl (by dsimp [b0, cj, xb, yc] at hb_big hxb2 ⊢; clear * - hhb_deg hb_big hxb2; omega) hsr_ge hb3' hsr'_eq
    have hn33' : s5ItemsDF b_next + s5ItemsDF c_next = 0 →
        ¬ ((b_next[0]'(by clear * - hM4 hbnl; omega)).deg = 3 ∧ (c_next[0]'(by clear * - hM4 hcnl; omega)).deg = 3) := fun h0 => by
      exfalso; clear * - hdf' h0 hM4; omega
    have hds_b' : 3 + (sr - (xb + yc - 2)) + s5ItemsDS b_next ≤ (M - 1) + b₁ := by
      have h1 := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
      have hbj_ds : bj.ds = 0 := by simp [bj, S5Item.ds, hbt_nil, s5OpsDS]
      have hb0'_ds : b0'.ds = (yc - 1) + b0.ds := by simp [b0', yc, cj, S5Item.ds, s5OpsDS, s5OpDS]
      change bj.ds + (b0.ds + (b_next.map S5Item.ds).sum) = b0'.ds + (b_cur.map S5Item.ds).sum at h1
      dsimp only [s5ItemsDS] at hds_b ⊢; clear * - h1 hbj_ds hb0'_ds hds_b hxb2 hyc2 hsr_ge hM4; omega
    have hds_c' : 3 + (sr - (xb + yc - 2)) + s5ItemsDS c_next ≤ (M - 1) + c₁ := by
      have h1 := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
      have hcj_ds : cj.ds = 0 := by simp [cj, S5Item.ds, hct_nil, s5OpsDS]
      have hc0'_ds : c0'.ds = (xb - 1) + c0.ds := by simp [c0', xb, bj, S5Item.ds, s5OpsDS, s5OpDS]
      change cj.ds + (c0.ds + (c_next.map S5Item.ds).sum) = c0'.ds + (c_in.map S5Item.ds).sum at h1
      dsimp only [s5ItemsDS] at hds_c ⊢; clear * - h1 hcj_ds hc0'_ds hds_c hxb2 hyc2 hsr_ge hM4; omega
    rcases ih b_next c_next (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbnl hcnl
        hbnlex hcnlex hbn_all hcn_all hbn0 hcn0 hb_att' hc_att' hb_gap' hc_gap' hb_d2' hc_d2'
        hb_d2t' hc_d2t' hone2' h5_d2b' (by simpa [add_comm] using h5_d2c') hbc_d2g' hcb_d2g'
        hsum1' hsum2' hsrc' hsrb'
        (by clear * - hub_b hu1_b' hxb2 hyc2 hsr_ge hM4; omega)
        (by clear * - hub_c hu1_c' hxb2 hyc2 hsr_ge hM4; omega)
        hds_b' hds_c'
        (by clear * - hule hu1_b' hu1_c'; omega) hna3' hn33' with
      ⟨bf, cf, srf, hbf3, hcf_len, hbf_le, hbflex, hcflex, hbf_all, hcf_all, hbf0, hcf0,
       hbf_att, hcf_att, hbf_gap, hcf_gap, hbf_d2, hcf_d2, hbf_d2t, hcf_d2t, hone2f,
       h5_d2bf, h5_d2cf, hbc_d2gf, hcb_d2gf,
       hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hubbf, hubcf, hdsbf, hdscf, hulef, hna3f, hn33f, hexitf⟩
    exact ⟨bf, cf, srf, hbf3, hcf_len, by clear * - hbf_le hM4; omega,
      hbflex, hcflex, hbf_all, hcf_all, hbf0, hcf0, hbf_att, hcf_att, hbf_gap, hcf_gap,
      hbf_d2, hcf_d2, hbf_d2t, hcf_d2t, hone2f, h5_d2bf, h5_d2cf, hbc_d2gf, hcb_d2gf,
      hs1f, hs2f, hwmf.trans hwm', hcmf.trans hcm',
      hdsf.trans hds', hdff.trans hdf', hsrcf, hsrbf, hubbf, hubcf, hdsbf, hdscf, hulef, hna3f, hn33f, hexitf⟩


/-! ###### Part 5g.3: Symmetric Terminal Finishers (`Dm ≤ 2` and `Dm ≥ 3`) for `F3-A` -/

/-- General `W0 = 0` 3-move repair allowing `deg = 2` items with `dF > 0` on both sides, using
    `hswap_b_ok` and `hswap_c_ok` in the `hv_z` branch (with `hna3` ruling out all-`3`s `M - 2`). -/

private lemma s5DcapAll_sym {M : ℕ} (b c : List S5Item) (hM3 : 3 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0 : 3 ≤ (b[0]'(s5_lt0 hb hM3)).deg)
    (hc0 : 3 ≤ ((c)[0]'(s5_lt0 hc hM3)).deg) :
    s5DcapAll b c = s5DcapAll c b := by
  have h1 := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hb hc hb0 hc0
  have h2 := s5DcapAll_add_one_eq c b (by clear * - hM3; omega) hc hb hc0 hb0
  have hzip : ∀ (U V : List ℕ), U.length = V.length →
      ((U.zip V).map (fun p => min p.1 p.2)).sum = ((V.zip U).map (fun p => min p.1 p.2)).sum := by
    intro U; induction U with
    | nil => intro V h; cases V with | nil => simp | cons _ _ => simp at h
    | cons a r ih => intro V h; cases V with | nil => simp at h | cons b s =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih s (by simpa using h)]; omega
  have hz := hzip (b.map (fun it => it.deg - 2)) (c.map (fun it => it.deg - 2)) (by simp [hb, hc])
  clear * - h1 h2 hz; omega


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



private def s5OpPartCToAttachC : S5Op → S5Op
  | S5Op.partC y _ => S5Op.attachC y []
  | op => op


private def s5ItemPartCToAttachC (it : S5Item) : S5Item :=
  ⟨it.deg, it.ops.map s5OpPartCToAttachC⟩


private lemma s5ItemPartCToAttachC_props (it : S5Item)
    (h1 : ∀ op ∈ it.ops, ∃ y, op = S5Op.partC y (y - 1) ∧ 2 ≤ y) :
    (s5ItemPartCToAttachC it).deg = it.deg ∧
    ((s5ItemPartCToAttachC it).ops = [] ↔ it.ops = []) ∧
    (∀ op ∈ (s5ItemPartCToAttachC it).ops, ∃ y, op = S5Op.attachC y []) ∧
    (s5ItemPartCToAttachC it).valid true = it.valid true ∧
    (s5ItemPartCToAttachC it).dF = it.dF ∧
    (s5ItemPartCToAttachC it).ds = it.ds ∧
    (s5ItemPartCToAttachC it).dbw = it.dbw ∧
    (s5ItemPartCToAttachC it).dbc = it.dbc ∧
    (s5ItemPartCToAttachC it).bExt = it.bExt ∧
    (s5ItemPartCToAttachC it).cExt = it.cExt ∧
    (s5ItemPartCToAttachC it).u1 = it.u1 := by
  have hops : ∀ (ops : List S5Op), (∀ op ∈ ops, ∃ y, op = S5Op.partC y (y - 1) ∧ 2 ≤ y) →
      (ops.map s5OpPartCToAttachC = [] ↔ ops = []) ∧
      (∀ op ∈ ops.map s5OpPartCToAttachC, ∃ y, op = S5Op.attachC y []) ∧
      (s5OpsValid true (ops.map s5OpPartCToAttachC) ↔ s5OpsValid true ops) ∧
      s5OpsDF (ops.map s5OpPartCToAttachC) = s5OpsDF ops ∧
      s5OpsDS (ops.map s5OpPartCToAttachC) = s5OpsDS ops ∧
      s5OpsDBW (ops.map s5OpPartCToAttachC) = s5OpsDBW ops ∧
      s5OpsDBC (ops.map s5OpPartCToAttachC) = s5OpsDBC ops ∧
      s5OpsBExt (ops.map s5OpPartCToAttachC) = s5OpsBExt ops ∧
      s5OpsCExt (ops.map s5OpPartCToAttachC) = s5OpsCExt ops ∧
      ((ops.map s5OpPartCToAttachC).filter (fun op => decide (s5OpDF op = 1))).length =
        (ops.filter (fun op => decide (s5OpDF op = 1))).length := by
    intro ops; induction ops with
    | nil => intro _; simp [s5OpsValid, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    | cons a r ih =>
      intro ha
      rcases ha a (by simp) with ⟨y, rfl, hy2⟩
      rcases ih (fun q hq => ha q (by simp [hq])) with ⟨_, hall, hval, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
      have hy_sub : y - (y - 1) = 1 := by clear * - hy2; omega
      have hy_add : y - 1 + 1 = y := by clear * - hy2; omega
      have hy_z : y - 1 - (y - 1) = 0 := by omega
      refine ⟨by simp, fun op hop => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hop with rfl | htl
        · exact ⟨y, rfl⟩
        · exact hall op htl
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsValid, S5Op.isW, s5OpValid, true_and]
        rw [hval]; constructor
        · intro ⟨_, hr⟩; exact ⟨⟨by clear * - hy2; omega, le_rfl⟩, hr⟩
        · intro ⟨_, hr⟩; exact ⟨⟨hy2, trivial⟩, hr⟩
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsDF, s5OpDF, hy_sub, hdf, add_zero]
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsDS, s5OpDS, hds, add_zero]
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsDBW, s5OpDBW, hy_add, hdbw]
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsDBC, s5OpDBC, hdbc]
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsBExt, s5OpBExt, hy_z, Multiset.replicate_zero, hbext, zero_add]
      · simp only [List.map_cons, s5OpPartCToAttachC, s5OpsCExt, s5OpCExt, s5OpsDBC, add_zero, hcext]; rfl
      · simp only [List.map_cons, s5OpPartCToAttachC, List.filter_cons, s5OpDF, s5OpsDF, add_zero, hy_sub,
          decide_true, ite_true, List.length_cons, hu1]
  rcases hops it.ops h1 with ⟨hnil, hall, hval, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
  refine ⟨rfl, hnil, hall, ?_, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
  exact propext (and_congr Iff.rfl hval)


/-- Single-step preservation of the 8 extra Stage-1 invariants (`hgap`, `htail1`, `hb_gap`,
    `hb_d2`, `hb_d2_le2`, `hb_d2t`, `h5_d2b`, `hu_bud`) under `s5InsertDesc`. -/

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

private def s5Stage1ToItem (it : ℕ × List (ℕ × ℕ)) : S5Item :=
  ⟨it.1, it.2.map (fun p => S5Op.partC p.1 p.2)⟩


private lemma s5Stage1ToItem_props (it : ℕ × List (ℕ × ℕ)) :
    (s5Stage1ToItem it).deg = it.1 ∧
    ((s5Stage1ToItem it).ops = [] ↔ it.2 = []) ∧
    ((s5Stage1ToItem it).valid true ↔ 2 ≤ it.1 ∧ attValid it.2) ∧
    (s5Stage1ToItem it).dF = attDF it.2 ∧
    (s5Stage1ToItem it).ds = attS it.2 ∧
    (s5Stage1ToItem it).dbw = attB it.2 ∧
    (s5Stage1ToItem it).dbc = 0 ∧
    (s5Stage1ToItem it).bExt = Multiset.replicate (attB1 it.2) 1 ∧
    (s5Stage1ToItem it).cExt = attC it.2 ∧
    (s5Stage1ToItem it).u1 = (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length := by
  have hops : ∀ L : List (ℕ × ℕ),
      (s5OpsValid true (L.map (fun p => S5Op.partC p.1 p.2)) ↔ attValid L) ∧
      s5OpsDF (L.map (fun p => S5Op.partC p.1 p.2)) = attDF L ∧
      s5OpsDS (L.map (fun p => S5Op.partC p.1 p.2)) = attS L ∧
      s5OpsDBW (L.map (fun p => S5Op.partC p.1 p.2)) = attB L ∧
      s5OpsDBC (L.map (fun p => S5Op.partC p.1 p.2)) = 0 ∧
      s5OpsBExt (L.map (fun p => S5Op.partC p.1 p.2)) = Multiset.replicate (attB1 L) 1 ∧
      s5OpsCExt (L.map (fun p => S5Op.partC p.1 p.2)) = attC L ∧
      ((L.map (fun p => S5Op.partC p.1 p.2)).filter (fun op => decide (s5OpDF op = 1))).length =
        (L.filter (fun p => decide (p.1 - p.2 = 1))).length := by
    intro L; induction L with
    | nil => simp [s5OpsValid, attValid, s5OpsDF, attDF, s5OpsDS, attS, s5OpsDBW, attB,
        s5OpsDBC, s5OpsBExt, attB1, s5OpsCExt, attC]
    | cons a r ih =>
      rcases ih with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, s5OpsValid, S5Op.isW, s5OpValid, true_and, hval, attValid,
          List.mem_cons, forall_eq_or_imp]
      · simp only [List.map_cons, s5OpsDF, s5OpDF, hdf, attDF, List.sum_cons]
      · simp only [List.map_cons, s5OpsDS, s5OpDS, hds, attS, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBW, s5OpDBW, hdbw, attB, List.sum_cons]
      · simp only [List.map_cons, s5OpsDBC, s5OpDBC, hdbc, zero_add]
      · simp only [List.map_cons, s5OpsBExt, s5OpBExt, hbext, attB1, List.sum_cons, Multiset.replicate_add]
      · simp only [List.map_cons, s5OpsCExt, s5OpCExt, hcext, attC, Multiset.singleton_add]; rfl
      · simp only [List.map_cons, List.filter_cons, s5OpDF, decide_eq_true_eq]
        by_cases h : a.1 - a.2 = 1 <;> simp [h, hu1]
  rcases hops it.2 with ⟨hval, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
  refine ⟨rfl, by simp [s5Stage1ToItem], ?_, hdf, hds, hdbw, hdbc, hbext, hcext, hu1⟩
  simp only [S5Item.valid, s5Stage1ToItem, hval]


private lemma s5Stage1ToItems_agg (L : List (ℕ × List (ℕ × ℕ))) :
    (L.map s5Stage1ToItem).length = L.length ∧
    ((L.map s5Stage1ToItem).map S5Item.deg) = L.map Prod.fst ∧
    s5ItemsDF (L.map s5Stage1ToItem) = (L.map (fun it => attDF it.2)).sum ∧
    s5ItemsDS (L.map s5Stage1ToItem) = (L.map (fun it => attS it.2)).sum ∧
    s5ItemsU1 (L.map s5Stage1ToItem) = (L.map (fun it => (it.2.filter (fun p => decide (p.1 - p.2 = 1))).length)).sum ∧
    s5ItemsWMs (L.map s5Stage1ToItem) = (L.map (fun it => it.1 + attB it.2) : Multiset ℕ) ∧
    s5ItemsBExt (L.map s5Stage1ToItem) = Multiset.replicate ((L.map (fun it => attB1 it.2)).sum) 1 ∧
    s5ItemsCExt (L.map s5Stage1ToItem) = (L.map (fun it => attC it.2)).sum := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsU1, s5ItemsWMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases ih with ⟨hlen, hdeg, hdf, hds, hu1, hwms, hbext, hcext⟩
    rcases s5Stage1ToItem_props a with ⟨ha_deg, _, _, ha_df, ha_ds, ha_dbw, _, ha_bext, ha_cext, ha_u1⟩
    refine ⟨by simp [hlen], by simp [ha_deg, hdeg], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, s5ItemsDF, List.sum_cons, ha_df]; dsimp only [s5ItemsDF] at hdf; rw [hdf]
    · simp only [List.map_cons, s5ItemsDS, List.sum_cons, ha_ds]; dsimp only [s5ItemsDS] at hds; rw [hds]
    · simp only [List.map_cons, s5ItemsU1, List.sum_cons, ha_u1]; dsimp only [s5ItemsU1] at hu1; rw [hu1]
    · simp only [List.map_cons, s5ItemsWMs, ha_deg, ha_dbw, ← Multiset.cons_coe]; dsimp only [s5ItemsWMs] at hwms; rw [hwms]
    · simp only [List.map_cons, s5ItemsBExt, List.sum_cons, ha_bext, Multiset.replicate_add]; dsimp only [s5ItemsBExt] at hbext; rw [hbext]
    · simp only [List.map_cons, s5ItemsCExt, List.sum_cons, ha_cext]; dsimp only [s5ItemsCExt] at hcext; rw [hcext]

/-- Sorting a list of `S5Item`s via `s5SortItems` preserves all multiset/sum aggregates and
    guarantees `b_sorted[0].deg = b_orig[0].deg` and `b_orig[0].dF ≤ b_sorted[0].dF` when `b_orig`
    was already sorted descending by `deg`. -/

private lemma s5SortItems_agg_and_head (L : List S5Item) (hne : L ≠ [])
    (hdeg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) :
    let Ls := s5SortItems L
    Ls.length = L.length ∧
    (Ls : Multiset S5Item) = (L : Multiset S5Item) ∧
    List.Pairwise s5LexItems Ls ∧
    (Ls.map S5Item.deg).sum = (L.map S5Item.deg).sum ∧
    s5ItemsDF Ls = s5ItemsDF L ∧
    s5ItemsDS Ls = s5ItemsDS L ∧
    s5ItemsU1 Ls = s5ItemsU1 L ∧
    s5ItemsWMs Ls = s5ItemsWMs L ∧
    s5ItemsCMs Ls = s5ItemsCMs L ∧
    s5ItemsBExt Ls = s5ItemsBExt L ∧
    s5ItemsCExt Ls = s5ItemsCExt L ∧
    (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).deg =
      (L.head hne).deg ∧
    (L.head hne).dF ≤
      (Ls[0]'(by rw [(s5SortItems_props L).1]; exact List.length_pos_of_ne_nil hne)).dF := by
  rcases s5SortItems_props L with ⟨hlen, hms, _⟩
  have hlex := s5SortItems_pairwise_lex L
  have hpos : 0 < (s5SortItems L).length := by rw [hlen]; exact List.length_pos_of_ne_nil hne
  have hms_sum : ∀ f : S5Item → ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hms_map : ∀ f : S5Item → ℕ, ((s5SortItems L).map f : Multiset ℕ) = (L.map f : Multiset ℕ) := fun f => by
    have := congrArg (fun m : Multiset S5Item => m.map f) hms; simpa using this
  have hms_sumM : ∀ f : S5Item → Multiset ℕ, ((s5SortItems L).map f).sum = (L.map f).sum := fun f => by
    have := congrArg (fun m : Multiset S5Item => (m.map f).sum) hms; simpa using this
  have hhd_mem : L.head hne ∈ s5SortItems L :=
    Multiset.mem_coe.mp (by rw [hms]; exact Multiset.mem_coe.mpr (List.head_mem hne))
  have hs0_mem : (s5SortItems L)[0]'hpos ∈ L :=
    Multiset.mem_coe.mp (by rw [← hms]; exact Multiset.mem_coe.mpr (List.getElem_mem hpos))
  have hle1 : ((s5SortItems L)[0]'hpos).deg ≤ (L.head hne).deg := by
    rcases list_head_rel_of_pairwise hdeg_pw hne hs0_mem with heq | hrel
    · rw [heq]
    · exact hrel
  have hlex_hd : s5LexItems ((s5SortItems L)[0]'hpos) (L.head hne) ∨ (s5SortItems L)[0]'hpos = L.head hne := by
    have hhs : (s5SortItems L).head (List.ne_nil_of_length_pos hpos) = (s5SortItems L)[0]'hpos :=
      List.head_eq_getElem (List.ne_nil_of_length_pos hpos)
    rcases list_head_rel_of_pairwise hlex (List.ne_nil_of_length_pos hpos) hhd_mem with heq | hrel
    · right; rw [hhs] at heq; exact heq.symm
    · left; rw [hhs] at hrel; exact hrel
  have hhd_eq : ((s5SortItems L)[0]'hpos).deg = (L.head hne).deg ∧ (L.head hne).dF ≤ ((s5SortItems L)[0]'hpos).dF := by
    rcases hlex_hd with hrel | heq
    · dsimp only [s5LexItems] at hrel; clear * - hrel hle1; omega
    · rw [heq]; exact ⟨rfl, le_rfl⟩
  exact ⟨hlen, hms, hlex, hms_sum S5Item.deg, hms_sum S5Item.dF, hms_sum S5Item.ds,
    hms_sum s5ItemU1, hms_map (fun it => it.deg + it.dbw), hms_map (fun it => it.deg + it.dbc),
    hms_sumM S5Item.bExt, hms_sumM S5Item.cExt, hhd_eq.1, hhd_eq.2⟩


/-- Master `Origin A` dispatcher (`co = []`, arbitrary `(p, q, t)`): dispatches `OA-0`
    (`sr ≤ s5DcapAll ∨ M = 3` → `hi_regime_close` / `Dm2_finish` / `Fam1_finish`),
    `F3-B` (`Dm = 2`), and `F3-A` (`Dm ≤ 1`, converting `partC` to `attachC`). -/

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

private def s5OpAttArg : S5Op → ℕ
  | S5Op.attachC x _ => x
  | S5Op.attachW x _ => x
  | _ => 0


private def s5ItemToFlat (it : S5Item) : ℕ × List ℕ :=
  (it.deg, it.ops.map s5OpAttArg)


private lemma s5ItemToFlat_props_b (it : S5Item) (h : ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) :
    (s5ItemToFlat it).1 = it.deg ∧
    ((s5ItemToFlat it).2 = [] ↔ it.ops = []) ∧
    (s5ItemToFlat it).2.length = it.dF ∧
    (s5ItemToFlat it).2.length = it.u1 ∧
    ((s5ItemToFlat it).2.map (· - 1)).sum = it.ds ∧
    (s5ItemToFlat it).1 + (s5ItemToFlat it).2.sum = it.deg + it.dbw ∧
    it.bExt = 0 ∧
    ((s5ItemToFlat it).2 : Multiset ℕ) = it.cExt ∧
    (it.valid true → 2 ≤ (s5ItemToFlat it).1 ∧ ∀ x ∈ (s5ItemToFlat it).2, 2 ≤ x) := by
  have hops : ∀ (ops : List S5Op), (∀ op ∈ ops, ∃ x, op = S5Op.attachC x []) →
      ops.length = s5OpsDF ops ∧
      ops.length = (ops.filter (fun op => decide (s5OpDF op = 1))).length ∧
      ((ops.map s5OpAttArg).map (· - 1)).sum = s5OpsDS ops ∧
      (ops.map s5OpAttArg).sum = s5OpsDBW ops ∧
      s5OpsBExt ops = 0 ∧
      ((ops.map s5OpAttArg : List ℕ) : Multiset ℕ) = s5OpsCExt ops ∧
      (s5OpsValid true ops → ∀ x ∈ ops.map s5OpAttArg, 2 ≤ x) := by
    intro ops; induction ops with
    | nil => intro _; simp [s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsBExt, s5OpsCExt]
    | cons op tl ih =>
      intro ha
      rcases ha op (by simp) with ⟨x, rfl⟩
      rcases ih (fun q hq => ha q (by simp [hq])) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨by simp only [List.length_cons, s5OpsDF, s5OpDF, h1]; omega,
        by simp only [List.filter_cons, s5OpDF, s5OpsDF, add_zero, decide_true, ite_true, List.length_cons, ← h2],
        by simp only [List.map_cons, List.sum_cons, s5OpAttArg, s5OpsDS, s5OpDS, add_zero, h3],
        by simp only [List.map_cons, List.sum_cons, s5OpAttArg, s5OpsDBW, s5OpDBW, h4],
        by simp only [s5OpsBExt, s5OpBExt, zero_add, h5],
        by simp only [List.map_cons, s5OpAttArg, s5OpsCExt, s5OpCExt, s5OpsDBC, add_zero]; rw [← h6]; simp,
        fun hv y hy => by
          simp only [s5OpsValid, S5Op.isW, s5OpValid, true_and] at hv
          simp only [List.map_cons, s5OpAttArg, List.mem_cons] at hy
          rcases hy with rfl | htl; exact hv.1.1; exact h7 hv.2 y htl⟩
  rcases hops it.ops h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨rfl, by simp [s5ItemToFlat], by simp only [s5ItemToFlat, List.length_map, S5Item.dF, h1],
    by simp only [s5ItemToFlat, List.length_map, S5Item.u1, s5ItemU1, ← h2],
    by simp only [s5ItemToFlat, S5Item.ds, h3],
    by simp only [s5ItemToFlat, S5Item.dbw, h4], by simp only [S5Item.bExt, h5],
    by simp only [s5ItemToFlat, S5Item.cExt, h6], fun hv => ⟨hv.1, h7 hv.2⟩⟩


private lemma s5ItemToFlat_props_c (it : S5Item) (h : ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) :
    (s5ItemToFlat it).1 = it.deg ∧
    ((s5ItemToFlat it).2 = [] ↔ it.ops = []) ∧
    (s5ItemToFlat it).2.length = it.dF ∧
    (s5ItemToFlat it).2.length = it.u1 ∧
    ((s5ItemToFlat it).2.map (· - 1)).sum = it.ds ∧
    (s5ItemToFlat it).1 + (s5ItemToFlat it).2.sum = it.deg + it.dbc ∧
    ((s5ItemToFlat it).2 : Multiset ℕ) = it.bExt ∧
    it.cExt = 0 ∧
    (it.valid false → 2 ≤ (s5ItemToFlat it).1 ∧ ∀ x ∈ (s5ItemToFlat it).2, 2 ≤ x) := by
  have hops : ∀ (ops : List S5Op), (∀ op ∈ ops, ∃ x, op = S5Op.attachW x []) →
      ops.length = s5OpsDF ops ∧
      ops.length = (ops.filter (fun op => decide (s5OpDF op = 1))).length ∧
      ((ops.map s5OpAttArg).map (· - 1)).sum = s5OpsDS ops ∧
      (ops.map s5OpAttArg).sum = s5OpsDBC ops ∧
      ((ops.map s5OpAttArg : List ℕ) : Multiset ℕ) = s5OpsBExt ops ∧
      s5OpsCExt ops = 0 ∧
      (s5OpsValid false ops → ∀ x ∈ ops.map s5OpAttArg, 2 ≤ x) := by
    intro ops; induction ops with
    | nil => intro _; simp [s5OpsDF, s5OpsDS, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    | cons op tl ih =>
      intro ha
      rcases ha op (by simp) with ⟨x, rfl⟩
      rcases ih (fun q hq => ha q (by simp [hq])) with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨by simp only [List.length_cons, s5OpsDF, s5OpDF, h1]; omega,
        by simp only [List.filter_cons, s5OpDF, s5OpsDF, add_zero, decide_true, ite_true, List.length_cons, ← h2],
        by simp only [List.map_cons, List.sum_cons, s5OpAttArg, s5OpsDS, s5OpDS, add_zero, h3],
        by simp only [List.map_cons, List.sum_cons, s5OpAttArg, s5OpsDBC, s5OpDBC, h4],
        by simp only [List.map_cons, s5OpAttArg, s5OpsBExt, s5OpBExt, s5OpsDBW, add_zero]; rw [← h5]; simp,
        by simp only [s5OpsCExt, s5OpCExt, zero_add, h6],
        fun hv y hy => by
          simp only [s5OpsValid, S5Op.isW, s5OpValid, true_and] at hv
          simp only [List.map_cons, s5OpAttArg, List.mem_cons] at hy
          rcases hy with rfl | htl; exact hv.1.1; exact h7 hv.2 y htl⟩
  rcases hops it.ops h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨rfl, by simp [s5ItemToFlat], by simp only [s5ItemToFlat, List.length_map, S5Item.dF, h1],
    by simp only [s5ItemToFlat, List.length_map, S5Item.u1, s5ItemU1, ← h2],
    by simp only [s5ItemToFlat, S5Item.ds, h3],
    by simp only [s5ItemToFlat, S5Item.dbc, h4], by simp only [s5ItemToFlat, S5Item.bExt, h5],
    by simp only [S5Item.cExt, h6], fun hv => ⟨hv.1, h7 hv.2⟩⟩


private lemma s5ItemsToFlat_agg_b (L : List S5Item) (h : ∀ it ∈ L, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) :
    let F := L.map s5ItemToFlat
    F.length = L.length ∧
    F.map (·.1) = L.map S5Item.deg ∧
    (F.map (·.2.length)).sum = s5ItemsDF L ∧
    (F.map (·.2.length)).sum = s5ItemsU1 L ∧
    (F.map (fun r => (r.2.map (· - 1)).sum)).sum = s5ItemsDS L ∧
    (F.map (fun r => r.1 + r.2.sum) : Multiset ℕ) = s5ItemsWMs L ∧
    s5ItemsBExt L = 0 ∧
    (F.map (fun r => (r.2 : Multiset ℕ))).sum = s5ItemsCExt L := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsU1, s5ItemsDS, s5ItemsWMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases ih (fun it hit => h it (by simp [hit])) with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases s5ItemToFlat_props_b a (h a (by simp)) with ⟨pa1, _, pa3, pa4, pa5, pa6, pa7, pa8, _⟩
    refine ⟨by simp only [List.length_map],
      by simp only [List.map_cons, pa1]; exact congrArg (a.deg :: ·) h2,
      by simp only [List.map_cons, List.sum_cons, s5ItemsDF, pa3]; exact congrArg (a.dF + ·) h3,
      by simp only [List.map_cons, List.sum_cons, s5ItemsU1, pa4]; exact congrArg (s5ItemU1 a + ·) h4,
      by simp only [List.map_cons, List.sum_cons, s5ItemsDS, pa5]; exact congrArg (a.ds + ·) h5,
      by simp only [List.map_cons, s5ItemsWMs, pa6]; exact congrArg ((a.deg + a.dbw) ::ₘ ·) h6,
      by simp only [s5ItemsBExt, List.map_cons, List.sum_cons, pa7, zero_add]; exact h7,
      by simp only [List.map_cons, List.sum_cons, s5ItemsCExt, pa8]; exact congrArg (a.cExt + ·) h8⟩


private lemma s5ItemsToFlat_agg_c (L : List S5Item) (h : ∀ it ∈ L, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) :
    let F := L.map s5ItemToFlat
    F.length = L.length ∧
    F.map (·.1) = L.map S5Item.deg ∧
    (F.map (·.2.length)).sum = s5ItemsDF L ∧
    (F.map (·.2.length)).sum = s5ItemsU1 L ∧
    (F.map (fun r => (r.2.map (· - 1)).sum)).sum = s5ItemsDS L ∧
    (F.map (fun r => r.1 + r.2.sum) : Multiset ℕ) = s5ItemsCMs L ∧
    (F.map (fun r => (r.2 : Multiset ℕ))).sum = s5ItemsBExt L ∧
    s5ItemsCExt L = 0 := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsU1, s5ItemsDS, s5ItemsCMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases ih (fun it hit => h it (by simp [hit])) with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases s5ItemToFlat_props_c a (h a (by simp)) with ⟨pa1, _, pa3, pa4, pa5, pa6, pa7, pa8, _⟩
    refine ⟨by simp only [List.length_map],
      by simp only [List.map_cons, pa1]; exact congrArg (a.deg :: ·) h2,
      by simp only [List.map_cons, List.sum_cons, s5ItemsDF, pa3]; exact congrArg (a.dF + ·) h3,
      by simp only [List.map_cons, List.sum_cons, s5ItemsU1, pa4]; exact congrArg (s5ItemU1 a + ·) h4,
      by simp only [List.map_cons, List.sum_cons, s5ItemsDS, pa5]; exact congrArg (a.ds + ·) h5,
      by simp only [List.map_cons, s5ItemsCMs, pa6]; exact congrArg ((a.deg + a.dbc) ::ₘ ·) h6,
      by simp only [List.map_cons, List.sum_cons, s5ItemsBExt, pa7]; exact congrArg (a.bExt + ·) h7,
      by simp only [s5ItemsCExt, List.map_cons, List.sum_cons, pa8, zero_add]; exact h8⟩


private lemma f3a_perm_flip {d : ℕ} {a b c : Multiset ℕ}
    (hsol : ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    have h1 : y * z * x = 1 := by
      calc y * z * x = x⁻¹ * (x * y * z) * x := by group
        _ = 1 := by rw [hxyz]; group
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = 1 := by rw [h1]; simp
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg; rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _ (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j; rcases htr i j with ⟨g, hg, hgj⟩; exact ⟨g, hsub hg, hgj⟩
  exact ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], hxyz', htr'⟩


/-- F3-A Phase 1a terminal exit (sr <= dcap or M = 3). -/
def H1 : Prop :=
  ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
  let M := bF.length
  let ds (L : List (ℕ × List ℕ)) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
  let df (L : List (ℕ × List ℕ)) := (L.map (·.2.length)).sum
  let ok (L : List (ℕ × List ℕ)) :=
    List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
    (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
    (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
  let dc := (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1
  let bs := (bF.map (·.1)).sum
  3 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  cF.length = M → ok bF → ok cF → 3 ≤ (bF.headD (0, [])).1 → 3 ≤ (cF.headD (0, [])).1 →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ →
  p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
  sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  ¬((∀ r ∈ bF, r.1 = 3) ∧ (∀ r ∈ cF, r.1 = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
  (df bF + df cF = 0 → ¬((bF.headD (0, [])).1 = 3 ∧ (cF.headD (0, [])).1 = 3)) →
  (sr ≤ dc ∨ M = 3) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
    fullCycleType y = (bF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (cF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate b₁ 1 ∧
    fullCycleType z = (cF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (bF.map (fun r => (r.2 : Multiset ℕ))).sum + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- F3-A both-dirty or E1 exit (oriented bL.1 <= cL.1). -/
def H2 : Prop :=
  ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
  let M := bF.length; let T := List (ℕ × List ℕ)
  let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
  let df (L : T) := (L.map (·.2.length)).sum
  let ok (L : T) :=
    List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
    (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
    (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
  let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
  let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
  let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
  let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
  4 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  cF.length = M → ok bF → ok cF → 3 ≤ bH.1 → 3 ≤ cH.1 →
  (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ →
  p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
  3 + sr + df bF ≤ M + b₁ → 3 + sr + df cF ≤ M + c₁ →
  (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 < sr →
  bL.1 ≤ cL.1 → (n2 bF = 0 ∨ n2 cF = 0) →
  (5 ≤ bH.1 → 3 + sr + 2 * n2 bF ≤ M + b₁) → (5 ≤ cH.1 → 3 + sr + 2 * n2 cF ≤ M + c₁) →
  (0 < n2 bF → ∀ w ∈ cF, w.2 ≠ [] → bH.1 ≤ w.1 + 1 ∨ bH.1 ≤ cH.1) →
  (0 < n2 cF → ∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1) →
  ((bL.2 ≠ [] ∧ cL.2 ≠ []) ∨ (bL.2 = [] ∧ cL.2 = [] ∧ sr < bL.1 + cL.1 - 2)) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
    fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
    fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- F3-A head <= 4 exit (oriented bH.1 <= 4 and bH.1 <= cH.1). -/
def H3 : Prop :=
  ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
  let M := bF.length; let T := List (ℕ × List ℕ)
  let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
  let df (L : T) := (L.map (·.2.length)).sum
  let ok (L : T) :=
    List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
    (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
    (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
  let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
  let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
  let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
  let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
  4 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  cF.length = M → ok bF → ok cF → 3 ≤ bH.1 → 3 ≤ cH.1 →
  (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ →
  p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
  3 + sr + df bF ≤ M + b₁ → 3 + sr + df cF ≤ M + c₁ →
  (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 < sr →
  bH.1 ≤ 4 → bH.1 ≤ cH.1 → (n2 bF = 0 ∨ n2 cF = 0) →
  (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
  (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
  (5 ≤ cH.1 → 3 + sr + 2 * n2 cF ≤ M + c₁) →
  (0 < n2 cF → ∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1) →
  (5 ≤ cH.1 → bL.1 = 2 → cL.1 = 2 → bL.2 = [] → cL.2 = [] → (bF.tail.headD (0, [])).1 < 4) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
    fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
    fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- F3-A ge5 exit (5 <= bH.1, 5 <= cH.1, oriented 3 <= bL.1). -/
def H4 : Prop :=
  ∀ (p q t sr b₁ c₁ : ℕ) (bF cF : List (ℕ × List ℕ)),
  let M := bF.length; let T := List (ℕ × List ℕ)
  let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
  let df (L : T) := (L.map (·.2.length)).sum
  let ok (L : T) :=
    List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
    (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
    (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
  let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
  let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
  let bs := (bF.map (·.1)).sum; let bH := bF.headD (0, []); let cH := cF.headD (0, [])
  let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
  4 ≤ M → 2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
  cF.length = M → ok bF → ok cF → 3 ≤ bH.1 → 3 ≤ cH.1 →
  (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) → (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
  bs = 2 * M + 1 + sr + c₁ → bs + b₁ = (cF.map (·.1)).sum + c₁ →
  p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
  3 + sr + df bF ≤ M + b₁ → 3 + sr + df cF ≤ M + c₁ →
  (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 < sr →
  5 ≤ bH.1 → 5 ≤ cH.1 → 3 ≤ bL.1 →
  (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
  3 + sr + 2 * n2 cF ≤ M + c₁ →
  (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨ cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds bF + ds cF)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds bF + ds cF) 1 ∧
    fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
    fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

section

private lemma f3a_countP_eq_filter {L : List S5Item} (h : ∀ it ∈ L, (s5ItemToFlat it).1 = it.deg ∧ ((s5ItemToFlat it).2 = [] ↔ it.ops = [])) :
    (L.map s5ItemToFlat).countP (fun z => z.1 == 2 && !z.2.isEmpty) =
    (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
  induction L with
  | nil => simp
  | cons a r ih =>
    have ha := h a (by simp)
    have hr := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.countP_cons, List.filter_cons, hr]
    have heq : ((s5ItemToFlat a).1 == 2 && !(s5ItemToFlat a).2.isEmpty) = decide (a.deg = 2 ∧ a.ops ≠ []) := by
      cases h2 : (s5ItemToFlat a).2 with
      | nil =>
        have ha_nil : a.ops = [] := ha.2.mp h2
        simp [ha_nil]
      | cons x xs =>
        have ha_ne : a.ops ≠ [] := fun h0 => by rw [ha.2.mpr h0] at h2; simp at h2
        by_cases hd2 : a.deg = 2 <;> simp [ha.1, ha_ne, hd2]
    rw [heq]; cases decide (a.deg = 2 ∧ a.ops ≠ []) <;> simp

private lemma f3a_n2_zero_iff (L : List (ℕ × List ℕ)) :
    L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 ↔ ∀ z ∈ L, z.1 = 2 → z.2 = [] := by
  rw [List.countP_eq_zero]
  constructor
  · intro h z hz h2
    have := h z hz
    cases hzc : z.2 with
    | nil => rfl
    | cons x xs => simp [h2, hzc] at this
  · intro h z hz
    by_cases h2 : z.1 = 2
    · simp [h2, h z hz h2]
    · simp [h2]

private lemma f3a_n2_pos_iff (L : List (ℕ × List ℕ)) :
    0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty) ↔ ∃ z ∈ L, z.1 = 2 ∧ z.2 ≠ [] := by
  constructor
  · intro h
    by_contra hall; push Not at hall
    have hz : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 := (f3a_n2_zero_iff L).mpr hall
    omega
  · rintro ⟨z, hz, h2, hne⟩
    by_contra h0
    have hz0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 := by omega
    exact hne ((f3a_n2_zero_iff L).mp hz0 z hz h2)

private lemma f3a_headD_eq_getElem0 {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.headD d = L[0]'h := by
  cases L with | nil => simp at h | cons a tl => rfl

private lemma f3a_getLastD_eq_getElem {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.getLastD d = L[L.length - 1]'(by omega) := by
  induction L with
  | nil => simp at h
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl2 => simpa using ih (by simp)

private lemma f3a_tail_headD_eq_getElem1 {α : Type*} (L : List α) (d : α) (h : 1 < L.length) :
    L.tail.headD d = L[1]'h := by
  cases L with
  | nil => simp at h
  | cons a tl =>
    cases tl with
    | nil => simp at h
    | cons b tl2 => rfl

private structure F3AOut (p q t s : ℕ) (b c : Multiset ℕ) where
  bf : List S5Item
  cf : List S5Item
  srf : ℕ
  b₁ : ℕ
  c₁ : ℕ
  hbf3 : 3 ≤ bf.length
  hcfl : cf.length = bf.length
  hb1 : 1 ≤ b₁
  hc1 : 1 ≤ c₁
  hbflex : List.Pairwise s5LexItems bf
  hcflex : List.Pairwise s5LexItems cf
  hbf_all : ∀ it ∈ bf, it.valid true
  hcf_all : ∀ it ∈ cf, it.valid false
  hbf0 : 3 ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).deg
  hcf0 : 3 ≤ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg
  hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []
  hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []
  hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge3 hbf3)).deg ≤ it.deg + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg
  hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg ≤ it.deg + (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg
  hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1
  hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1
  hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → (bf[0]'(s5g_lt0_ge3 hbf3)).deg = 2 + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg →
    z.dF ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).dF + 1
  hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg = 2 + (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg →
    z.dF ≤ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).dF + 1
  hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = [])
  h5_d2bf : 5 ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).deg →
    3 + srf + 2 * (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ bf.length + b₁
  h5_d2cf : 5 ≤ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg →
    3 + srf + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ bf.length + c₁
  hbc_d2gf : (∃ z ∈ bf, z.deg = 2 ∧ z.ops ≠ []) →
    ∀ w ∈ cf, w.ops ≠ [] → (bf[0]'(s5g_lt0_ge3 hbf3)).deg ≤ w.deg + 1 ∨ (bf[0]'(s5g_lt0_ge3 hbf3)).deg ≤ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg
  hcb_d2gf : (∃ z ∈ cf, z.deg = 2 ∧ z.ops ≠ []) →
    ∀ w ∈ bf, w.ops ≠ [] → (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg ≤ w.deg + 1 ∨ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg ≤ (bf[0]'(s5g_lt0_ge3 hbf3)).deg
  hs1f : (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁
  hs2f : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁
  hsum_ff : p + q + t = (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁
  hsrcf : srf + 3 ≤ bf.length + c₁
  hsrbf : srf + 3 ≤ bf.length + b₁
  hub_bf : 3 + srf + s5ItemsU1 bf ≤ bf.length + b₁
  hub_cf : 3 + srf + s5ItemsU1 cf ≤ bf.length + c₁
  hna3f : ¬((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ srf = bf.length - 2 ∧ b₁ = 1 ∧ c₁ = 1)
  hn33f : s5ItemsDF bf + s5ItemsDF cf = 0 → ¬((bf[0]'(s5g_lt0_ge3 hbf3)).deg = 3 ∧ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg = 3)
  hds_back : srf + s5ItemsDS bf + s5ItemsDS cf = s
  hb_back : s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 = b
  hc_back : s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 = c
  hexit : bf.length = 3 ∨ srf ≤ s5DcapAll bf cf ∨
    (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).ops ≠ [] ∨
    (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).ops ≠ [] ∨
    srf < (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg - 2 ∨
    ((bf[0]'(s5g_lt0_ge3 hbf3)).deg = 4 ∧ (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg = 4 ∧
      (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg = 2 ∧ (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg = 2) ∨
    ((bf[0]'(s5g_lt0_ge3 hbf3)).deg < (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∨
      ((bf[0]'(s5g_lt0_ge3 hbf3)).deg = (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∧
        (bf[1]'(s5g_lt1_ge3 hbf3)).deg < (bf[0]'(s5g_lt0_ge3 hbf3)).deg)) ∨
    ((cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg < (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∨
      ((cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg = (bf[bf.length - 1]'(s5g_lt_pred_ge3 hbf3)).deg + (cf[bf.length - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg ∧
        (cf[1]'(hcfl.symm ▸ s5g_lt1_ge3 hbf3)).deg < (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg))

private lemma f3a_stage1_extract {d p q t s : ℕ} {a b c : Multiset ℕ} {bL cL : List ℕ}
    (hb : Branch d b) (hc : Branch d c)
    (heuler : a.card + b.card + c.card = d + 2) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ replicate s 1) (hdA : p + q + t + s = d)
    (hbl3 : 3 ≤ bL.length) (hblc : bL.length ≤ cL.length)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c) (hb_ge3 : ∃ x ∈ b, 3 ≤ x)
    (hc_nu3 : (∃ y ∈ c, 4 ≤ y) ∨ 2 ≤ c.count 3) (hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y))
    (hbL_pw : List.Pairwise (· ≥ ·) bL) (hbL_ms : (bL : Multiset ℕ) = b.filter (2 ≤ ·))
    (hcL_pw : List.Pairwise (· ≥ ·) cL) (hcL_ms : (cL : Multiset ℕ) = c.filter (2 ≤ ·))
    (hrem0 : ((cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)).2.2.1 = 0)
    (hover_st : (((((cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)).1.map (·.1 - 2)).zip
      ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1 <
      ((cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)).2.1)
    (hm1_st : ((cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)).2.2.2 ≤ 1) :
    Nonempty (F3AOut p q t s b c) := by
  set st := (cL.drop bL.length).foldl stage1Step4 (bL.map (·, 0), s, 0, 0)
  set dcap := (((st.1.map (·.1 - 2)).zip ((cL.take bL.length).map (· - 2))).map (fun p => min p.1 p.2)).sum - 1
  change st.2.2.1 = 0 at hrem0
  change dcap < st.2.1 at hover_st
  change st.2.2.2 ≤ 1 at hm1_st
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
  have hc_in0_ge3 : 3 ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) := by
    have h0 : c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) = cL[0]'(by clear * - hM3 hblc; omega) := by simp [c_in_nat]
    rw [h0]
    rcases hc_nu3 with ⟨y, hy, hy4⟩ | h3
    · have hy_in : y ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
      rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
      cases i with | zero => clear * - hy4; omega | succ m =>
        exact le_trans (by clear * - hy4; omega) (list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi)
    · have h3m : 3 ∈ c := Multiset.count_pos.mp (by clear * - h3; omega)
      have h3in : 3 ∈ cL := Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨h3m, by decide⟩)
      rcases List.getElem_of_mem h3in with ⟨i, hi, heq⟩
      cases i with | zero => rw [heq] | succ m => rw [← heq]; exact list_pairwise_ge_getElem hcL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  have hnot33_init : co_init = [] → ¬(bL[0]'(by clear * - hM3; omega) = 3 ∧ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) = 3) := by
    intro hnil ⟨hb3, hc3⟩
    have hc_eq : c_in_nat = cL := by rw [← hc_sp_list, hnil, List.append_nil]
    rcases hge4 with ⟨x, hx, hx4⟩ | ⟨y, hy, hy4⟩
    · have hx_in : x ∈ bL := Multiset.mem_coe.mp (by rw [hbL_ms]; exact Multiset.mem_filter.mpr ⟨hx, by clear * - hx4; omega⟩)
      rcases List.getElem_of_mem hx_in with ⟨i, hi, rfl⟩
      have hle : bL[i]'hi ≤ bL[0]'(by clear * - hM3; omega) := by
        cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbL_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
      clear * - hle hx4 hb3; omega
    · have hy_in : y ∈ c_in_nat := by rw [hc_eq]; exact Multiset.mem_coe.mp (by rw [hcL_ms]; exact Multiset.mem_filter.mpr ⟨hy, by clear * - hy4; omega⟩)
      rcases List.getElem_of_mem hy_in with ⟨i, hi, rfl⟩
      have hle : c_in_nat[i]'hi ≤ c_in_nat[0]'(by clear * - hM3 hc_in_len; omega) := by
        cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hc_in_pw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
      clear * - hle hy4 hc3; omega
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
    ⟨b_fin_raw, co1, b₁_fin, sr1, m_fin, hf_len, hf_pw, hf_all, hf_hd, _, _,
     hf_s1, hf_s2, hf_b, hf_b1, hf_s, hf_c, hf_inv, hf_src, _, hf_att, _,
     _, _, hf_gap1, hf_d2_1, _, hf_d2t_1, hf_5d2_1, hf_ubud, hf_mbd, _, hf_b1pos, hf_fold⟩
  have hmap_init : b_s1_init.map (fun r => (r.1, attDF r.2)) = bL.map (·, 0) := by simp [b_s1_init, attDF]
  have hst_eq : st = (b_fin_raw.map (fun r => (r.1, attDF r.2)), sr1, co1.length, m_fin) := by
    dsimp only [st]; change co_init.foldl stage1Step4 (bL.map (·, 0), s, 0, 0) = _
    rw [← hmap_init]; exact hf_fold
  have hco1_nil : co1 = [] := List.eq_nil_of_length_eq_zero ((congrArg (fun x => x.2.2.1) hst_eq).symm.trans hrem0)
  have hst_sr : st.2.1 = sr1 := congrArg (fun x => x.2.1) hst_eq
  have hm_le1 : m_fin ≤ 1 := by
    have hmeq : st.2.2.2 = m_fin := congrArg (fun x => x.2.2.2) hst_eq
    exact hmeq ▸ hm1_st
  subst hco1_nil
  simp only [List.length_nil, List.sum_nil, add_zero, Multiset.coe_nil, zero_add] at hf_s1 hf_s2 hf_c hf_src
  have hb1_fin : 1 ≤ b₁_fin := hf_b1pos hb1
  let c_in : List S5Item := c_in_nat.map (fun x => ⟨x, []⟩)
  let b1_unsort : List S5Item := b_fin_raw.map s5Stage1ToItem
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
  have hcin_geY : ∀ it ∈ c_in, Y_top ≤ it.deg := fun it hit => by
    rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hc_in_geY x hx
  have hcin_last : (c_in[M - 1]'(by clear * - hM3 hcin_len; omega)).deg = Y_top := by simp [c_in, Y_top]
  have hcin_df0 : s5ItemsDF c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.dF, (hcin_all it hit).2, s5OpsDF])
  have hcin_ds0 : s5ItemsDS c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hcin_all it hit).2, s5OpsDS])
  have hcin_u10 : s5ItemsU1 c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [s5ItemU1, (hcin_all it hit).2])
  have hcin_bext0 : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.bExt, (hcin_all it hit).2, s5OpsBExt])
  have hcin_cext0 : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.cExt, (hcin_all it hit).2, s5OpsCExt])
  have hcin_cms : s5ItemsCMs c_in = (c_in_nat : Multiset ℕ) := by
    dsimp only [s5ItemsCMs, c_in]; rw [List.map_map]; congr 1
    apply List.ext_getElem (by simp); intro i hi _; simp [S5Item.dbc, s5OpsDBC]
  have hbf_raw_ne : b_fin_raw ≠ [] := by intro h; rw [h] at hf_len; simp at hf_len; clear * - hf_len hM3; omega
  have hb1u_ne : b1_unsort ≠ [] := by simp [b1_unsort, hbf_raw_ne]
  have hb1u_deg_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) b1_unsort := by
    dsimp only [b1_unsort]; rw [List.pairwise_map]
    exact hf_pw.imp (fun {x y} h => by dsimp only [s5LexStage1, s5Stage1ToItem] at h ⊢; omega)
  rcases s5Stage1ToItems_agg b_fin_raw with ⟨hb1u_len, hb1u_deg, hb1u_df, hb1u_ds, hb1u_u1, hb1u_wms, hb1u_bext, hb1u_cext⟩
  rcases s5SortItems_agg_and_head b1_unsort hb1u_ne hb1u_deg_pw with
    ⟨hb1_len_u, hb1_ms_u, hb1_lex, hb1_dsum, hb1_df, hb1_ds, hb1_u1, hb1_wms, _, hb1_bext, hb1_cext, hb1_hd_deg, hb1_hd_df⟩
  have hb1_len : b1.length = M := by dsimp only [b1]; rw [hb1_len_u, hb1u_len, hf_len]
  have hb1_mem : ∀ it, it ∈ b1 ↔ ∃ raw ∈ b_fin_raw, it = s5Stage1ToItem raw := fun it => by
    dsimp only [b1]; rw [← Multiset.mem_coe, hb1_ms_u, Multiset.mem_coe]
    simp only [b1_unsort, List.mem_map, eq_comm]
  have hb1_all : ∀ it ∈ b1, it.valid true := fun it hit => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩; exact (s5Stage1ToItem_props r).2.2.1.mpr (hf_all r hr)
  have hb1_hd_deg_raw : (b1[0]'(by clear * - hM3 hb1_len; omega)).deg = (b_fin_raw.head hbf_raw_ne).1 := by
    have h1 : (b1_unsort.head hb1u_ne) = s5Stage1ToItem (b_fin_raw.head hbf_raw_ne) := by simp only [b1_unsort, List.head_map]
    simpa [b1, h1, (s5Stage1ToItem_props _).1] using hb1_hd_deg
  have hb1_0 : 3 ≤ (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by rw [hb1_hd_deg_raw]; exact hf_hd hbf_raw_ne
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
  have hover : s5DcapAll b1 c_in < sr1 := by rw [← hdcap_eq, ← hst_sr]; exact hover_st
  clear hdcap_eq hdeg_list_eq hst_eq hover_st hst_sr hm1_st hrem0 dcap st
  have hleY_dcap : (b1[0]'(by clear * - hM3 hb1_len; omega)).deg ≤ Y_top →
      sr1 ≤ s5DcapAll b1 c_in := fun hleY => by
    have hbpw := hb1_lex.imp (fun {x y} h => (by dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))
    have hpt : ∀ i (hi : i < M), (b1[i]'(hb1_len.symm ▸ hi)).deg ≤ (c_in[i]'(hcin_len.symm ▸ hi)).deg := fun i hi => by
      have hle0 : (b1[i]'(hb1_len.symm ▸ hi)).deg ≤ (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by
        cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (hb1_len.symm ▸ hi)
      exact le_trans hle0 (le_trans hleY (hcin_geY _ (List.getElem_mem _)))
    have hd_ge : (b1.map (fun it => it.deg - 2)).sum ≤ s5DcapAll b1 c_in + 1 := by
      rw [s5DcapAll_add_one_eq b1 c_in (by clear * - hM3; omega) hb1_len hcin_len hb1_0 hcin0]
      have h1 : (b1.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, ((b1[i.val]'(hb1_len.symm ▸ i.isLt)).deg - 2) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb1_len]); intro i hi _; simp
      have h2 : (((b1.map (fun it => it.deg - 2)).zip (c_in.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin M, min ((b1[i.val]'(hb1_len.symm ▸ i.isLt)).deg - 2) ((c_in[i.val]'(hcin_len.symm ▸ i.isLt)).deg - 2) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb1_len, hcin_len]); intro i hi _; simp
      rw [h1, h2]; exact Finset.sum_le_sum (fun i _ => by have := hpt i.val i.isLt; clear * - this; omega)
    have hsb := list_sum_sub2_items b1 (fun it hit => (hb1_all it hit).1)
    have hs1' : (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + c₁ := by rw [hb1_dsum, hb1u_deg]; exact hf_s1
    clear * - hd_ge hsb hs1' hb1_len hc1; omega
  have hb0_gtY : Y_top < (b1[0]'(by clear * - hM3 hb1_len; omega)).deg := by
    by_contra hle; exact absurd (hleY_dcap (by clear * - hle; omega)) (by clear * - hover; omega)
  have hsrb : sr1 + 3 ≤ M + b₁_fin := by
    rcases hf_inv hbf_raw_ne with hleY | hok
    · exact absurd (hb1_hd_deg_raw.symm ▸ hleY) (by clear * - hb0_gtY; omega)
    · exact hok
  have h1_raw : ∀ r ∈ b_fin_raw, ∀ p ∈ r.2, p.1 - p.2 = 1 := fun r hr p hp => by
    have hle := hf_mbd r hr p hp; have hv := (hf_all r hr).2 p hp; clear * - hle hm_le1 hv; omega
  have h1_part : ∀ it ∈ b1, ∀ op ∈ it.ops, ∃ y, op = S5Op.partC y (y - 1) ∧ 2 ≤ y := fun it hit op hop => by
    rcases (hb1_mem it).mp hit with ⟨r, hr, rfl⟩
    rcases List.mem_map.mp hop with ⟨p, hp, rfl⟩
    have hv := (hf_all r hr).2 p hp; have h1 := h1_raw r hr p hp
    exact ⟨p.1, by congr 1; clear * - h1 hv; omega, by clear * - h1 hv; omega⟩
  have hinit_b : (b_s1_init.map (fun it => it.1 + attB it.2) : Multiset ℕ) = (bL : Multiset ℕ) := by
    dsimp only [b_s1_init]; rw [List.map_map]; congr 1
    apply List.ext_getElem (by simp); intro i hi _; simp [attB]
  have hinit_b1 : (b_s1_init.map (fun it => attB1 it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attB1])
  have hinit_s : (b_s1_init.map (fun it => attS it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attS])
  have hinit_c : (b_s1_init.map (fun it => attC it.2)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [hbs1_zero_att it hit, attC])
  have hsr_ds_eq : sr1 + s5ItemsDS b1 = s := by
    rw [hb1_ds, hb1u_ds]; have h := hf_s; rw [hinit_s, add_zero] at h; exact h
  have hb_ms_back : s5ItemsWMs b1 + s5ItemsBExt b1 + s5ItemsBExt c_in + replicate b₁_fin 1 = b := by
    rw [hb1_wms, hb1_bext, hb1u_wms, hb1u_bext, hcin_bext0, add_zero, hf_b, hinit_b, hb_split]
    rw [add_assoc, ← Multiset.replicate_add]
    have hb1_eq : (b_fin_raw.map (fun it => attB1 it.2)).sum + b₁_fin = b₁ := by
      have h := hf_b1; rw [hinit_b1, add_zero] at h; clear * - h; omega
    rw [hb1_eq]
  have hc_ms_back : s5ItemsCMs c_in + s5ItemsCExt b1 + s5ItemsCExt c_in + replicate c₁ 1 = c := by
    rw [hcin_cms, hb1_cext, hb1u_cext, hcin_cext0, add_zero, hc_split, ← hc_sp_list, ← Multiset.coe_add]
    have hco_eq : (b_fin_raw.map (fun it => attC it.2)).sum = (co_init : Multiset ℕ) := by
      have h := hf_c; rw [hinit_c, add_zero] at h; exact h
    rw [hco_eq]
  have hsum1_1 : (b1.map S5Item.deg).sum = (2 * M + 1) + sr1 + c₁ := by rw [hb1_dsum, hb1u_deg]; exact hf_s1
  have hsum2_1 : (b1.map S5Item.deg).sum + b₁_fin = (c_in.map S5Item.deg).sum + c₁ := by
    rw [hb1_dsum, hb1u_deg, hcin_deg]; exact hf_s2
  have hdf_b1_eq : s5ItemsDF b1 + b₁_fin = b₁ + co_init.length := by
    have haux_df : ∀ L : List (ℕ × ℕ), attValid L → attDF L = attB1 L + L.length := fun L hL => by
      induction L with | nil => simp [attDF, attB1] | cons p r ihr =>
        have hp := hL p (by simp); have hr := ihr (fun q hq => hL q (by simp [hq]))
        simp only [attDF, attB1, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
        clear * - hp hr; omega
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
    have hb1_eq : (b_fin_raw.map (fun it => attB1 it.2)).sum + b₁_fin = b₁ := by
      have h := hf_b1; rw [hinit_b1, add_zero] at h; clear * - h; omega
    rw [hb1_df, hb1u_df, hsum_df]; clear * - hb1_eq hcard_c; omega
  have hsum_f_1 : p + q + t = (2 * M + 1) + s5ItemsDF b1 + s5ItemsDF c_in + b₁_fin + c₁ := by
    rw [hcin_df0, add_zero]; clear * - hsum_f_init hdf_b1_eq; omega
  have hnot33_b1 : s5ItemsDF b1 + s5ItemsDF c_in = 0 →
      ¬((b1[0]'(by clear * - hM3 hb1_len; omega)).deg = 3 ∧ (c_in[0]'(by clear * - hM3 hcin_len; omega)).deg = 3) := by
    intro h0 ⟨hb3, hc3⟩
    have hco0 : co_init = [] := by
      have h1 := congrArg Multiset.card hf_c; rw [hinit_c, add_zero, Multiset.coe_card] at h1
      have h2 : ((b_fin_raw.map (fun it => attC it.2)).sum).card = (b_fin_raw.map (fun it => it.2.length)).sum := by
        clear * - ; induction b_fin_raw with | nil => simp | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, Multiset.card_add, ih]; simp [attC]
      have hlen0 : (b_fin_raw.map (fun it => it.2.length)).sum = 0 := by
        have hdf0 : (b_fin_raw.map (fun it => attDF it.2)).sum = 0 := by
          rw [hb1_df, hb1u_df, hcin_df0, add_zero] at h0; exact h0
        have hall : ∀ r ∈ b_fin_raw, r.2.length = 0 := fun r hr => by
          have hd0 : attDF r.2 = 0 := by have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun it => attDF it.2) hr); clear * - this hdf0; omega
          cases hrc : r.2 with | nil => rfl | cons u ur =>
            have hv := (hf_all r hr).2 u (by simp [hrc])
            simp only [hrc, attDF, List.map_cons, List.sum_cons] at hd0; clear * - hd0 hv; omega
        exact List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩; exact hall r hr)
      rw [h2, hlen0] at h1; exact List.eq_nil_of_length_eq_zero h1.symm
    have hb_eq : b_fin_raw.map Prod.fst = bL := by
      have h1 := hf_b; rw [hinit_b] at h1
      have hall : ∀ r ∈ b_fin_raw, attB r.2 = 0 := fun r hr => by
        have hco0' : (b_fin_raw.map (fun it => attC it.2)).sum = 0 := by rw [hinit_c, add_zero, hco0] at hf_c; exact hf_c
        have hr0 : attC r.2 = 0 := by
          have hcard := congrArg Multiset.card hco0'
          have hle : (attC r.2).card ≤ ((b_fin_raw.map (fun it => attC it.2)).sum).card := by
            have := List.perm_cons_erase hr
            have hs := (this.map (fun it => attC it.2)).sum_eq
            rw [hs, List.map_cons, List.sum_cons, Multiset.card_add]; exact Nat.le_add_right _ _
          simp only [Multiset.card_zero] at hcard; rw [hcard] at hle; exact Multiset.card_eq_zero.mp (by clear * - hle; omega)
        cases hrc : r.2 with | nil => simp [attB] | cons u ur => simp [hrc, attC] at hr0
      have hmap : b_fin_raw.map (fun it => it.1 + attB it.2) = b_fin_raw.map Prod.fst :=
        List.map_congr_left (fun r hr => by simp [hall r hr])
      rw [hmap] at h1
      exact list_eq_of_pairwise_ge_of_coe_eq _ _
        (by rw [List.pairwise_map]; exact hf_pw.imp (fun {x y} h => by dsimp only [s5LexStage1] at h; omega)) hbL_pw h1
    have hbL0 : bL[0]'(by clear * - hM3; omega) = 3 := by
      have := congrArg (fun L => L[0]?) hb_eq
      simp only [List.getElem?_eq_getElem (by clear * - hM3; omega : 0 < bL.length),
        List.getElem?_eq_getElem (by simp [hf_len]; clear * - hM3; omega : 0 < (b_fin_raw.map Prod.fst).length),
        List.getElem_map, Option.some.injEq] at this
      rw [← this, ← List.head_eq_getElem hbf_raw_ne, ← hb1_hd_deg_raw]; exact hb3
    exact hnot33_init hco0 ⟨hbL0, by simpa [c_in] using hc3⟩
  let b_att := b1.map s5ItemPartCToAttachC
  have hba_len : b_att.length = M := by simp [b_att, hb1_len]
  have hba_deg : b_att.map S5Item.deg = b1.map S5Item.deg := by
    dsimp only [b_att]; rw [List.map_map]; exact List.map_congr_left (fun _ _ => rfl)
  have hba_df : s5ItemsDF b_att = s5ItemsDF b1 := by
    dsimp only [s5ItemsDF, b_att]; rw [List.map_map]; congr 1
    exact List.map_congr_left (fun it hit => (s5ItemPartCToAttachC_props it (h1_part it hit)).2.2.2.2.1)
  have hba_ds : s5ItemsDS b_att = s5ItemsDS b1 := by
    dsimp only [s5ItemsDS, b_att]; rw [List.map_map]; congr 1
    exact List.map_congr_left (fun it hit => (s5ItemPartCToAttachC_props it (h1_part it hit)).2.2.2.2.2.1)
  have hba_u1 : s5ItemsU1 b_att = s5ItemsU1 b1 := by
    dsimp only [s5ItemsU1, b_att]; rw [List.map_map]; congr 1
    exact List.map_congr_left (fun it hit => (s5ItemPartCToAttachC_props it (h1_part it hit)).2.2.2.2.2.2.2.2.2.2)
  have hba_wms : s5ItemsWMs b_att = s5ItemsWMs b1 := by
    dsimp only [s5ItemsWMs, b_att]; rw [List.map_map]; congr 1
    exact List.map_congr_left (fun it hit => by
      have hp := s5ItemPartCToAttachC_props it (h1_part it hit); simp only [Function.comp_def, hp.1, hp.2.2.2.2.2.2.1])
  have hba_bext : s5ItemsBExt b_att = s5ItemsBExt b1 := by
    dsimp only [s5ItemsBExt, b_att]; rw [List.map_map]; congr 1
    exact List.map_congr_left (fun it hit => (s5ItemPartCToAttachC_props it (h1_part it hit)).2.2.2.2.2.2.2.2.1)
  have hba_cext : s5ItemsCExt b_att = s5ItemsCExt b1 := by
    dsimp only [s5ItemsCExt, b_att]; rw [List.map_map]; congr 1
    exact List.map_congr_left (fun it hit => (s5ItemPartCToAttachC_props it (h1_part it hit)).2.2.2.2.2.2.2.2.2.1)
  have hba_lex : List.Pairwise s5LexItems b_att := by
    dsimp only [b_att]; rw [List.pairwise_map]
    exact hb1_lex.imp_of_mem (fun {x y} hx hy h => by
      have px := s5ItemPartCToAttachC_props x (h1_part x hx)
      have py := s5ItemPartCToAttachC_props y (h1_part y hy)
      dsimp only [s5LexItems] at h ⊢; rw [px.1, py.1, px.2.2.2.2.1, py.2.2.2.2.1]; exact h)
  have hba_flt2 : (b_att.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
      (b1.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
    dsimp only [b_att]; rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr (fun it hit => by
      have hp := s5ItemPartCToAttachC_props it (h1_part it hit)
      simp only [Function.comp_def, hp.1, not_congr hp.2.1])
  have hna3_att : ¬((∀ it ∈ b_att, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr1 = M - 2 ∧ b₁_fin = 1 ∧ c₁ = 1) := by
    rintro ⟨hb3, hc3, _, _, _⟩
    have hb3' : ∀ it ∈ b1, it.deg = 3 := fun it hit => hb3 (s5ItemPartCToAttachC it) (List.mem_map_of_mem hit)
    have hle := hleY_dcap (by
      have h1 := hb3' _ (List.getElem_mem (l := b1) (n := 0) (by clear * - hM3 hb1_len; omega))
      have h2 := hc3 _ (List.getElem_mem (l := c_in) (n := M - 1) (by clear * - hM3 hcin_len; omega))
      clear * - h1 h2 hcin_last; omega)
    clear * - hle hover; omega
  have hb1_flt2 : (b1.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
      (b_fin_raw.filter (fun z => decide (z.1 = 2 ∧ z.2 ≠ []))).length := by
    have hp : b1.Perm b1_unsort := Multiset.coe_eq_coe.mp hb1_ms_u
    rw [(hp.filter _).length_eq]; dsimp only [b1_unsort]; rw [List.filter_map, List.length_map]; congr 1
    exact List.filter_congr (fun r _ => by simp only [Function.comp_def, s5Stage1ToItem, ne_eq, List.map_eq_nil_iff])
  have hds_b1 : 3 + sr1 + s5ItemsDS b1 ≤ M + b₁_fin := by
    rw [hb1_ds, hb1u_ds]
    have hattB1_0 : (b_fin_raw.map (fun it => attB1 it.2)).sum = 0 := by
      apply List.sum_eq_zero; intro x hx; rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      apply List.sum_eq_zero; intro y hy; rcases List.mem_map.mp hy with ⟨u, hu, rfl⟩
      have h1 := h1_raw r hr u hu; have hv := (hf_all r hr).2 u hu; clear * - h1 hv; omega
    have hb1_eq_init : b₁_fin = b₁ := by
      have h := hf_b1; rw [hattB1_0, hinit_b1, add_zero, add_zero] at h; exact h
    have hsr_s : sr1 + (b_fin_raw.map (fun it => attS it.2)).sum = s := by
      have h := hf_s; rw [hinit_s, add_zero] at h; exact h
    clear * - hsr_s hb1_eq_init hsrb_init; omega
  have hbu1_le : 3 + sr1 + s5ItemsU1 b1 ≤ M + b₁_fin := by
    rw [hb1_u1, hb1u_u1]; exact hf_ubud (fun r hr p hp => by have := h1_raw r hr p hp; omega)
  rcases s5_F3A_phase1a M b_att c_in le_rfl hM3 hb1_fin hc1 hba_len hcin_len hba_lex hcin_lex
      (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; rw [(s5ItemPartCToAttachC_props x (h1_part x hx)).2.2.2.1]; exact hb1_all x hx)
      (fun it hit => (hcin_all it hit).1)
      (by simp [b_att, s5ItemPartCToAttachC]; exact hb1_0) hcin0
      (fun it hit op hop => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemPartCToAttachC_props x (h1_part x hx)).2.2.1 op hop)
      (fun it hit op hop => by rw [(hcin_all it hit).2] at hop; simp at hop)
      (fun it hit hne => by
        rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
        have hp := s5ItemPartCToAttachC_props x (h1_part x hx)
        rcases (hb1_mem x).mp hx with ⟨r, hr, rfl⟩
        simp only [b_att, List.getElem_map, s5ItemPartCToAttachC, s5Stage1ToItem, hcin_last, hb1_hd_deg_raw]
        exact hf_gap1 r hr (fun h0 => hne (hp.2.1.mpr (by simp [s5Stage1ToItem, h0]))) hbf_raw_ne)
      (fun it hit hne => absurd (hcin_all it hit).2 hne)
      (fun z hz hz2 => by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        have hp := s5ItemPartCToAttachC_props x (h1_part x hx)
        rcases (hb1_mem x).mp hx with ⟨r, hr, rfl⟩
        rw [hp.2.2.2.2.1, (s5Stage1ToItem_props r).2.2.2.1]
        have hr2 : r.1 = 2 := by rw [← (s5Stage1ToItem_props r).1, ← hp.1]; exact hz2
        rcases hf_d2_1 h1_raw r hr hr2 with h0 | ⟨w, hwin, hw3, hwle⟩
        · exact Or.inl h0
        · have hw_in : s5Stage1ToItem w ∈ b1 := (hb1_mem _).mpr ⟨w, hwin, rfl⟩
          have hpw := s5ItemPartCToAttachC_props (s5Stage1ToItem w) (h1_part _ hw_in)
          exact Or.inr ⟨s5ItemPartCToAttachC (s5Stage1ToItem w), List.mem_map_of_mem hw_in,
            by rw [hpw.1]; exact hw3, by rw [hpw.2.2.2.2.1, (s5Stage1ToItem_props w).2.2.2.1]; exact hwle⟩)
      (fun z hz _ => Or.inl (by simp [S5Item.dF, (hcin_all z hz).2, s5OpsDF]))
      (fun z hz hz2 hne heq => by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
        have hp := s5ItemPartCToAttachC_props x (h1_part x hx)
        have hp0 := s5ItemPartCToAttachC_props (b1[0]'(by clear * - hb1_len hM3; omega)) (h1_part _ (List.getElem_mem _))
        rcases (hb1_mem x).mp hx with ⟨r, hr, rfl⟩
        have hr2 : r.1 = 2 := by rw [← (s5Stage1ToItem_props r).1, ← hp.1]; exact hz2
        simp only [b_att, List.getElem_map, hp0.1, hp.2.2.2.2.1, hp0.2.2.2.2.1, hcin_last] at heq ⊢
        rw [(s5Stage1ToItem_props r).2.2.2.1]
        have hhd_le : attDF (b_fin_raw.head hbf_raw_ne).2 ≤ (b1[0]'(by clear * - hb1_len hM3; omega)).dF := by
          have h1 : (b1_unsort.head hb1u_ne) = s5Stage1ToItem (b_fin_raw.head hbf_raw_ne) := by simp only [b1_unsort, List.head_map]
          have h2 := hb1_hd_df; rw [h1, (s5Stage1ToItem_props _).2.2.2.1] at h2; exact h2
        have hr_ne : r.2 ≠ [] := fun h0 => hne (hp.2.1.mpr (by simp [s5Stage1ToItem, h0]))
        have h3 := hf_d2t_1 h1_raw r hr hr2 hr_ne hbf_raw_ne (by rw [← hb1_hd_deg_raw]; exact heq)
        clear * - h3 hhd_le; omega)
      (fun z hz _ hne _ => absurd (hcin_all z hz).2 hne)
      (Or.inr fun z hz _ => (hcin_all z hz).2)
      (fun h5 => by
        rw [hba_flt2, hb1_flt2]
        exact hf_5d2_1 h1_raw hbf_raw_ne (by rw [← hb1_hd_deg_raw]; simpa [b_att, s5ItemPartCToAttachC] using h5))
      (fun _ => by
        have hf0 : (c_in.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp [(hcin_all z hz).2]
        rw [hf0]; clear * - hf_src; omega)
      (fun _ w hw hne => absurd (hcin_all w hw).2 hne)
      (fun ⟨z, hz, _, hne⟩ => absurd (hcin_all z hz).2 hne)
      (by rw [hba_deg]; exact hsum1_1) (by rw [hba_deg]; exact hsum2_1)
      hf_src hsrb
      (by rw [hba_u1]; exact hbu1_le) (by rw [hcin_u10]; clear * - hf_src; omega)
      (by rw [hba_ds]; exact hds_b1) (by rw [hcin_ds0]; clear * - hf_src; omega)
      (by rw [hcin_u10]; exact Nat.zero_le _) hna3_att
      (by rw [hba_df]; simp only [b_att, List.getElem_map, s5ItemPartCToAttachC]; exact hnot33_b1) with
    ⟨bf, cf, srf, hbf3, hcfl, _hbfl_le, hbflex, hcflex, hbf_all, hcf_all, hbf0, hcf0,
     hbf_att, hcf_att, hbf_gap, hcf_gap, hbf_d2, hcf_d2, hbf_d2t, hcf_d2t, hone2f,
     h5_d2bf, h5_d2cf, hbc_d2gf, hcb_d2gf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
     hsrcf, hsrbf, hub_bf, hub_cf, _, _, _, hna3f, hn33f, hexit⟩
  exact ⟨⟨bf, cf, srf, b₁_fin, c₁, hbf3, hcfl, hb1_fin, hc1, hbflex, hcflex, hbf_all, hcf_all, hbf0, hcf0,
    hbf_att, hcf_att, hbf_gap, hcf_gap, hbf_d2, hcf_d2, hbf_d2t, hcf_d2t, hone2f,
    h5_d2bf, h5_d2cf, hbc_d2gf, hcb_d2gf, hs1f, hs2f,
    by rw [hba_df] at hdff; clear * - hsum_f_1 hdff; omega,
    hsrcf, hsrbf, hub_bf, hub_cf, hna3f, hn33f,
    by rw [hba_ds, hcin_ds0, add_zero] at hdsf; rw [hdsf, hsr_ds_eq],
    by rw [hwmf, hba_wms, hba_bext]; exact hb_ms_back,
    by rw [hcmf, hba_cext]; exact hc_ms_back, hexit⟩⟩

private lemma f3a_tail_head_le_head (L : List (ℕ × List ℕ)) (hL : 2 ≤ L.length)
    (hpw : List.Pairwise (fun u v : ℕ × List ℕ => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L) :
    (L.tail.headD (0, [])).1 ≤ (L.headD (0, [])).1 := by
  cases L with
  | nil => simp at hL
  | cons a tl =>
    cases tl with
    | nil => simp at hL
    | cons b tl2 =>
      have h := (List.pairwise_cons.mp hpw).1 b (by simp)
      change b.1 ≤ a.1; omega

private lemma f3a_dispatch_nonterm {d p q t srf b₁ c₁ : ℕ} {a b c : Multiset ℕ}
    (hH2 : H2) (hH3 : H3) (hH4 : H4) (bF cF : List (ℕ × List ℕ)) :
    let M := bF.length; let T := List (ℕ × List ℕ)
    let ds (L : T) := (L.map (fun r => (r.2.map (· - 1)).sum)).sum
    let df (L : T) := (L.map (·.2.length)).sum
    let ok (L : T) :=
      List.Pairwise (fun u v => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) L ∧
      (∀ r ∈ L, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
      (∀ r ∈ L, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ L, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1)
    let n2 (L : T) := L.countP (fun z => z.1 == 2 && !z.2.isEmpty)
    let ms (L : T) := ((L.map (fun r => r.1 + r.2.sum) : Multiset ℕ), (L.map (fun r => (r.2 : Multiset ℕ))).sum)
    let bH := bF.headD (0, []); let cH := cF.headD (0, [])
    let bL := bF.getLastD (0, []); let cL := cF.getLastD (0, [])
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ →
    4 ≤ M → cF.length = M → ok bF → ok cF → 3 ≤ bH.1 → 3 ≤ cH.1 →
    (∀ r ∈ bF, r.2 ≠ [] → bH.1 ≤ r.1 + cL.1) →
    (∀ r ∈ cF, r.2 ≠ [] → cH.1 ≤ r.1 + bL.1) →
    (bF.map (·.1)).sum = 2 * M + 1 + srf + c₁ →
    (bF.map (·.1)).sum + b₁ = (cF.map (·.1)).sum + c₁ →
    p + q + t = 2 * M + 1 + df bF + df cF + b₁ + c₁ →
    3 + srf + df bF ≤ M + b₁ → 3 + srf + df cF ≤ M + c₁ →
    (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 < srf →
    (((cF.map (·.1 - 2)).zip (bF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 =
      (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 →
    (n2 bF = 0 ∨ n2 cF = 0) →
    (5 ≤ bH.1 → 3 + srf + 2 * n2 bF ≤ M + b₁) →
    (5 ≤ cH.1 → 3 + srf + 2 * n2 cF ≤ M + c₁) →
    (0 < n2 bF → ∀ w ∈ cF, w.2 ≠ [] → bH.1 ≤ w.1 + 1 ∨ bH.1 ≤ cH.1) →
    (0 < n2 cF → ∀ w ∈ bF, w.2 ≠ [] → cH.1 ≤ w.1 + 1 ∨ cH.1 ≤ bH.1) →
    (∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → bH.1 = 2 + cL.1 → z.2.length ≤ bH.2.length + 1) →
    (∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → cH.1 = 2 + bL.1 → z.2.length ≤ cH.2.length + 1) →
    (bL.2 ≠ [] ∨ cL.2 ≠ [] ∨ srf < bL.1 + cL.1 - 2 ∨
      (bH.1 = 4 ∧ cH.1 = 4 ∧ bL.1 = 2 ∧ cL.1 = 2) ∨
      bH.1 < bL.1 + cL.1 ∨ (bH.1 = bL.1 + cL.1 ∧ (bF.tail.headD (0, [])).1 < bH.1) ∨
      cH.1 < bL.1 + cL.1 ∨ (cH.1 = bL.1 + cL.1 ∧ (cF.tail.headD (0, [])).1 < cH.1)) →
    p + q + t + srf + ds bF + ds cF = d →
    t ::ₘ p ::ₘ q ::ₘ replicate (srf + ds bF + ds cF) 1 = a →
    (ms bF).1 + (ms cF).2 + replicate b₁ 1 = b →
    (ms cF).1 + (ms bF).2 + replicate c₁ 1 = c →
    ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  intro M T ds df ok n2 ms bH cH bL cL hp2 hpq hq3 hqt hb1 hc1 hM4 hcl hok_b hok_c hbH3 hcH3
    hbF_gap hcF_gap hbF_s1 hbF_s2 hsum_f_fl hbF_u1 hcF_u1 hover_fl hdc_sym hone2_fl h5_b_fl h5_c_fl
    hbc_fl hcb_fl hb_d2t_fl hc_d2t_fl hexit_fl hd_eq ha_back hb_flat hc_flat
  dsimp only [bH, cH, bL, cL] at *
  clear cL bL cH bH
  have hcF_s1 : (cF.map (·.1)).sum = 2 * cF.length + 1 + srf + b₁ := by
    dsimp only [M] at hbF_s1; rw [hcl]; clear * - hbF_s1 hbF_s2; omega
  have hcF_s2 : (cF.map (·.1)).sum + c₁ = (bF.map (·.1)).sum + b₁ := hbF_s2.symm
  have hsum_f_fl_c : p + q + t = 2 * cF.length + 1 + df cF + df bF + c₁ + b₁ := by
    dsimp only [M] at hsum_f_fl; rw [hcl]; clear * - hsum_f_fl; omega
  have hfinish : (∃ x y z : Perm (Fin (p + q + t + srf + ds bF + ds cF)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (srf + ds bF + ds cF) 1 ∧
      fullCycleType y = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
      fullCycleType z = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z) →
      ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro h; rw [← hd_eq, ← ha_back, ← hb_flat, ← hc_flat]; exact h
  have hfinish_flip : (∃ x y z : Perm (Fin (p + q + t + srf + ds cF + ds bF)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (srf + ds cF + ds bF) 1 ∧
      fullCycleType y = (ms cF).1 + (ms bF).2 + replicate c₁ 1 ∧
      fullCycleType z = (ms bF).1 + (ms cF).2 + replicate b₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z) →
      ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro h
    have hd_fl : p + q + t + srf + ds cF + ds bF = d := by clear * - hd_eq; omega
    have ha_fl : t ::ₘ p ::ₘ q ::ₘ replicate (srf + ds cF + ds bF) 1 = a := by
      rw [← ha_back]; congr 4; exact Nat.add_right_comm _ _ _
    rw [← hd_fl, ← ha_fl, ← hb_flat, ← hc_flat]; exact f3a_perm_flip h
  by_cases hbd_e1 : ((bF.getLastD (0, [])).2 ≠ [] ∧ (cF.getLastD (0, [])).2 ≠ []) ∨
      ((bF.getLastD (0, [])).2 = [] ∧ (cF.getLastD (0, [])).2 = [] ∧ srf < (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 - 2)
  · by_cases hxy : (bF.getLastD (0, [])).1 ≤ (cF.getLastD (0, [])).1
    · exact hfinish (hH2 p q t srf b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcl
        hok_b hok_c hbH3 hcH3 hbF_gap hcF_gap hbF_s1 hbF_s2 hsum_f_fl
        hbF_u1 hcF_u1 hover_fl hxy hone2_fl h5_b_fl h5_c_fl hbc_fl hcb_fl hbd_e1)
    · exact hfinish_flip (hH2 p q t srf c₁ b₁ cF bF (hcl.symm ▸ hM4) hp2 hpq hq3 hqt hc1 hb1 hcl.symm
        hok_c hok_b hcH3 hbH3 hcF_gap hbF_gap hcF_s1 hcF_s2 hsum_f_fl_c
        (hcl.symm ▸ hcF_u1) (hcl.symm ▸ hbF_u1)
        (hdc_sym.symm ▸ hover_fl) (by clear * - hxy; omega) hone2_fl.symm
        (hcl.symm ▸ h5_c_fl) (hcl.symm ▸ h5_b_fl) hcb_fl hbc_fl
        (by rcases hbd_e1 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩; exact Or.inl ⟨h2, h1⟩; exact Or.inr ⟨h2, h1, by clear * - h3; omega⟩))
  · by_cases hle4 : (bF.headD (0, [])).1 ≤ 4 ∨ (cF.headD (0, [])).1 ≤ 4
    · by_cases hbc0 : (bF.headD (0, [])).1 ≤ (cF.headD (0, [])).1
      · have hb4 : (bF.headD (0, [])).1 ≤ 4 := by rcases hle4 with h | h; exact h; clear * - h hbc0; omega
        refine hfinish (hH3 p q t srf b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcl
          hok_b hok_c hbH3 hcH3 hbF_gap hcF_gap hbF_s1 hbF_s2 hsum_f_fl
          hbF_u1 hcF_u1 hover_fl hb4 hbc0 hone2_fl hb_d2t_fl hc_d2t_fl h5_c_fl hcb_fl ?_)
        intro hc5 hxb2 hyc2 hbn hcn
        rcases hexit_fl with h1 | h2 | h3 | ⟨_, hc4, _, _⟩ | h5 | ⟨_, h6⟩ | h7 | ⟨h8, _⟩
        · exact absurd hbn h1
        · exact absurd hcn h2
        · exact absurd (Or.inr ⟨hbn, hcn, h3⟩) hbd_e1
        · exfalso; clear * - hc4 hc5; omega
        · have hle := f3a_tail_head_le_head bF (by dsimp only [M] at hM4; clear * - hM4; omega) hok_b.1
          clear * - hle h5 hxb2 hyc2; omega
        · clear * - h6 hb4; omega
        · exfalso; clear * - h7 hc5 hxb2 hyc2; omega
        · exfalso; clear * - h8 hc5 hxb2 hyc2; omega
      · have hc4 : (cF.headD (0, [])).1 ≤ 4 := by rcases hle4 with h | h; clear * - h hbc0; omega; exact h
        refine hfinish_flip (hH3 p q t srf c₁ b₁ cF bF (hcl.symm ▸ hM4) hp2 hpq hq3 hqt hc1 hb1 hcl.symm
          hok_c hok_b hcH3 hbH3 hcF_gap hbF_gap hcF_s1 hcF_s2 hsum_f_fl_c
          (hcl.symm ▸ hcF_u1) (hcl.symm ▸ hbF_u1)
          (hdc_sym.symm ▸ hover_fl) hc4 (by clear * - hbc0; omega) hone2_fl.symm hc_d2t_fl hb_d2t_fl
          (hcl.symm ▸ h5_b_fl) hbc_fl ?_)
        intro hb5 hyc2 hxb2 hcn hbn
        rcases hexit_fl with h1 | h2 | h3 | ⟨hb4, _, _, _⟩ | h5 | ⟨h6, _⟩ | h7 | ⟨_, h8⟩
        · exact absurd hbn h1
        · exact absurd hcn h2
        · exact absurd (Or.inr ⟨hbn, hcn, h3⟩) hbd_e1
        · exfalso; clear * - hb4 hb5; omega
        · exfalso; clear * - h5 hb5 hxb2 hyc2; omega
        · exfalso; clear * - h6 hb5 hxb2 hyc2; omega
        · have hle := f3a_tail_head_le_head cF (by dsimp only [M] at hM4 hcl; clear * - hM4 hcl; omega) hok_c.1
          clear * - hle h7 hxb2 hyc2; omega
        · clear * - h8 hc4; omega
    · have hb5 : 5 ≤ (bF.headD (0, [])).1 := by clear * - hle4; omega
      have hc5 : 5 ≤ (cF.headD (0, [])).1 := by clear * - hle4; omega
      have hexit5 : (bF.getLastD (0, [])).2 ≠ [] ∨ (cF.getLastD (0, [])).2 ≠ [] ∨
          (bF.headD (0, [])).1 < (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∨
          ((bF.headD (0, [])).1 = (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∧ (bF.tail.headD (0, [])).1 < (bF.headD (0, [])).1) ∨
          (cF.headD (0, [])).1 < (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∨
          ((cF.headD (0, [])).1 = (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∧ (cF.tail.headD (0, [])).1 < (cF.headD (0, [])).1) := by
        rcases hexit_fl with h1 | h2 | h3 | ⟨hb4, _, _, _⟩ | h5 | h6 | h7 | h8
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · by_cases hbn : (bF.getLastD (0, [])).2 = []
          · by_cases hcn : (cF.getLastD (0, [])).2 = []
            · exact absurd (Or.inr ⟨hbn, hcn, h3⟩) hbd_e1
            · exact Or.inr (Or.inl hcn)
          · exact Or.inl hbn
        · exfalso; clear * - hb4 hb5; omega
        · exact Or.inr (Or.inr (Or.inl h5))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))
      have hbL_mem : bF.getLastD (0, []) ∈ bF := by
        rw [f3a_getLastD_eq_getElem bF (0, []) (by dsimp only [M] at hM4; clear * - hM4; omega)]; exact List.getElem_mem _
      have hcL_mem : cF.getLastD (0, []) ∈ cF := by
        rw [f3a_getLastD_eq_getElem cF (0, []) (by dsimp only [M] at hM4 hcl; clear * - hM4 hcl; omega)]; exact List.getElem_mem _
      by_cases hxb3 : 3 ≤ (bF.getLastD (0, [])).1
      · exact hfinish (hH4 p q t srf b₁ c₁ bF cF hM4 hp2 hpq hq3 hqt hb1 hc1 hcl
          hok_b hok_c hbH3 hcH3 hbF_gap hcF_gap hbF_s1 hbF_s2 hsum_f_fl
          hbF_u1 hcF_u1 hover_fl hb5 hc5 hxb3 hc_d2t_fl (h5_c_fl hc5) hexit5)
      · have hxb2 : (bF.getLastD (0, [])).1 = 2 := by
          have := (hok_b.2.1 _ hbL_mem).1; clear * - this hxb3; omega
        have hyc3 : 3 ≤ (cF.getLastD (0, [])).1 := by
          by_contra hyc_lt
          have hyc2 : (cF.getLastD (0, [])).1 = 2 := by
            have := (hok_c.2.1 _ hcL_mem).1; clear * - this hyc_lt; omega
          rcases hexit5 with h1 | h2 | h3 | ⟨h4, _⟩ | h5 | ⟨h6, _⟩
          · have := hbF_gap _ hbL_mem h1; clear * - this hb5 hxb2 hyc2; omega
          · have := hcF_gap _ hcL_mem h2; clear * - this hc5 hxb2 hyc2; omega
          · clear * - h3 hb5 hxb2 hyc2; omega
          · clear * - h4 hb5 hxb2 hyc2; omega
          · clear * - h5 hc5 hxb2 hyc2; omega
          · clear * - h6 hc5 hxb2 hyc2; omega
        refine hfinish_flip (hH4 p q t srf c₁ b₁ cF bF (hcl.symm ▸ hM4) hp2 hpq hq3 hqt hc1 hb1 hcl.symm
          hok_c hok_b hcH3 hbH3 hcF_gap hbF_gap hcF_s1 hcF_s2 hsum_f_fl_c
          (hcl.symm ▸ hcF_u1) (hcl.symm ▸ hbF_u1)
          (hdc_sym.symm ▸ hover_fl) hc5 hb5 hyc3 hb_d2t_fl (hcl.symm ▸ h5_b_fl hb5) ?_)
        rcases hexit5 with h1 | h2 | h3 | h4 | h5 | h6
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h2
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - h3; omega)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by clear * - h4; omega, h4.2⟩))))
        · exact Or.inr (Or.inr (Or.inl (by clear * - h5; omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by clear * - h6; omega, h6.2⟩)))

private lemma f3a_dispatch_out {d p q t s : ℕ} {a b c : Multiset ℕ}
    (hH1 : H1) (hH2 : H2) (hH3 : H3) (hH4 : H4)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (ha_eq : a = p ::ₘ q ::ₘ t ::ₘ replicate s 1) (hdA : p + q + t + s = d)
    (o : F3AOut p q t s b c) :
    ∃ x y z : Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases o with ⟨bf, cf, srf, b₁, c₁, hbf3, hcfl, hb1, hc1, hbflex, hcflex, hbf_all, hcf_all,
    hbf0, hcf0, hbf_att, hcf_att, hbf_gap, hcf_gap, hbf_d2, hcf_d2, hbf_d2t, hcf_d2t, hone2f,
    h5_d2bf, h5_d2cf, hbc_d2gf, hcb_d2gf, hs1f, hs2f, hsum_ff, hsrcf, hsrbf, hub_bf, hub_cf,
    hna3f, hn33f, hds_back, hb_back, hc_back, hexit⟩
  set M := bf.length
  let bF := bf.map s5ItemToFlat
  let cF := cf.map s5ItemToFlat
  rcases s5ItemsToFlat_agg_b bf hbf_att with ⟨hbFl, hbFdeg, hbFdf, hbFu1, hbFds, hbFwms, hbFbext0, hbFcext⟩
  rcases s5ItemsToFlat_agg_c cf hcf_att with ⟨hcFl, hcFdeg, hcFdf, hcFu1, hcFds, hcFcms, hcFbext, hcFcext0⟩
  have hbF_len : bF.length = M := hbFl
  have hcF_len : cF.length = M := by rw [hcFl, hcfl]
  have hd_eq : p + q + t + srf + (bF.map (fun r => (r.2.map (· - 1)).sum)).sum +
      (cF.map (fun r => (r.2.map (· - 1)).sum)).sum = d := by
    rw [hbFds, hcFds]; clear * - hdA hds_back; omega
  have ha_back : t ::ₘ p ::ₘ q ::ₘ replicate (srf + (bF.map (fun r => (r.2.map (· - 1)).sum)).sum +
      (cF.map (fun r => (r.2.map (· - 1)).sum)).sum) 1 = a := by
    rw [hbFds, hcFds, hds_back, ha_eq, Multiset.cons_swap t p, Multiset.cons_swap t q]
  have hb_flat : (bF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (cF.map (fun r => (r.2 : Multiset ℕ))).sum +
      replicate b₁ 1 = b := by
    rw [hbFwms, hcFbext]; rw [hbFbext0, add_zero] at hb_back; exact hb_back
  have hc_flat : (cF.map (fun r => r.1 + r.2.sum) : Multiset ℕ) + (bF.map (fun r => (r.2 : Multiset ℕ))).sum +
      replicate c₁ 1 = c := by
    rw [hcFcms, hbFcext]; rw [hcFcext0, add_zero] at hc_back; exact hc_back
  have hok_b : List.Pairwise (fun u v : ℕ × List ℕ => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) bF ∧
      (∀ r ∈ bF, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
      (∀ r ∈ bF, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ bF, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [bF]; rw [List.pairwise_map]
      exact hbflex.imp_of_mem (fun {x y} hx hy h => by
        have px := s5ItemToFlat_props_b x (hbf_att x hx); have py := s5ItemToFlat_props_b y (hbf_att y hy)
        dsimp only [s5LexItems] at h; rw [px.1, py.1, px.2.2.1, py.2.2.1]; exact h)
    · intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      exact (s5ItemToFlat_props_b x (hbf_att x hx)).2.2.2.2.2.2.2.2 (hbf_all x hx)
    · intro r hr hr2; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      have px := s5ItemToFlat_props_b x (hbf_att x hx)
      rcases hbf_d2 x hx (px.1 ▸ hr2) with h0 | ⟨w, hwin, hw3, hwle⟩
      · left; exact List.eq_nil_of_length_eq_zero (by rw [px.2.2.1, h0])
      · have pw := s5ItemToFlat_props_b w (hbf_att w hwin)
        exact Or.inr ⟨s5ItemToFlat w, List.mem_map_of_mem hwin, by rw [pw.1]; exact hw3, by rw [px.2.2.1, pw.2.2.1]; exact hwle⟩
  have hok_c : List.Pairwise (fun u v : ℕ × List ℕ => u.1 > v.1 ∨ u.1 = v.1 ∧ u.2.length ≥ v.2.length) cF ∧
      (∀ r ∈ cF, 2 ≤ r.1 ∧ ∀ x ∈ r.2, 2 ≤ x) ∧
      (∀ r ∈ cF, r.1 = 2 → r.2 = [] ∨ ∃ w ∈ cF, 3 ≤ w.1 ∧ r.2.length ≤ w.2.length + 1) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [cF]; rw [List.pairwise_map]
      exact hcflex.imp_of_mem (fun {x y} hx hy h => by
        have px := s5ItemToFlat_props_c x (hcf_att x hx); have py := s5ItemToFlat_props_c y (hcf_att y hy)
        dsimp only [s5LexItems] at h; rw [px.1, py.1, px.2.2.1, py.2.2.1]; exact h)
    · intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      exact (s5ItemToFlat_props_c x (hcf_att x hx)).2.2.2.2.2.2.2.2 (hcf_all x hx)
    · intro r hr hr2; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      have px := s5ItemToFlat_props_c x (hcf_att x hx)
      rcases hcf_d2 x hx (px.1 ▸ hr2) with h0 | ⟨w, hwin, hw3, hwle⟩
      · left; exact List.eq_nil_of_length_eq_zero (by rw [px.2.2.1, h0])
      · have pw := s5ItemToFlat_props_c w (hcf_att w hwin)
        exact Or.inr ⟨s5ItemToFlat w, List.mem_map_of_mem hwin, by rw [pw.1]; exact hw3, by rw [px.2.2.1, pw.2.2.1]; exact hwle⟩
  have hbH_eq : bF.headD (0, []) = s5ItemToFlat (bf[0]'(s5g_lt0_ge3 hbf3)) := by
    rw [f3a_headD_eq_getElem0 bF (0, []) (by rw [hbF_len]; clear * - hbf3; omega)]; simp [bF]
  have hcH_eq : cF.headD (0, []) = s5ItemToFlat (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)) := by
    rw [f3a_headD_eq_getElem0 cF (0, []) (by rw [hcF_len]; clear * - hbf3; omega)]; simp [cF]
  have hbL_eq : bF.getLastD (0, []) = s5ItemToFlat (bf[M - 1]'(s5g_lt_pred_ge3 hbf3)) := by
    rw [f3a_getLastD_eq_getElem bF (0, []) (by rw [hbF_len]; clear * - hbf3; omega)]; simp [bF, hbF_len]
  have hcL_eq : cF.getLastD (0, []) = s5ItemToFlat (cf[M - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)) := by
    rw [f3a_getLastD_eq_getElem cF (0, []) (by rw [hcF_len]; clear * - hbf3; omega)]; simp [cF, hcF_len]
  have hbH1 : (bF.headD (0, [])).1 = (bf[0]'(s5g_lt0_ge3 hbf3)).deg := by rw [hbH_eq]; rfl
  have hcH1 : (cF.headD (0, [])).1 = (cf[0]'(hcfl.symm ▸ s5g_lt0_ge3 hbf3)).deg := by rw [hcH_eq]; rfl
  have hbL1 : (bF.getLastD (0, [])).1 = (bf[M - 1]'(s5g_lt_pred_ge3 hbf3)).deg := by rw [hbL_eq]; rfl
  have hcL1 : (cF.getLastD (0, [])).1 = (cf[M - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).deg := by rw [hcL_eq]; rfl
  have hbL_nil : (bF.getLastD (0, [])).2 = [] ↔ (bf[M - 1]'(s5g_lt_pred_ge3 hbf3)).ops = [] := by
    rw [hbL_eq]; exact (s5ItemToFlat_props_b _ (hbf_att _ (List.getElem_mem _))).2.1
  have hcL_nil : (cF.getLastD (0, [])).2 = [] ↔ (cf[M - 1]'(hcfl.symm ▸ s5g_lt_pred_ge3 hbf3)).ops = [] := by
    rw [hcL_eq]; exact (s5ItemToFlat_props_c _ (hcf_att _ (List.getElem_mem _))).2.1
  have hdc_eq : (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 = s5DcapAll bf cf := by
    have h1 : bF.map (·.1 - 2) = bf.map (fun it => it.deg - 2) := by
      have hL : bF.map (·.1 - 2) = (bF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : bf.map (fun it => it.deg - 2) = (bf.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hbFdeg]
    have h2 : cF.map (·.1 - 2) = cf.map (fun it => it.deg - 2) := by
      have hL : cF.map (·.1 - 2) = (cF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : cf.map (fun it => it.deg - 2) = (cf.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hcFdeg]
    rw [h1, h2, ← s5DcapAll_add_one_eq bf cf (by clear * - hbf3; omega) rfl hcfl hbf0 hcf0, Nat.add_sub_cancel]
  have hdc_sym : (((cF.map (·.1 - 2)).zip (bF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 =
      (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 := by
    have h1 : cF.map (·.1 - 2) = cf.map (fun it => it.deg - 2) := by
      have hL : cF.map (·.1 - 2) = (cF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : cf.map (fun it => it.deg - 2) = (cf.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hcFdeg]
    have h2 : bF.map (·.1 - 2) = bf.map (fun it => it.deg - 2) := by
      have hL : bF.map (·.1 - 2) = (bF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : bf.map (fun it => it.deg - 2) = (bf.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hbFdeg]
    rw [hdc_eq, h1, h2, ← s5DcapAll_add_one_eq cf bf (by clear * - hbf3; omega) hcfl rfl hcf0 hbf0,
      s5DcapAll_sym cf bf (by clear * - hbf3; omega) hcfl rfl hcf0 hbf0, Nat.add_sub_cancel]
  have hbF_s1 : (bF.map (·.1)).sum = 2 * bF.length + 1 + srf + c₁ := by rw [hbFdeg, hbF_len]; exact hs1f
  have hbF_s2 : (bF.map (·.1)).sum + b₁ = (cF.map (·.1)).sum + c₁ := by rw [hbFdeg, hcFdeg]; exact hs2f
  have hsum_f_fl : p + q + t = 2 * bF.length + 1 + (bF.map (·.2.length)).sum + (cF.map (·.2.length)).sum + b₁ + c₁ := by
    rw [hbF_len, hbFdf, hcFdf]; exact hsum_ff
  have hbF_u1 : 3 + srf + (bF.map (·.2.length)).sum ≤ bF.length + b₁ := by rw [hbFu1, hbF_len]; exact hub_bf
  have hcF_u1 : 3 + srf + (cF.map (·.2.length)).sum ≤ bF.length + c₁ := by rw [hcFu1, hbF_len]; exact hub_cf
  by_cases hterm : srf ≤ s5DcapAll bf cf ∨ M = 3
  · rw [← hd_eq, ← ha_back, ← hb_flat, ← hc_flat]
    exact hH1 p q t srf b₁ c₁ bF cF (hbF_len.symm ▸ hbf3) hp2 hpq hq3 hqt hb1 hc1 (by rw [hcF_len, hbF_len])
      hok_b hok_c (hbH1.symm ▸ hbf0) (hcH1.symm ▸ hcf0) hbF_s1 hbF_s2 hsum_f_fl
      (hbF_len.symm ▸ hsrcf) (hbF_len.symm ▸ hsrbf)
      (fun ⟨hb3, hc3, hsr3, hb11, hc11⟩ => hna3f ⟨fun it hit => hb3 (s5ItemToFlat it) (List.mem_map_of_mem hit),
        fun it hit => hc3 (s5ItemToFlat it) (List.mem_map_of_mem hit), hbF_len ▸ hsr3, hb11, hc11⟩)
      (fun h0 ⟨h3b, h3c⟩ => by dsimp only at h0; rw [hbFdf, hcFdf] at h0; rw [hbH1] at h3b; rw [hcH1] at h3c; exact hn33f h0 ⟨h3b, h3c⟩)
      (by rw [hdc_eq, hbF_len]; exact hterm)
  · have hM4 : 4 ≤ M := by clear * - hbf3 hterm; omega
    have hover : s5DcapAll bf cf < srf := by clear * - hterm; omega
    have hbF_gap : ∀ r ∈ bF, r.2 ≠ [] → (bF.headD (0, [])).1 ≤ r.1 + (cF.getLastD (0, [])).1 := fun r hr hne => by
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      rw [hbH1, hcL1]; exact hbf_gap x hx (fun h0 => hne ((s5ItemToFlat_props_b x (hbf_att x hx)).2.1.mpr h0))
    have hcF_gap : ∀ r ∈ cF, r.2 ≠ [] → (cF.headD (0, [])).1 ≤ r.1 + (bF.getLastD (0, [])).1 := fun r hr hne => by
      rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
      rw [hcH1, hbL1]; exact hcf_gap x hx (fun h0 => hne ((s5ItemToFlat_props_c x (hcf_att x hx)).2.1.mpr h0))
    have hn2_b : bF.countP (fun z => z.1 == 2 && !z.2.isEmpty) = (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length :=
      f3a_countP_eq_filter (fun it hit => ⟨rfl, (s5ItemToFlat_props_b it (hbf_att it hit)).2.1⟩)
    have hn2_c : cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) = (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length :=
      f3a_countP_eq_filter (fun it hit => ⟨rfl, (s5ItemToFlat_props_c it (hcf_att it hit)).2.1⟩)
    have hone2_fl : bF.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 ∨ cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 := by
      rcases hone2f with hb0 | hc0
      · left; exact (f3a_n2_zero_iff bF).mpr (fun z hz hz2 => by
          rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
          exact (s5ItemToFlat_props_b x (hbf_att x hx)).2.1.mpr (hb0 x hx hz2))
      · right; exact (f3a_n2_zero_iff cF).mpr (fun z hz hz2 => by
          rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
          exact (s5ItemToFlat_props_c x (hcf_att x hx)).2.1.mpr (hc0 x hx hz2))
    have h5_b_fl : 5 ≤ (bF.headD (0, [])).1 → 3 + srf + 2 * bF.countP (fun z => z.1 == 2 && !z.2.isEmpty) ≤ bF.length + b₁ := by
      intro h5; rw [hn2_b, hbF_len]; exact h5_d2bf (hbH1 ▸ h5)
    have h5_c_fl : 5 ≤ (cF.headD (0, [])).1 → 3 + srf + 2 * cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) ≤ bF.length + c₁ := by
      intro h5; rw [hn2_c, hbF_len]; exact h5_d2cf (hcH1 ▸ h5)
    have hbc_fl : 0 < bF.countP (fun z => z.1 == 2 && !z.2.isEmpty) →
        ∀ w ∈ cF, w.2 ≠ [] → (bF.headD (0, [])).1 ≤ w.1 + 1 ∨ (bF.headD (0, [])).1 ≤ (cF.headD (0, [])).1 := by
      intro hpos w hw hwne
      rcases (f3a_n2_pos_iff bF).mp hpos with ⟨z, hz, hz2, hzne⟩
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
      rw [hbH1, hcH1]
      exact hbc_d2gf ⟨x, hx, hz2, fun h0 => hzne ((s5ItemToFlat_props_b x (hbf_att x hx)).2.1.mpr h0)⟩
        y hy (fun h0 => hwne ((s5ItemToFlat_props_c y (hcf_att y hy)).2.1.mpr h0))
    have hcb_fl : 0 < cF.countP (fun z => z.1 == 2 && !z.2.isEmpty) →
        ∀ w ∈ bF, w.2 ≠ [] → (cF.headD (0, [])).1 ≤ w.1 + 1 ∨ (cF.headD (0, [])).1 ≤ (bF.headD (0, [])).1 := by
      intro hpos w hw hwne
      rcases (f3a_n2_pos_iff cF).mp hpos with ⟨z, hz, hz2, hzne⟩
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hw with ⟨y, hy, rfl⟩
      rw [hcH1, hbH1]
      exact hcb_d2gf ⟨x, hx, hz2, fun h0 => hzne ((s5ItemToFlat_props_c x (hcf_att x hx)).2.1.mpr h0)⟩
        y hy (fun h0 => hwne ((s5ItemToFlat_props_b y (hbf_att y hy)).2.1.mpr h0))
    have hb_d2t_fl : ∀ z ∈ bF, z.1 = 2 → z.2 ≠ [] → (bF.headD (0, [])).1 = 2 + (cF.getLastD (0, [])).1 →
        z.2.length ≤ (bF.headD (0, [])).2.length + 1 := fun z hz hz2 hzne heq => by
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have px := s5ItemToFlat_props_b x (hbf_att x hx)
      have p0 := s5ItemToFlat_props_b _ (hbf_att _ (List.getElem_mem (l := bf) (n := 0) (s5g_lt0_ge3 hbf3)))
      rw [hbH_eq, px.2.2.1, p0.2.2.1]
      exact hbf_d2t x hx hz2 (fun h0 => hzne (px.2.1.mpr h0)) (by rw [← hbH1, ← hcL1]; exact heq)
    have hc_d2t_fl : ∀ z ∈ cF, z.1 = 2 → z.2 ≠ [] → (cF.headD (0, [])).1 = 2 + (bF.getLastD (0, [])).1 →
        z.2.length ≤ (cF.headD (0, [])).2.length + 1 := fun z hz hz2 hzne heq => by
      rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      have px := s5ItemToFlat_props_c x (hcf_att x hx)
      have p0 := s5ItemToFlat_props_c _ (hcf_att _ (List.getElem_mem (l := cf) (n := 0) (hcfl.symm ▸ s5g_lt0_ge3 hbf3)))
      rw [hcH_eq, px.2.2.1, p0.2.2.1]
      exact hcf_d2t x hx hz2 (fun h0 => hzne (px.2.1.mpr h0)) (by rw [← hcH1, ← hbL1]; exact heq)
    have hb1_eq : (bF.tail.headD (0, [])).1 = (bf[1]'(s5g_lt1_ge3 hbf3)).deg := by
      rw [f3a_tail_headD_eq_getElem1 bF (0, []) (by rw [hbF_len]; clear * - hM4; omega)]; simp [bF, s5ItemToFlat]
    have hc1_eq : (cF.tail.headD (0, [])).1 = (cf[1]'(hcfl.symm ▸ s5g_lt1_ge3 hbf3)).deg := by
      rw [f3a_tail_headD_eq_getElem1 cF (0, []) (by rw [hcF_len]; clear * - hM4; omega)]; simp [cF, s5ItemToFlat]
    have hexit_fl : (bF.getLastD (0, [])).2 ≠ [] ∨ (cF.getLastD (0, [])).2 ≠ [] ∨
        srf < (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 - 2 ∨
        ((bF.headD (0, [])).1 = 4 ∧ (cF.headD (0, [])).1 = 4 ∧ (bF.getLastD (0, [])).1 = 2 ∧ (cF.getLastD (0, [])).1 = 2) ∨
        (bF.headD (0, [])).1 < (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∨
        ((bF.headD (0, [])).1 = (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∧ (bF.tail.headD (0, [])).1 < (bF.headD (0, [])).1) ∨
        (cF.headD (0, [])).1 < (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∨
        ((cF.headD (0, [])).1 = (bF.getLastD (0, [])).1 + (cF.getLastD (0, [])).1 ∧ (cF.tail.headD (0, [])).1 < (cF.headD (0, [])).1) := by
      rcases hexit with h1 | h2 | h3 | h4 | h5 | ⟨hb4, hc4, hxb2, hyc2⟩ | (h6 | ⟨h7a, h7b⟩) | (h8 | ⟨h9a, h9b⟩)
      · exact absurd h1 (by clear * - hM4; omega)
      · exact absurd h2 (by clear * - hover; omega)
      · exact Or.inl (fun h => h3 (hbL_nil.mp h))
      · exact Or.inr (Or.inl (fun h => h4 (hcL_nil.mp h)))
      · exact Or.inr (Or.inr (Or.inl (by rw [hbL1, hcL1]; exact h5)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hbH1]; exact hb4, by rw [hcH1]; exact hc4, by rw [hbL1]; exact hxb2, by rw [hcL1]; exact hyc2⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hbH1, hbL1, hcL1]; exact h6)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [hbH1, hbL1, hcL1]; exact h7a, by rw [hb1_eq, hbH1]; exact h7b⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hcH1, hbL1, hcL1]; exact h8)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [hcH1, hbL1, hcL1]; exact h9a, by rw [hc1_eq, hcH1]; exact h9b⟩))))))
    exact f3a_dispatch_nonterm hH2 hH3 hH4 bF cF hp2 hpq hq3 hqt hb1 hc1 (hbF_len.symm ▸ hM4) (by rw [hcF_len, hbF_len])
      hok_b hok_c (hbH1.symm ▸ hbf0) (hcH1.symm ▸ hcf0) hbF_gap hcF_gap hbF_s1 hbF_s2 hsum_f_fl
      hbF_u1 hcF_u1 (hdc_eq.symm ▸ hover) hdc_sym hone2_fl h5_b_fl h5_c_fl hbc_fl hcb_fl hb_d2t_fl hc_d2t_fl
      hexit_fl hd_eq ha_back hb_flat hc_flat

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro hH1 hH2 hH3 hH4 d p q t s a b c bL cL _ha hb hc heuler hab hac hp2 hpq hq3 hqt _hs1 ha_eq hdA
    hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4 hbL_pw hbL_ms hcL_pw hcL_ms hcond
  rcases hcond with ⟨hrem0, hover_st, _hM4_st, hm1_st⟩
  rcases f3a_stage1_extract hb hc heuler hab hac ha_eq hdA hbl3 hblc h1b h1c hb_ge3 hc_nu3 hge4
      hbL_pw hbL_ms hcL_pw hcL_ms hrem0 hover_st hm1_st with ⟨o⟩
  exact f3a_dispatch_out hH1 hH2 hH3 hH4 hp2 hpq hq3 hqt ha_eq hdA o

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
