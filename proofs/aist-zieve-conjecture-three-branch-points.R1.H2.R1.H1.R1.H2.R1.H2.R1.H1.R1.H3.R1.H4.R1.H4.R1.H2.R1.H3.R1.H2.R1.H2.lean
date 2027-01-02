import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

-- Proof for aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @pokemonlover1234

/-!
# Universal F3-A Low-Regime Dm <= 2 Fixed-Allocation Core (Leaf H2)

Constructs dummy valid `S5Op` items realizing the fixed-allocation weight profile
and invokes `s5_originA1_Dm2_core` to produce the theta certificate.
-/

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points


private lemma s5_lt0_len2 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 2 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len2 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 2 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt0_len {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 3 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 3 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt0_len4 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 4 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len4 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 4 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt_succ_len {α : Type*} {L : List α} {i M : ℕ} (hl : L.length = M) (hi : i < M - 1) :
    i + 1 < L.length := hl.symm ▸ Nat.add_lt_of_lt_sub hi


private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega



private inductive S5Op
  | partC (y k : ℕ)
  | loop12 (wsub : List S5Op)
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)
  | b2c1 (wsub : List S5Op)

private noncomputable instance instDecEqS5Op : DecidableEq S5Op := Classical.decEq S5Op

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


private structure S5Item where
  deg : ℕ
  ops : List S5Op

private noncomputable instance instDecEqS5Item : DecidableEq S5Item := Classical.decEq S5Item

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


private lemma list_exists_min_by {α : Type*} (L : List α) (hne : L ≠ []) (f : α → ℕ) :
    ∃ j : ℕ, ∃ hj : j < L.length, ∀ k (hk : k < L.length), f (L[j]'hj) ≤ f (L[k]'hk) := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨0, by simp, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact le_rfl
    | cons b bs =>
      rcases ih (by simp) with ⟨j, hj, hmin⟩
      by_cases ha : f a ≤ f ((b :: bs)[j]'hj)
      · refine ⟨0, by simp, fun k hk => ?_⟩
        cases k with
        | zero => exact le_rfl
        | succ k' =>
          have hk' : k' < (b :: bs).length := by simp at hk ⊢; omega
          exact le_trans ha (hmin k' hk')
      · refine ⟨j + 1, by simp at hj ⊢; omega, fun k hk => ?_⟩
        cases k with
        | zero => simp; omega
        | succ k' =>
          have hk' : k' < (b :: bs).length := by simp at hk ⊢; omega
          simpa using hmin k' hk'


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


private def s5InsertBy {α : Type*} (f : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | hd :: tl => if f x ≥ f hd then x :: hd :: tl else hd :: s5InsertBy f x tl


private def s5SortBy {α : Type*} (f : α → ℕ) : List α → List α
  | [] => []
  | x :: rest => s5InsertBy f x (s5SortBy f rest)


private lemma s5InsertBy_props {α : Type*} (f : α → ℕ) (x : α) (L : List α)
    (hpw : List.Pairwise (fun a b => f a ≥ f b) L) :
    ((s5InsertBy f x L : Multiset α) = x ::ₘ (L : Multiset α)) ∧
    List.Pairwise (fun a b => f a ≥ f b) (s5InsertBy f x L) := by
  induction L with
  | nil => simp [s5InsertBy]
  | cons hd tl ih =>
    rcases ih (List.pairwise_cons.mp hpw).2 with ⟨hms, hpw'⟩
    have hhd := (List.pairwise_cons.mp hpw).1
    simp only [s5InsertBy]
    split_ifs with h
    · refine ⟨by simp, List.pairwise_cons.mpr ⟨?_, hpw⟩⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · omega
      · have := hhd z hzt; omega
    · refine ⟨by simp only [← Multiset.cons_coe, hms, Multiset.cons_swap],
        List.pairwise_cons.mpr ⟨?_, hpw'⟩⟩
      intro z hz
      have hm : z ∈ (s5InsertBy f x tl : Multiset α) := Multiset.mem_coe.mpr hz
      rw [hms] at hm
      rcases Multiset.mem_cons.mp hm with rfl | hzt
      · omega
      · exact hhd z (Multiset.mem_coe.mp hzt)


private lemma s5SortBy_props {α : Type*} (f : α → ℕ) (L : List α) :
    ((s5SortBy f L : Multiset α) = (L : Multiset α)) ∧
    List.Pairwise (fun a b => f a ≥ f b) (s5SortBy f L) := by
  induction L with
  | nil => simp [s5SortBy]
  | cons x rest ih =>
    rcases s5InsertBy_props f x (s5SortBy f rest) ih.2 with ⟨hms, hpw⟩
    exact ⟨by simp only [s5SortBy, hms, ih.1, Multiset.cons_coe], hpw⟩


private lemma s5e1_itemsDF_split {M : ℕ} (L : List S5Item) (hL : L.length = M) (hM1 : 1 ≤ M) :
    (L[0]'(by omega)).dF +
    ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (L[u.val + 1]'(by omega)).dF)).sum =
    s5ItemsDF L := by
  rcases List.exists_cons_of_ne_nil (show L ≠ [] by intro h; rw [h] at hL; simp at hL; omega) with ⟨a, tl, rfl⟩
  simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
  congr 1; conv_rhs => rw [← List.ofFn_getElem (xs := tl.map S5Item.dF)]
  congr 1; apply List.ext_getElem (by simp at hL ⊢; omega)
  intro i hi _; simp [List.getElem_cons_succ]


private lemma s5_hall3_tokens_1_clean {hi0 hi1 hi2 F0 F1 F2 D_gt1 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hFsum : F0 + F1 + F2 = D_gt1)
    (hHisum : hi0 + hi1 + hi2 = D_gt1 + (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hF0 : F0 ≤ hi0) (hF1 : F1 ≤ hi1) (hF2 : F2 ≤ hi2)
    (hC0 : hi0 - F0 ≤ W0 + W1 + W3 + u0 + u1 + u3)
    (hC1 : hi1 - F1 ≤ W0 + W1 + u0 + u1 + n0)
    (hC2 : hi2 - F2 ≤ W0 + W3 + u0 + u3 + n0) :
    ∃ n0_1 n0_3 m0 m1 m2 a0 a1 a2 b0 b1 c0 c2 : ℕ,
      n0_1 + n0_3 = n0 ∧
      m0 + m1 + m2 = W0 + W1 + W3 ∧
      W1 ≤ m0 + m1 ∧ W3 ≤ m2 + m0 ∧
      a0 + a1 + a2 = u0 ∧ b0 + b1 = u1 ∧ c0 + c2 = u3 ∧
      F0 + m0 + a0 + b0 + c0 = hi0 ∧
      F1 + n0_1 + m1 + a1 + b1 = hi1 ∧
      F2 + n0_3 + m2 + a2 + c2 = hi2 := by
  have hstepA : ∃ n0_1 n0_3 ta0 ta1 ta2 tb0 tb1 tc0 tc2 : ℕ,
      n0_1 + n0_3 = n0 ∧
      ta0 + ta1 + ta2 = W0 + u0 ∧ tb0 + tb1 = W1 + u1 ∧ tc0 + tc2 = W3 + u3 ∧
      F0 + ta0 + tb0 + tc0 = hi0 ∧
      F1 + n0_1 + ta1 + tb1 = hi1 ∧
      F2 + n0_3 + ta2 + tc2 = hi2 := by
    let r0 := hi0 - F0; let r1 := hi1 - F1; let r2 := hi2 - F2
    let P0 := W0 + u0; let P1 := W1 + u1; let P3 := W3 + u3
    have hn0_ex : ∃ n0_1 n0_3 : ℕ, n0_1 + n0_3 = n0 ∧ n0_1 ≤ r1 ∧ n0_3 ≤ r2 ∧
        r1 - n0_1 ≤ P0 + P1 ∧ r2 - n0_3 ≤ P0 + P3 := by
      refine ⟨max (r1 - (P0 + P1)) (n0 - r2), n0 - max (r1 - (P0 + P1)) (n0 - r2), ?_, ?_, ?_, ?_, ?_⟩ <;>
        (dsimp only [r0, r1, r2, P0, P1, P3]; clear * - hFsum hHisum hF0 hF1 hF2 hC0 hC1 hC2; omega)
    rcases hn0_ex with ⟨n0_1, n0_3, hn0s, hn1r, hn3r, hr1', hr2'⟩
    have hr_sum : r0 + (r1 - n0_1) + (r2 - n0_3) = P0 + P1 + P3 := by
      dsimp only [r0, r1, r2, P0, P1, P3]; clear * - hn0s hn1r hn3r hFsum hHisum hF0 hF1 hF2; omega
    let tb1 := min P1 (r1 - n0_1); let tb0 := P1 - tb1
    let tc2 := min P3 (r2 - n0_3); let tc0 := P3 - tc2
    let ta1 := (r1 - n0_1) - tb1; let ta2 := (r2 - n0_3) - tc2; let ta0 := P0 - ta1 - ta2
    refine ⟨n0_1, n0_3, ta0, ta1, ta2, tb0, tb1, tc0, tc2, hn0s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [ta0, ta1, ta2, tb1, tc2]; clear * - hr_sum hr1' hr2'; omega
    · dsimp only [tb0, tb1]; omega
    · dsimp only [tc0, tc2]; omega
    · dsimp only [ta0, ta1, ta2, tb0, tb1, tc0, tc2, r0]; clear * - hr_sum hr1' hr2' hF0; omega
    · dsimp only [ta1, tb1, r1]; clear * - hn1r hr1' hF1; omega
    · dsimp only [ta2, tc2, r2]; clear * - hn3r hr2' hF2; omega
  rcases hstepA with ⟨n0_1, n0_3, ta0, ta1, ta2, tb0, tb1, tc0, tc2,
    hn0s, hta, htb, htc, hF0e, hF1e, hF2e⟩
  have hsplit3 : ∀ {x0 x1 x2 U W : ℕ}, x0 + x1 + x2 = W + U →
      ∃ a0 a1 a2 w0 w1 w2 : ℕ, a0 + a1 + a2 = U ∧ w0 + w1 + w2 = W ∧
        a0 + w0 = x0 ∧ a1 + w1 = x1 ∧ a2 + w2 = x2 := by
    intro x0 x1 x2 U W h
    have ha0 : ∃ a0 w0 : ℕ, a0 ≤ U ∧ a0 + w0 = x0 ∧ U - a0 ≤ x1 + x2 :=
      ⟨min U x0, x0 - min U x0, by omega, by omega, by omega⟩
    rcases ha0 with ⟨a0, w0, ha0U, h0, hrem⟩
    refine ⟨a0, min (U - a0) x1, (U - a0) - min (U - a0) x1, w0, x1 - min (U - a0) x1,
      x2 - ((U - a0) - min (U - a0) x1), ?_, ?_, h0, ?_, ?_⟩ <;> (clear * - h ha0U h0 hrem; omega)
  have hsplit2 : ∀ {x0 x1 U W : ℕ}, x0 + x1 = W + U →
      ∃ a0 a1 w0 w1 : ℕ, a0 + a1 = U ∧ w0 + w1 = W ∧ a0 + w0 = x0 ∧ a1 + w1 = x1 := by
    intro x0 x1 U W h
    refine ⟨min U x0, U - min U x0, x0 - min U x0, x1 - (U - min U x0), ?_, ?_, ?_, ?_⟩ <;>
      (clear * - h; omega)
  rcases hsplit3 hta with ⟨a0, a1, a2, w0_0, w0_1, w0_2, haU, haW, ha0, ha1, ha2⟩
  rcases hsplit2 htb with ⟨b0, b1, w1_0, w1_1, hbU, hbW, hb0, hb1⟩
  rcases hsplit2 htc with ⟨c0, c2, w3_0, w3_2, hcU, hcW, hc0, hc2⟩
  refine ⟨n0_1, n0_3, w0_0 + w1_0 + w3_0, w0_1 + w1_1, w0_2 + w3_2, a0, a1, a2, b0, b1, c0, c2,
    hn0s, by clear * - haW hbW hcW; omega, by clear * - hbW; omega, by clear * - hcW; omega,
    haU, hbU, hcU, by clear * - hF0e ha0 hb0 hc0; omega,
    by clear * - hF1e ha1 hb1; omega, by clear * - hF2e ha2 hc2; omega⟩


private lemma s5_pullback_ops_placed :
    ∀ (ops : List S5Op) (bag : List (S5Op × Fin 3)),
      (bag.map Prod.fst : Multiset S5Op) = (ops : Multiset S5Op) →
      ∃ placed : List (S5Op × Fin 3),
        placed.map Prod.fst = ops ∧
        (placed : Multiset (S5Op × Fin 3)) = (bag : Multiset (S5Op × Fin 3)) := by
  intro ops
  induction ops with
  | nil =>
    intro bag h
    have hnil : bag = [] := by
      have := congrArg Multiset.card h; simpa using this
    subst hnil; exact ⟨[], rfl, rfl⟩
  | cons op rest ih =>
    intro bag h
    have hmem : op ∈ bag.map Prod.fst := Multiset.mem_coe.mp (by rw [h]; simp)
    rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_fst⟩
    rcases List.append_of_mem hp_mem with ⟨A, B, rfl⟩
    have hms_bag : ((A ++ p :: B : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) =
        p ::ₘ ((A ++ B : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) := by
      simp
    have h' : ((A ++ B).map Prod.fst : Multiset S5Op) = (rest : Multiset S5Op) := by
      have h1 := congrArg (Multiset.map Prod.fst) hms_bag
      simp only [Multiset.map_cons, Multiset.map_coe, hp_fst] at h1
      rw [h1, ← Multiset.cons_coe] at h
      exact (Multiset.cons_inj_right op).mp h
    rcases ih (A ++ B) h' with ⟨pl, hpl_fst, hpl_ms⟩
    refine ⟨p :: pl, by simp [hp_fst, hpl_fst], ?_⟩
    rw [hms_bag, ← Multiset.cons_coe, hpl_ms]


private lemma s5_split_placed_over_lists :
    ∀ (Ls : List (List S5Op)) (bag : List (S5Op × Fin 3)),
      (bag.map Prod.fst : Multiset S5Op) = (Ls.flatten : Multiset S5Op) →
      ∃ (pls : List (List (S5Op × Fin 3))) (_ : pls.length = Ls.length),
        (∀ i (hi : i < Ls.length), (pls[i]'(by omega)).map Prod.fst = Ls[i]'hi) ∧
        (pls.flatten : Multiset (S5Op × Fin 3)) = (bag : Multiset (S5Op × Fin 3)) := by
  intro Ls
  induction Ls with
  | nil =>
    intro bag h
    have hnil : bag = [] := by
      have := congrArg Multiset.card h; simpa using this
    subst hnil; exact ⟨[], rfl, fun _ hi => by simp at hi, rfl⟩
  | cons L rest ih =>
    intro bag h
    have haux : ∀ (A B : List S5Op) (bg : List (S5Op × Fin 3)),
        (bg.map Prod.fst : Multiset S5Op) = ((A ++ B : List S5Op) : Multiset S5Op) →
        ∃ bg1 bg2 : List (S5Op × Fin 3),
          (bg1 : Multiset (S5Op × Fin 3)) + (bg2 : Multiset (S5Op × Fin 3)) = (bg : Multiset (S5Op × Fin 3)) ∧
          (bg1.map Prod.fst : Multiset S5Op) = (A : Multiset S5Op) ∧
          (bg2.map Prod.fst : Multiset S5Op) = (B : Multiset S5Op) := by
      intro A
      induction A with
      | nil => intro B bg hb; exact ⟨[], bg, by simp, rfl, by simpa using hb⟩
      | cons a ar iha =>
        intro B bg hb
        have hmem : a ∈ bg.map Prod.fst := Multiset.mem_coe.mp (by rw [hb]; simp)
        rcases List.mem_map.mp hmem with ⟨p, hp_mem, hp_fst⟩
        rcases List.append_of_mem hp_mem with ⟨X, Y, rfl⟩
        have hms : ((X ++ p :: Y : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) =
            p ::ₘ ((X ++ Y : List (S5Op × Fin 3)) : Multiset (S5Op × Fin 3)) := by
          simp
        have h' : ((X ++ Y).map Prod.fst : Multiset S5Op) = ((ar ++ B : List S5Op) : Multiset S5Op) := by
          have h1 := congrArg (Multiset.map Prod.fst) hms
          simp only [Multiset.map_cons, Multiset.map_coe, hp_fst] at h1
          rw [h1, List.cons_append, ← Multiset.cons_coe] at hb
          exact (Multiset.cons_inj_right a).mp hb
        rcases iha B (X ++ Y) h' with ⟨bg1, bg2, hsum, h1, h2⟩
        refine ⟨p :: bg1, bg2, ?_, ?_, h2⟩
        · rw [hms, ← Multiset.cons_coe, Multiset.cons_add, hsum]
        · simp only [List.map_cons, ← Multiset.cons_coe, hp_fst, h1]
    rcases haux L rest.flatten bag (by simpa [List.flatten_cons] using h) with ⟨bg1, bg2, hbg_sum, hbg1, hbg2⟩
    rcases s5_pullback_ops_placed L bg1 hbg1 with ⟨pl1, hpl1_fst, hpl1_ms⟩
    rcases ih bg2 hbg2 with ⟨pls, hplsl, hpls_get, hpls_ms⟩
    refine ⟨pl1 :: pls, by simp [hplsl], ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simpa using hpl1_fst
      | succ j => exact hpls_get j (by simp at hi; omega)
    · rw [List.flatten_cons, ← Multiset.coe_add, hpl1_ms, hpls_ms, hbg_sum]


private lemma s5_assign_1ops_2 (L : List S5Op) (f0 f1 : Fin 3) (hne : f0 ≠ f1)
    (h1 : ∀ op ∈ L, s5OpDF op = 1) {c0 c1 : ℕ} (hsum : c0 + c1 = L.length) :
    ∃ pl : List (S5Op × Fin 3),
      pl.map Prod.fst = L ∧
      (∀ p ∈ pl, p.2 = f0 ∨ p.2 = f1) ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = f0 then s5OpDF p.1 else 0)).sum = c0 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = f1 then s5OpDF p.1 else 0)).sum = c1 ∧
      (∀ f : Fin 3, f ≠ f0 → f ≠ f1 → (pl.map (fun p : S5Op × Fin 3 => if p.2 = f then s5OpDF p.1 else 0)).sum = 0) := by
  let L0 := L.take c0
  let L1 := L.drop c0
  let pl := L0.map (fun op => (op, f0)) ++ L1.map (fun op => (op, f1))
  have hlen0 : L0.length = c0 := by simp [L0]; omega
  have hlen1 : L1.length = c1 := by simp [L1]; omega
  have hsum_1 : ∀ (K : List S5Op), (∀ op ∈ K, s5OpDF op = 1) → (K.map s5OpDF).sum = K.length := by
    intro K hK; induction K with | nil => simp | cons a r ih =>
      simp [hK a (by simp), ih (fun x hx => hK x (by simp [hx]))]; omega
  have hmap_f : ∀ (K : List S5Op) (t f : Fin 3), (∀ op ∈ K, s5OpDF op = 1) →
      ((K.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then K.length else 0 := by
    intro K t f hK; induction K with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hK a (by simp),
        ih (fun x hx => hK x (by simp [hx]))]; split_ifs <;> omega
  refine ⟨pl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pl, L0, L1, List.map_append, Function.comp_def, List.take_append_drop]
  · intro p hp; simp only [pl, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f0 (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f0 (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hlen0, hne.symm]
  · simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f1 (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f1 (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hlen1, hne]
  · intro f hf0 hf1
    simp only [pl, List.map_append, List.sum_append]
    rw [hmap_f L0 f0 f (fun op hop => h1 op (List.mem_of_mem_take hop)),
        hmap_f L1 f1 f (fun op hop => h1 op (List.mem_of_mem_drop hop))]
    simp [hf0.symm, hf1.symm]


private lemma s5_assign_1ops_3 (L : List S5Op)
    (h1 : ∀ op ∈ L, s5OpDF op = 1) {c0 c1 c2 : ℕ} (hsum : c0 + c1 + c2 = L.length) :
    ∃ pl : List (S5Op × Fin 3),
      pl.map Prod.fst = L ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 0 then s5OpDF p.1 else 0)).sum = c0 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 1 then s5OpDF p.1 else 0)).sum = c1 ∧
      (pl.map (fun p : S5Op × Fin 3 => if p.2 = 2 then s5OpDF p.1 else 0)).sum = c2 := by
  let L0 := L.take c0
  let L12 := L.drop c0
  rcases s5_assign_1ops_2 L12 1 2 (by decide) (fun op hop => h1 op (List.mem_of_mem_drop hop))
      (c0 := c1) (c1 := c2) (by simp [L12]; omega) with ⟨pl12, hfst12, _, h1s, h2s, h0s⟩
  have hmap_f : ∀ (K : List S5Op) (t f : Fin 3), (∀ op ∈ K, s5OpDF op = 1) →
      ((K.map (fun op => (op, t))).map (fun p => if p.2 = f then s5OpDF p.1 else 0)).sum =
      if t = f then K.length else 0 := by
    intro K t f hK; induction K with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hK a (by simp),
        ih (fun x hx => hK x (by simp [hx]))]; split_ifs <;> omega
  refine ⟨L0.map (fun op => (op, (0 : Fin 3))) ++ pl12, ?_, ?_, ?_, ?_⟩
  · simp [List.map_append, Function.comp_def, hfst12, L0, L12, List.take_append_drop]
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 0 (fun op hop => h1 op (List.mem_of_mem_take hop)), h0s 0 (by decide) (by decide)]
    simp [L0]; omega
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 1 (fun op hop => h1 op (List.mem_of_mem_take hop)), h1s]; simp
  · simp only [List.map_append, List.sum_append]
    rw [hmap_f L0 0 2 (fun op hop => h1 op (List.mem_of_mem_take hop)), h2s]; simp


private def s5TwoBinRun {α : Type*} (cost : α → ℕ) (cap1_len cap1_sum cap3_len cap3_sum : ℕ)
    (choose1 : List α → List α → α → Bool) :
    List α → List α → List α → Option (List α × List α)
  | [], P1, P3 => some (P1, P3)
  | u :: rest, P1, P3 =>
    let can1 := P1.length + 1 ≤ cap1_len ∧ (P1.map cost).sum + cost u ≤ cap1_sum
    let can3 := P3.length + 1 ≤ cap3_len ∧ (P3.map cost).sum + cost u ≤ cap3_sum
    if can1 ∧ can3 then
      if choose1 P1 P3 u then s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest (u :: P1) P3
      else s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest P1 (u :: P3)
    else if can1 then
      s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest (u :: P1) P3
    else if can3 then
      s5TwoBinRun cost cap1_len cap1_sum cap3_len cap3_sum choose1 rest P1 (u :: P3)
    else none


private lemma s5TwoBinRun_sound {α : Type*} (cost : α → ℕ) (l1 s1 l3 s3 : ℕ)
    (choose1 : List α → List α → α → Bool) :
    ∀ (L P1 P3 : List α),
      P1.length ≤ l1 → (P1.map cost).sum ≤ s1 →
      P3.length ≤ l3 → (P3.map cost).sum ≤ s3 →
      (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 L P1 P3 = some (P1', P3') →
        (P1' : Multiset α) + (P3' : Multiset α) = (L : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
        P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧
        P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
      (s5TwoBinRun cost l1 s1 l3 s3 choose1 L P1 P3 = none →
        ∃ (v : α) (pref suf Q1 Q3 : List α),
          L = pref ++ v :: suf ∧
          (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧
          Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
          ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
          ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
  intro L
  induction L with
  | nil =>
    intro P1 P3 hl1 hs1 hl3 hs3
    constructor
    · intro P1' P3' h; simp only [s5TwoBinRun, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨by simp, hl1, hs1, hl3, hs3⟩
    · intro h; simp [s5TwoBinRun] at h
  | cons u rest ih =>
    intro P1 P3 hl1 hs1 hl3 hs3
    have hstep1 : ∀ (h1 : P1.length + 1 ≤ l1 ∧ (P1.map cost).sum + cost u ≤ s1),
        (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 rest (u :: P1) P3 = some (P1', P3') →
          (P1' : Multiset α) + (P3' : Multiset α) =
            ((u :: rest : List α) : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧ P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
        (s5TwoBinRun cost l1 s1 l3 s3 choose1 rest (u :: P1) P3 = none →
          ∃ (v : α) (pref suf Q1 Q3 : List α),
            u :: rest = pref ++ v :: suf ∧
            (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
            Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧ Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
      intro h1
      have hih := ih (u :: P1) P3 (by simp; omega) (by simp; omega) hl3 hs3
      refine ⟨fun P1' P3' hs => ?_, fun hn => ?_⟩
      · rcases hih.1 P1' P3' hs with ⟨hms, a, b, c, d⟩
        refine ⟨?_, a, b, c, d⟩; rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · rcases hih.2 hn with ⟨v, pref, suf, Q1, Q3, hsp, hms, a, b, c, d, e, f⟩
        refine ⟨v, u :: pref, suf, Q1, Q3, by simp [hsp], ?_, a, b, c, d, e, f⟩
        rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    have hstep3 : ∀ (h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3),
        (∀ P1' P3', s5TwoBinRun cost l1 s1 l3 s3 choose1 rest P1 (u :: P3) = some (P1', P3') →
          (P1' : Multiset α) + (P3' : Multiset α) =
            ((u :: rest : List α) : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
          P1'.length ≤ l1 ∧ (P1'.map cost).sum ≤ s1 ∧ P3'.length ≤ l3 ∧ (P3'.map cost).sum ≤ s3) ∧
        (s5TwoBinRun cost l1 s1 l3 s3 choose1 rest P1 (u :: P3) = none →
          ∃ (v : α) (pref suf Q1 Q3 : List α),
            u :: rest = pref ++ v :: suf ∧
            (Q1 : Multiset α) + (Q3 : Multiset α) = (pref : Multiset α) + (P1 : Multiset α) + (P3 : Multiset α) ∧
            Q1.length ≤ l1 ∧ (Q1.map cost).sum ≤ s1 ∧ Q3.length ≤ l3 ∧ (Q3.map cost).sum ≤ s3 ∧
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost v ≤ s1) ∧
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost v ≤ s3)) := by
      intro h3
      have hih := ih P1 (u :: P3) hl1 hs1 (by simp; omega) (by simp; omega)
      refine ⟨fun P1' P3' hs => ?_, fun hn => ?_⟩
      · rcases hih.1 P1' P3' hs with ⟨hms, a, b, c, d⟩
        refine ⟨?_, a, b, c, d⟩; rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
      · rcases hih.2 hn with ⟨v, pref, suf, Q1, Q3, hsp, hms, a, b, c, d, e, f⟩
        refine ⟨v, u :: pref, suf, Q1, Q3, by simp [hsp], ?_, a, b, c, d, e, f⟩
        rw [hms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    simp only [s5TwoBinRun]
    by_cases h1 : P1.length + 1 ≤ l1 ∧ (P1.map cost).sum + cost u ≤ s1
    · by_cases h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, and_self, ↓reduceIte]
        by_cases hc : choose1 P1 P3 u = true
        · simp only [hc, ↓reduceIte]; exact hstep1 h1
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hstep3 h3
      · simp only [h1, h3, and_false, ↓reduceIte]; exact hstep1 h1
    · by_cases h3 : P3.length + 1 ≤ l3 ∧ (P3.map cost).sum + cost u ≤ s3
      · simp only [h1, h3, false_and, ↓reduceIte]; exact hstep3 h3
      · simp only [h1, h3, and_self, ↓reduceIte]
        exact ⟨fun _ _ h => by simp at h, fun _ => ⟨u, [], rest, P1, P3, rfl, by simp, hl1, hs1, hl3, hs3, h1, h3⟩⟩


private lemma s5_2bin_greedy {M p q t C0 O0 u0 W0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1)))
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_leB : ∀ u ∈ nt, cost u ≤ C0 + q - 1)
    (hnt_len : nt.length + n0 = M - 1)
    (hnt_sum : (nt.map cost).sum + n0 + (O0 + u0 + W0) = (p - 1) + (q - 1) + C0)
    (choose1 : List (Fin (M - 1)) → List (Fin (M - 1)) → Fin (M - 1) → Bool) :
    (∃ P1 P3 : List (Fin (M - 1)),
      (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1.length ≤ p - 1 ∧ (P1.map cost).sum ≤ C0 + p - 1 ∧
      P3.length ≤ q - 1 ∧ (P3.map cost).sum ≤ C0 + q - 1 ∧
      s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] [] = some (P1, P3)) ∨
    (M = 4 ∧ p = q ∧ q = t ∧ O0 + u0 + W0 = 0 ∧ n0 = 0 ∧ ∀ u ∈ nt, cost u = t - 2) := by
  have hC0_1 : 1 ≤ C0 := by clear * - hMt1 hC0; omega
  have hsound := s5TwoBinRun_sound cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] []
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  cases hrun : s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) choose1 nt [] [] with
  | some res =>
    rcases res with ⟨P1, P3⟩
    rcases hsound.1 P1 P3 hrun with ⟨hms, hl1, hs1, hl3, hs3⟩
    exact Or.inl ⟨P1, P3, by simpa using hms, hl1, hs1, hl3, hs3, rfl⟩
  | none =>
    rcases hsound.2 hrun with ⟨v, pref, suf, Q1, Q3, hsp, hms, hl1, hs1, hl3, hs3, hno1, hno3⟩
    simp only [Multiset.coe_nil, add_zero] at hms
    have hv_in : v ∈ nt := by rw [hsp]; simp
    have hcv2 : 2 ≤ cost v := hnt_ge2 v hv_in
    have hcvB : cost v ≤ C0 + q - 1 := hnt_leB v hv_in
    have hpref_ge : ∀ x ∈ pref, cost v ≤ cost x := fun x hx => by
      rw [hsp] at hnt_pw
      exact (List.pairwise_append.mp hnt_pw).2.2 x hx v (by simp)
    have hQ1_ge : ∀ x ∈ Q1, cost v ≤ cost x := fun x hx =>
      hpref_ge x (Multiset.mem_coe.mp (by rw [← hms]; simp [hx]))
    have hQ3_ge : ∀ x ∈ Q3, cost v ≤ cost x := fun x hx =>
      hpref_ge x (Multiset.mem_coe.mp (by rw [← hms]; simp [hx]))
    have hQ1_lb : Q1.length * cost v ≤ (Q1.map cost).sum := by
      simpa using list_length_mul_le_sum (L := Q1.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ1_ge x hx)
    have hQ3_lb : Q3.length * cost v ≤ (Q3.map cost).sum := by
      simpa using list_length_mul_le_sum (L := Q3.map cost) (a := cost v) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hQ3_ge x hx)
    have hsuf_lb : suf.length * 2 ≤ (suf.map cost).sum := by
      simpa using list_length_mul_le_sum (L := suf.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩; exact hnt_ge2 x (by rw [hsp]; simp [hx]))
    have hQ_len : Q1.length + Q3.length = pref.length := by
      have := congrArg Multiset.card hms; simpa using this
    have hQ_sum : (Q1.map cost).sum + (Q3.map cost).sum = (pref.map cost).sum := by
      have := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hms
      simpa [Multiset.map_add, Multiset.sum_add] using this
    have hnt_sp_len : pref.length + 1 + suf.length = nt.length := by
      have := congrArg List.length hsp; simp at this; omega
    have hnt_sp_sum : (pref.map cost).sum + cost v + (suf.map cost).sum = (nt.map cost).sum := by
      rw [hsp]; simp [List.map_append, List.sum_append]; omega
    have hfail1 : Q1.length = p - 1 ∨ C0 + p - 1 < (Q1.map cost).sum + cost v := by
      clear * - hl1 hno1; omega
    have hfail3 : Q3.length = q - 1 ∨ C0 + q - 1 < (Q3.map cost).sum + cost v := by
      clear * - hl3 hno3; omega
    rcases hfail1 with hlen1 | hsum1'
    · rcases hfail3 with hlen3 | hsum3'
      · exfalso; clear * - hlen1 hlen3 hQ_len hnt_sp_len hnt_len hMpq hM3; omega
      · exfalso; rw [hlen1] at hQ1_lb
        have : 2 * (p - 1) ≤ (p - 1) * cost v := by nlinarith only [hcv2, hp2]
        clear * - this hQ1_lb hsum3' hQ_sum hnt_sp_sum hnt_sum hp2 hC0_1; omega
    · rcases hfail3 with hlen3 | hsum3'
      · exfalso; rw [hlen3] at hQ3_lb
        have : 2 * (q - 1) ≤ (q - 1) * cost v := by nlinarith only [hcv2, hq3]
        clear * - this hQ3_lb hsum1' hQ_sum hnt_sp_sum hnt_sum hq3 hC0_1; omega
      · let k := pref.length
        have hk_ge1 : 1 ≤ k := by
          by_contra hk0
          have hkz : k = 0 := by omega
          have hQ3_nil : Q3 = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hQ3_nil] at hsum3'; simp at hsum3'; clear * - hsum3' hcvB; omega
        by_cases hk1 : k = 1
        · exfalso
          have hcv_gtA : C0 + p - 1 < cost v := by
            by_cases hq10 : Q1.length = 0
            · have hQ1_nil : Q1 = [] := List.eq_nil_of_length_eq_zero hq10
              rw [hQ1_nil] at hsum1'; simpa using hsum1'
            · have hq30 : Q3.length = 0 := by omega
              have hQ3_nil : Q3 = [] := List.eq_nil_of_length_eq_zero hq30
              rw [hQ3_nil] at hsum3'; simp at hsum3'; omega
          have hpref_lb : cost v ≤ (pref.map cost).sum := by
            have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
              rw [Nat.add_mul, ← hQ_sum]; omega
            rw [hQ_len] at this; change k * cost v ≤ _ at this; rw [hk1, one_mul] at this; exact this
          clear * - hcv_gtA hpref_lb hsuf_lb hnt_sp_len hnt_sp_sum hnt_len hnt_sum hC0 hqt hp2 hM3 hk1; omega
        · by_cases hk2 : k = 2
          · right
            have hpref_lb : 2 * cost v ≤ (pref.map cost).sum := by
              have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
                rw [Nat.add_mul, ← hQ_sum]; omega
              rw [hQ_len] at this; change k * cost v ≤ _ at this; rw [hk2] at this; exact this
            have hcv_lb : C0 + (O0 + u0 + W0) + n0 + (suf.map cost).sum + 2 ≤ cost v := by
              clear * - hsum1' hsum3' hQ_sum hnt_sp_sum hnt_sum hC0_1 hp2 hq3; omega
            have hM_eq : M = 4 ∧ p = q ∧ q = t ∧ O0 + u0 + W0 = 0 ∧ n0 = 0 ∧
                suf.length = 0 ∧ cost v = t - 2 ∧ (pref.map cost).sum = 2 * (t - 2) := by
              clear * - hpref_lb hcv_lb hsuf_lb hnt_sp_len hnt_sp_sum hnt_len hnt_sum hC0 hpq hqt hM3 hMt1 hk2
              omega
            rcases hM_eq with ⟨hM4, hpq_eq, hqt_eq, h0z, hn0z, hsuf0, hcv_t2, hpref_eq⟩
            have hsuf_nil : suf = [] := List.eq_nil_of_length_eq_zero hsuf0
            refine ⟨hM4, hpq_eq, hqt_eq, h0z, hn0z, fun u hu => ?_⟩
            rw [hsp, hsuf_nil] at hu
            rcases List.mem_append.mp hu with hup | huv
            · have hge : cost v ≤ cost u := hpref_ge u hup
              have hpref2 : pref.length = 2 := hk2
              rcases List.length_eq_two.mp hpref2 with ⟨a, b, rfl⟩
              have ha := hpref_ge a (by simp); have hb := hpref_ge b (by simp)
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hpref_eq
              rcases List.mem_cons.mp hup with rfl | hmem_b
              · clear * - ha hb hpref_eq hcv_t2; omega
              · simp at hmem_b; subst hmem_b; clear * - ha hb hpref_eq hcv_t2; omega
            · simp at huv; subst huv; exact hcv_t2
          · exfalso
            have hk3 : 3 ≤ k := by omega
            have hpref_lb : k * cost v ≤ (pref.map cost).sum := by
              have : (Q1.length + Q3.length) * cost v ≤ (pref.map cost).sum := by
                rw [Nat.add_mul, ← hQ_sum]; omega
              rw [hQ_len] at this; exact this
            have hcv_lb : C0 + 2 + suf.length + n0 ≤ cost v := by
              clear * - hsum1' hsum3' hQ_sum hnt_sp_sum hnt_sum hsuf_lb hC0_1 hp2 hq3; omega
            have hbound : (k + 1) * (C0 + 2 + suf.length + n0) + suf.length + n0 ≤
                2 * (M + C0 - 1) + C0 := by
              have h1 : (k + 1) * cost v ≤ (pref.map cost).sum + cost v := by
                rw [Nat.add_mul, one_mul]; omega
              have h2 : (k + 1) * (C0 + 2 + suf.length + n0) ≤ (k + 1) * cost v :=
                Nat.mul_le_mul_left _ hcv_lb
              clear * - h1 h2 hsuf_lb hnt_sp_sum hnt_sum hpq hqt hC0 hM3; omega
            have hbound' : (k + 1) * (C0 + 2 + suf.length + n0) + suf.length + n0 + 2 ≤
                2 * M + 3 * C0 := by clear * - hbound hM3 hC0_1; omega
            have hM_k : M = k + 2 + suf.length + n0 := by
              clear * - hnt_sp_len hnt_len hM3; omega
            nlinarith only [hbound', hM_k, hk3, hC0_1]


private lemma s5_op_df_ge1 (side : Bool) (it : S5Item) (hv : it.valid side) :
    ∀ op ∈ it.ops, 1 ≤ s5OpDF op := by
  intro op hop
  have hopv := ((s5e1_s5OpsValid_iff side it.ops).mp hv.2 op hop).2
  cases op with
  | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
  | loop12 _ => simp [s5OpDF]; omega
  | pairW _ _ _ _ => simp [s5OpDF]; omega
  | attachC _ _ => simp [s5OpDF]
  | pairC _ _ _ _ => simp [s5OpDF]; omega
  | attachW _ _ => simp [s5OpDF]
  | b2c1 _ => simp [s5OpDF]; omega


private lemma s5_ops_split_2_1 (L : List S5Op) (hL : ∀ op ∈ L, 1 ≤ s5OpDF op) :
    ((L.filter (fun op => decide (2 ≤ s5OpDF op)) : Multiset S5Op) +
      (L.filter (fun op => decide (s5OpDF op = 1)) : Multiset S5Op) = (L : Multiset S5Op)) ∧
    ((L.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
      (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := by
  induction L with
  | nil => simp [s5OpsDF]
  | cons op r ih =>
    have hp := hL op (by simp); rcases ih (fun x hx => hL x (by simp [hx])) with ⟨hms, hsum⟩
    by_cases h1 : s5OpDF op = 1
    · refine ⟨by simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, ← Multiset.cons_coe, Multiset.add_cons, hms],
        by simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
          Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega⟩
    · have h2 : 2 ≤ s5OpDF op := by omega
      refine ⟨by simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, ← Multiset.cons_coe, Multiset.cons_add, hms],
        by simp only [List.filter_cons, h1, h2, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.sum_cons, s5OpsDF]; omega⟩


private lemma s5_ops_split_le2 (L : List S5Op) (hL : ∀ op ∈ L, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) :
    (∀ op ∈ L.filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2) ∧
    2 * (L.filter (fun op => decide (2 ≤ s5OpDF op))).length +
      (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := by
  refine ⟨fun op hop => by have h1 := List.mem_filter.mp hop; have h2 := hL op h1.1; simp at h1; omega, ?_⟩
  induction L with
  | nil => simp [s5OpsDF]
  | cons a r ih =>
    have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
    by_cases h1 : s5OpDF a = 1
    · simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega
    · have h2 : s5OpDF a = 2 := by omega
      simp only [List.filter_cons, h2, le_refl, decide_true, show ¬ (2 = 1) by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega


private lemma s5_box_l1_split_ops {M : ℕ} (hM3 : 3 ≤ M) (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧
      (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [])
    (bag0 bag1 bag3 : List (S5Op × Fin 3))
    (hbag0 : (bag0.map Prod.fst : Multiset S5Op) = ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops : Multiset S5Op))
    (hbag1 : (bag1.map Prod.fst : Multiset S5Op) =
      ((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag3 : (bag3.map Prod.fst : Multiset S5Op) =
      ((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag1_fac : ∀ p ∈ bag1, p.2 = 0 ∨ p.2 = 1) (hbag3_fac : ∀ p ∈ bag3, p.2 = 0 ∨ p.2 = 2) :
    ∃ (wOps0 cOps0 : List (S5Op × Fin 3)) (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3)),
      wOps0.map Prod.fst = (b_cur[0]'(s5_lt0_len hblen hM3)).ops ∧
      cOps0.map Prod.fst = (c_in[0]'(s5_lt0_len hclen hM3)).ops ∧
      (∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops) ∧
      (∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) ∧
      (∀ u ∈ P1_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 1)) ∧
      (∀ u ∈ P3_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 2) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 2)) ∧
      (∀ u ∈ cl, wOpsI u = [] ∧ cOpsI u = []) ∧
      (∀ f : Fin 3, (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum =
        (bag0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) ∧
      (∀ f : Fin 3,
        (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) +
        (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
        (bag1.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (bag3.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) := by
  rcases s5_split_placed_over_lists [(b_cur[0]'(s5_lt0_len hblen hM3)).ops, (c_in[0]'(s5_lt0_len hclen hM3)).ops] bag0
      (by simpa using hbag0) with ⟨pls0, hpls0_len, hpls0_get, hpls0_ms⟩
  let wOps0 := pls0[0]'(by simp [hpls0_len]); let cOps0 := pls0[1]'(by simp [hpls0_len])
  let L1_pairs := (P1_nt.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
  let L3_pairs := (P3_nt.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
  have hL1_flat : L1_pairs.flatten = (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]
  have hL3_flat : L3_pairs.flatten = (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]
  have hL1_len : L1_pairs.length = 2 * P1_nt.length := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL3_len : L3_pairs.length = 2 * P3_nt.length := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL_get_gen : ∀ (L : List (Fin (M - 1))) (j : ℕ) (hj : j < L.length),
      let K := (L.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
      ∀ (h1 : 2 * j < K.length) (h2 : 2 * j + 1 < K.length),
        K[2 * j]'h1 = (b_cur[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hblen; omega)).ops ∧
        K[2 * j + 1]'h2 = (c_in[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hclen; omega)).ops := by
    intro L; induction L with
    | nil => intro _ hj; simp at hj
    | cons a r ih =>
      intro j hj K h1 h2; cases j with
      | zero => simp [K]
      | succ j' =>
        have hj' : j' < r.length := by simp at hj; omega
        have hK : K = (b_cur[a.val + 1]'(s5_lt_succ_len hblen a.isLt)).ops :: (c_in[a.val + 1]'(s5_lt_succ_len hclen a.isLt)).ops ::
            (r.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten := by simp [K]
        have := ih j' hj' (by rw [hK, List.length_cons, List.length_cons] at h1; omega)
          (by rw [hK, List.length_cons, List.length_cons] at h2; omega)
        simpa [hK, show 2 * (j' + 1) = (2 * j') + 2 by omega, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega] using this
  rcases s5_split_placed_over_lists L1_pairs bag1 (by rw [hL1_flat]; exact hbag1) with ⟨pls1, hpls1_len, hpls1_get, hpls1_ms⟩
  rcases s5_split_placed_over_lists L3_pairs bag3 (by rw [hL3_flat]; exact hbag3) with ⟨pls3, hpls3_len, hpls3_get, hpls3_ms⟩
  have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
    (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
  have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hdisj13 : ∀ u ∈ P1_nt, u ∉ P3_nt := fun u h1 h3 => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 u h1 u h3 rfl
  have hdisj1c : ∀ u ∈ P1_nt, u ∉ cl := fun u h1 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h1]) u hc rfl
  have hdisj3c : ∀ u ∈ P3_nt, u ∉ cl := fun u h3 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h3]) u hc rfl
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h1; clear * - this hpls1_len hL1_len; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h3; clear * - this hpls3_len hL3_len; omega)
    else []
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h1; clear * - this hpls1_len hL1_len; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h3; clear * - this hpls3_len hL3_len; omega)
    else []
  have hmem_all : ∀ u : Fin (M - 1), u ∈ P1_nt ∨ u ∈ P3_nt ∨ u ∈ cl := fun u => by
    have hm : u ∈ ((P1_nt ++ P3_nt ++ cl : List _) : Multiset _) := by
      rw [← Multiset.coe_add, ← Multiset.coe_add, hpart]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [List.mem_append, or_assoc] using Multiset.mem_coe.mp hm
  refine ⟨wOps0, cOps0, wOpsI, cOpsI, hpls0_get 0 (by simp), hpls0_get 1 (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only [wOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u) (by clear * - hidx hL1_len; omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; clear * - hidx hL1_len; omega)
          (by change 2 * _ + 1 < L1_pairs.length; clear * - hidx hL1_len; omega)).1]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u) (by clear * - hidx hL3_len; omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; clear * - hidx hL3_len; omega)
            (by change 2 * _ + 1 < L3_pairs.length; clear * - hidx hL3_len; omega)).1]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        have huc : u ∈ cl := (hmem_all u).resolve_left h1 |>.resolve_left h3
        simp [(hcl_ops_nil u huc).1]
  · intro u; dsimp only [cOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u + 1) (by clear * - hidx hL1_len; omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; clear * - hidx hL1_len; omega)
          (by change 2 * _ + 1 < L1_pairs.length; clear * - hidx hL1_len; omega)).2]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u + 1) (by clear * - hidx hL3_len; omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; clear * - hidx hL3_len; omega)
            (by change 2 * _ + 1 < L3_pairs.length; clear * - hidx hL3_len; omega)).2]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        have huc : u ∈ cl := (hmem_all u).resolve_left h1 |>.resolve_left h3
        simp [(hcl_ops_nil u huc).2]
  · intro u h1
    have hidx := List.idxOf_lt_length_of_mem h1
    have hm1 : ∀ p ∈ pls1[2 * P1_nt.idxOf u]'(by clear * - hidx hpls1_len hL1_len; omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls1[2 * P1_nt.idxOf u + 1]'(by clear * - hidx hpls1_len hL1_len; omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm2 p hp)⟩
  · intro u h3
    have hn1 : u ∉ P1_nt := fun h => hdisj13 u h h3
    have hidx := List.idxOf_lt_length_of_mem h3
    have hm1 : ∀ p ∈ pls3[2 * P3_nt.idxOf u]'(by clear * - hidx hpls3_len hL3_len; omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls3[2 * P3_nt.idxOf u + 1]'(by clear * - hidx hpls3_len hL3_len; omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm2 p hp)⟩
  · intro u huc
    have h1 : u ∉ P1_nt := fun h => hdisj1c u h huc
    have h3 : u ∉ P3_nt := fun h => hdisj3c u h huc
    simp [wOpsI, cOpsI, h1, h3]
  · intro f
    have hms0 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls0_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms0
    rcases List.length_eq_two.mp hpls0_len with ⟨A0, B0, hAB⟩
    have hfl : pls0.flatten = A0 ++ B0 := by simp [hAB]
    rw [hfl, List.map_append, List.sum_append] at hms0; simpa [wOps0, cOps0, hAB] using hms0
  · intro f
    let g : Fin (M - 1) → ℕ := fun u =>
      ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
      ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
    rw [← Finset.sum_add_distrib]
    have hfr : (∑ u : Fin (M - 1), g u) = ((List.finRange (M - 1)).map g).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfr]
    have hp_g := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map g).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_g
    rw [← hp_g]
    have hcl_g : (cl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have h1 : u ∉ P1_nt := fun h => hdisj1c u h hu
      have h3 : u ∉ P3_nt := fun h => hdisj3c u h hu
      simp [g, wOpsI, cOpsI, h1, h3])
    have hflat_g : ∀ (L : List (Fin (M - 1))) (pls : List (List (S5Op × Fin 3)))
        (hnd : L.Nodup) (hlp : pls.length = 2 * L.length)
        (hget : ∀ u (hu : u ∈ L), g u = ((pls[2 * L.idxOf u]'(by have := List.idxOf_lt_length_of_mem hu; clear * - this hlp; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
            ((pls[2 * L.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem hu; clear * - this hlp; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum),
        (L.map g).sum = (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum := by
      intro L pls hnd hlp hget
      let phi : List (S5Op × Fin 3) → ℕ := fun K => (K.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
      have hfl : (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum = (pls.map phi).sum := by
        clear * - ; induction pls with | nil => simp [phi] | cons a r ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]; rfl
      rw [hfl]
      have hL_of : (L.map g).sum = ∑ i : Fin L.length, (phi (pls[2 * i.val]'(by clear * - hlp; omega)) + phi (pls[2 * i.val + 1]'(by clear * - hlp; omega))) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]
        have hm : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
        have hidx : L.idxOf (L[i]'(by simpa using hi)) = i := List.Nodup.idxOf_getElem hnd i (by simpa using hi)
        simpa [hidx, phi] using hget _ hm
      rw [hL_of]
      have h2sum : ∀ (n : ℕ) (K : List ℕ) (hK : K.length = 2 * n),
          (∑ i : Fin n, (K[2 * i.val]'(by clear * - hK; omega) + K[2 * i.val + 1]'(by clear * - hK; omega))) = K.sum := by
        intro n; induction n with
        | zero => intro K hK; have := List.eq_nil_of_length_eq_zero hK; subst this; simp
        | succ n ihn =>
          intro K hK
          cases K with
          | nil => simp at hK
          | cons a r1 => cases r1 with
            | nil => simp at hK; omega
            | cons b r2 =>
              rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
              have hr2 := ihn r2 (by simp at hK; omega)
              have hcongr : (∑ i : Fin n, ((a :: b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega) +
                  (b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega))) =
                  ∑ i : Fin n, (r2[2 * i.val]'(by simp at hK; omega) + r2[2 * i.val + 1]'(by simp at hK; omega)) :=
                Finset.sum_congr rfl (fun i _ => by
                  simp only [show 2 * (i.val + 1) = (2 * i.val) + 2 by omega, List.getElem_cons_succ])
              rw [hcongr, hr2]; omega
      simpa using h2sum L.length (pls.map phi) (by simp [hlp])
    have hP1_g := hflat_g P1_nt pls1 hnd1 (by clear * - hpls1_len hL1_len; omega) (fun u hu => by simp [g, wOpsI, cOpsI, hu])
    have hP3_g := hflat_g P3_nt pls3 hnd3 (by clear * - hpls3_len hL3_len; omega) (fun u hu => by
      have hn1 : u ∉ P1_nt := fun h => hdisj13 u h hu
      simp [g, wOpsI, cOpsI, hn1, hu])
    have hms1 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls1_ms
    have hms3 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls3_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms1 hms3
    rw [hcl_g, add_zero, hP1_g, hP3_g, hms1, hms3]


private lemma s5_place_2ops_exact (ops0 ops1 ops3 : List S5Op)
    (h0 : ∀ op ∈ ops0, s5OpDF op = 2) (h1 : ∀ op ∈ ops1, s5OpDF op = 2)
    (h3 : ∀ op ∈ ops3, s5OpDF op = 2)
    {lo0 hi0 lo1 hi1 lo2 hi2 : ℕ}
    (hL0 : (lo0 + 1) / 2 ≤ hi0 / 2)
    (hL1 : (lo1 + 1) / 2 ≤ min (hi1 / 2) (ops0.length + ops1.length))
    (hL2 : (lo2 + 1) / 2 ≤ min (hi2 / 2) (ops0.length + ops3.length))
    (hlo : (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ ops0.length + ops1.length + ops3.length)
    (hhi : ops0.length + ops1.length + ops3.length ≤
      hi0 / 2 + min (hi1 / 2) (ops0.length + ops1.length) + min (hi2 / 2) (ops0.length + ops3.length)) :
    ∃ pl0 pl1 pl3 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧ pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) ∧ (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) ∧
      let F0 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
      let F1 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
      let F2 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
      lo0 ≤ F0 ∧ F0 ≤ hi0 ∧ lo1 ≤ F1 ∧ F1 ≤ hi1 ∧ lo2 ≤ F2 ∧ F2 ≤ hi2 := by
  let k0 := ops0.length; let k1 := ops1.length; let k3 := ops3.length
  let K := k0 + k1 + k3
  let L0 := (lo0 + 1) / 2; let U0 := hi0 / 2
  let L1 := (lo1 + 1) / 2; let U1 := min (hi1 / 2) (k0 + k1)
  let L2 := (lo2 + 1) / 2; let U2 := min (hi2 / 2) (k0 + k3)
  let n0 := min U0 (K - L1 - L2)
  let n1 := min U1 (K - n0 - L2)
  let n2 := K - n0 - n1
  have hn : L0 ≤ n0 ∧ n0 ≤ U0 ∧ L1 ≤ n1 ∧ n1 ≤ U1 ∧ L2 ≤ n2 ∧ n2 ≤ U2 ∧ n0 + n1 + n2 = K := by
    dsimp only [n0, n1, n2, L0, U0, L1, U1, L2, U2, K, k0, k1, k3] at *
    clear * - hL0 hL1 hL2 hlo hhi; omega
  let a1 := min k1 n1
  let a3 := min k3 n2
  let b1 := n1 - a1
  let b2 := n2 - a3
  have hab : a1 ≤ k1 ∧ a3 ≤ k3 ∧ b1 + b2 ≤ k0 ∧
      (k0 - (b1 + b2)) + (k1 - a1) + (k3 - a3) = n0 ∧ b1 + a1 = n1 ∧ b2 + a3 = n2 := by
    dsimp only [a1, a3, b1, b2, U1, U2, K] at hn ⊢
    clear * - hn; omega
  let pl1 := (ops1.take a1).map (fun op => (op, (1 : Fin 3))) ++
    (ops1.drop a1).map (fun op => (op, (0 : Fin 3)))
  let pl3 := (ops3.take a3).map (fun op => (op, (2 : Fin 3))) ++
    (ops3.drop a3).map (fun op => (op, (0 : Fin 3)))
  let pl0 := (ops0.take b1).map (fun op => (op, (1 : Fin 3))) ++
    ((ops0.drop b1).take b2).map (fun op => (op, (2 : Fin 3))) ++
    (ops0.drop (b1 + b2)).map (fun op => (op, (0 : Fin 3)))
  have hsum2 : ∀ (L : List S5Op) (t f : Fin 3), (∀ op ∈ L, s5OpDF op = 2) →
      ((L.map (fun op => (op, t))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if t = f then 2 * L.length else 0 := by
    intro L t f hL; induction L with
    | nil => simp
    | cons op r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hL op (by simp),
        ih (fun x hx => hL x (by simp [hx]))]
      split_ifs <;> omega
  have hfst0 : pl0.map Prod.fst = ops0 := by
    dsimp only [pl0]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.append_assoc]
    have h1 : (ops0.drop b1).take b2 ++ ops0.drop (b1 + b2) = ops0.drop b1 := by
      rw [show ops0.drop (b1 + b2) = (ops0.drop b1).drop b2 by rw [List.drop_drop]]
      exact List.take_append_drop b2 (ops0.drop b1)
    rw [h1, List.take_append_drop]
  have hfst1 : pl1.map Prod.fst = ops1 := by
    dsimp only [pl1]; simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    exact List.take_append_drop a1 ops1
  have hfst3 : pl3.map Prod.fst = ops3 := by
    dsimp only [pl3]; simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    exact List.take_append_drop a3 ops3
  have h0t : ∀ op ∈ ops0.take b1, s5OpDF op = 2 := fun op hop => h0 op (List.mem_of_mem_take hop)
  have h0m : ∀ op ∈ (ops0.drop b1).take b2, s5OpDF op = 2 := fun op hop =>
    h0 op (List.mem_of_mem_drop (List.mem_of_mem_take hop))
  have h0d : ∀ op ∈ ops0.drop (b1 + b2), s5OpDF op = 2 := fun op hop => h0 op (List.mem_of_mem_drop hop)
  have h1t : ∀ op ∈ ops1.take a1, s5OpDF op = 2 := fun op hop => h1 op (List.mem_of_mem_take hop)
  have h1d : ∀ op ∈ ops1.drop a1, s5OpDF op = 2 := fun op hop => h1 op (List.mem_of_mem_drop hop)
  have h3t : ∀ op ∈ ops3.take a3, s5OpDF op = 2 := fun op hop => h3 op (List.mem_of_mem_take hop)
  have h3d : ∀ op ∈ ops3.drop a3, s5OpDF op = 2 := fun op hop => h3 op (List.mem_of_mem_drop hop)
  have hF0 : (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 2 * n0 := by
    dsimp only [pl0, pl1, pl3]; simp only [List.map_append, List.sum_append]
    rw [hsum2 _ 1 0 h0t, hsum2 _ 2 0 h0m, hsum2 _ 0 0 h0d,
      hsum2 _ 1 0 h1t, hsum2 _ 0 0 h1d, hsum2 _ 2 0 h3t, hsum2 _ 0 0 h3d]
    simp only [List.length_drop]
    dsimp only [k0, k1, k3] at hab; clear * - hab; simp; omega
  have hF1 : (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 2 * n1 := by
    dsimp only [pl0, pl1]; simp only [List.map_append, List.sum_append]
    rw [hsum2 _ 1 1 h0t, hsum2 _ 2 1 h0m, hsum2 _ 0 1 h0d, hsum2 _ 1 1 h1t, hsum2 _ 0 1 h1d]
    simp only [List.length_take]
    dsimp only [k0, k1] at hab; clear * - hab; simp; omega
  have hF2 : (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 2 * n2 := by
    dsimp only [pl0, pl3]; simp only [List.map_append, List.sum_append]
    rw [hsum2 _ 1 2 h0t, hsum2 _ 2 2 h0m, hsum2 _ 0 2 h0d, hsum2 _ 2 2 h3t, hsum2 _ 0 2 h3d]
    simp only [List.length_take, List.length_drop]
    dsimp only [k0, k3] at hab; clear * - hab; simp; omega
  refine ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; dsimp only [pl1] at hz; rcases List.mem_append.mp hz with hm | hm <;>
      (rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp)
  · intro z hz; dsimp only [pl3] at hz; rcases List.mem_append.mp hz with hm | hm <;>
      (rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp)
  · rw [hF0]; dsimp only [L0] at hn; clear * - hn; omega
  · rw [hF0]; dsimp only [U0] at hn; clear * - hn; omega
  · rw [hF1]; dsimp only [L1] at hn; clear * - hn; omega
  · rw [hF1]; dsimp only [U1] at hn; clear * - hn; omega
  · rw [hF2]; dsimp only [L2] at hn; clear * - hn; omega
  · rw [hF2]; dsimp only [U2] at hn; clear * - hn; omega


private lemma s5_exact2_cond_of_part {hi0 hi1 hi2 k0 k1 k3 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hhi0 : 1 ≤ hi0) (hCap0 : 2 ≤ W0 + W1 + W3 + u0 + u1 + u3) (hn0_lt : n0 < hi1 + hi2)
    (hHisum : hi0 + hi1 + hi2 = 2 * (k0 + k1 + k3) + (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hB1 : 2 * k1 + W1 + u1 ≤ hi0 + hi1) (hB3 : 2 * k3 + W3 + u3 ≤ hi0 + hi2)
    (hnoE1a : ¬ (W0 + W1 + u0 + u1 + n0 = 0 ∧ hi1 % 2 = 1))
    (hnoE1b : ¬ (W0 + W3 + u0 + u3 + n0 = 0 ∧ hi2 % 2 = 1))
    (hnoE2a : ¬ (hi1 + W0 + W3 + u0 + u3 = 0 ∧
      (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧ (hi2 - (W0 + W3 + u0 + u3 + n0)) % 2 = 1))
    (hnoE2b : ¬ (hi2 + W0 + W1 + u0 + u1 = 0 ∧
      (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧ (hi1 - (W0 + W1 + u0 + u1 + n0)) % 2 = 1))
    (hnoE3a : ¬ (hi0 + hi1 = 2 * k1 ∧ hi0 % 2 = 1))
    (hnoE3b : ¬ (hi0 + hi2 = 2 * k3 ∧ hi0 % 2 = 1)) :
    let lo0 := hi0 - (W0 + W1 + W3 + u0 + u1 + u3)
    let lo1 := hi1 - (W0 + W1 + u0 + u1 + n0)
    let lo2 := hi2 - (W0 + W3 + u0 + u3 + n0)
    (lo0 + 1) / 2 ≤ hi0 / 2 ∧
    (lo1 + 1) / 2 ≤ min (hi1 / 2) (k0 + k1) ∧
    (lo2 + 1) / 2 ≤ min (hi2 / 2) (k0 + k3) ∧
    (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ k0 + k1 + k3 ∧
    k0 + k1 + k3 ≤ hi0 / 2 + min (hi1 / 2) (k0 + k1) + min (hi2 / 2) (k0 + k3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear * - hCap0; omega
  · clear * - hHisum hB3 hnoE1a; omega
  · clear * - hHisum hB1 hnoE1b; omega
  · clear * - hhi0 hCap0 hn0_lt hHisum hB1 hB3 hnoE2a hnoE2b; omega
  · clear * - hCap0 hHisum hB1 hB3 hnoE3a hnoE3b; omega


private lemma s5_box_l2_eq2_split_ops {M : ℕ} (hM3 : 3 ≤ M) (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (P1_nt P3_nt cl : List (Fin (M - 1))) (w : Fin (M - 1)) (fw : Fin 3)
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + ({w} : Multiset (Fin (M - 1))) +
      (P3_nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [])
    (bag0 bag1 bag3 : List (S5Op × Fin 3))
    (hbag0 : (bag0.map Prod.fst : Multiset S5Op) = ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops : Multiset S5Op))
    (hbag1 : (bag1.map Prod.fst : Multiset S5Op) =
      ((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag3 : (bag3.map Prod.fst : Multiset S5Op) =
      ((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag1_fac : ∀ p ∈ bag1, p.2 = 0 ∨ p.2 = 1) (hbag3_fac : ∀ p ∈ bag3, p.2 = 0 ∨ p.2 = 2) :
    ∃ (wOps0 cOps0 : List (S5Op × Fin 3)) (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3)),
      wOps0.map Prod.fst = (b_cur[0]'(s5_lt0_len hblen hM3)).ops ∧
      cOps0.map Prod.fst = (c_in[0]'(s5_lt0_len hclen hM3)).ops ∧
      (∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops) ∧
      (∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) ∧
      (∀ u ∈ P1_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 1)) ∧
      ((∀ p ∈ wOpsI w, p.2 = fw) ∧ (∀ p ∈ cOpsI w, p.2 = fw)) ∧
      (∀ u ∈ P3_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 2) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 2)) ∧
      (∀ u ∈ cl, wOpsI u = [] ∧ cOpsI u = []) ∧
      (∀ f : Fin 3, (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum =
        (bag0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) ∧
      (∀ f : Fin 3,
        (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) +
        (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
        (bag1.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (if fw = f then (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF else 0) +
        (bag3.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) := by
  rcases s5_split_placed_over_lists [(b_cur[0]'(s5_lt0_len hblen hM3)).ops, (c_in[0]'(s5_lt0_len hclen hM3)).ops] bag0
      (by simpa using hbag0) with ⟨pls0, hpls0_len, hpls0_get, hpls0_ms⟩
  let wOps0 := pls0[0]'(by simp [hpls0_len]); let cOps0 := pls0[1]'(by simp [hpls0_len])
  let L1_pairs := (P1_nt.map (fun u => [(b_cur[u.val + 1]'(by omega)).ops, (c_in[u.val + 1]'(by omega)).ops])).flatten
  let L3_pairs := (P3_nt.map (fun u => [(b_cur[u.val + 1]'(by omega)).ops, (c_in[u.val + 1]'(by omega)).ops])).flatten
  have hL1_flat : L1_pairs.flatten =
      (P1_nt.map (fun u => (b_cur[u.val + 1]'(by omega)).ops ++ (c_in[u.val + 1]'(by omega)).ops)).flatten := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]
  have hL3_flat : L3_pairs.flatten =
      (P3_nt.map (fun u => (b_cur[u.val + 1]'(by omega)).ops ++ (c_in[u.val + 1]'(by omega)).ops)).flatten := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]
  have hL1_len : L1_pairs.length = 2 * P1_nt.length := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL3_len : L3_pairs.length = 2 * P3_nt.length := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL_get_gen : ∀ (L : List (Fin (M - 1))) (j : ℕ) (hj : j < L.length),
      let K := (L.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
      ∀ (h1 : 2 * j < K.length) (h2 : 2 * j + 1 < K.length),
        K[2 * j]'h1 = (b_cur[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hblen; omega)).ops ∧
        K[2 * j + 1]'h2 = (c_in[(L[j]'hj).val + 1]'(by have := (L[j]'hj).isLt; clear * - this hclen; omega)).ops := by
    intro L; induction L with
    | nil => intro _ hj; simp at hj
    | cons a r ih =>
      intro j hj K h1 h2; cases j with
      | zero => simp [K]
      | succ j' =>
        have hj' : j' < r.length := by simp at hj; omega
        have hK : K = (b_cur[a.val + 1]'(s5_lt_succ_len hblen a.isLt)).ops :: (c_in[a.val + 1]'(s5_lt_succ_len hclen a.isLt)).ops ::
            (r.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten := by simp [K]
        have := ih j' hj' (by rw [hK, List.length_cons, List.length_cons] at h1; omega)
          (by rw [hK, List.length_cons, List.length_cons] at h2; omega)
        simpa [hK, show 2 * (j' + 1) = (2 * j') + 2 by omega, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega] using this
  rcases s5_split_placed_over_lists L1_pairs bag1 (by rw [hL1_flat]; exact hbag1) with ⟨pls1, hpls1_len, hpls1_get, hpls1_ms⟩
  rcases s5_split_placed_over_lists L3_pairs bag3 (by rw [hL3_flat]; exact hbag3) with ⟨pls3, hpls3_len, hpls3_get, hpls3_ms⟩
  have hpart_app : ((P1_nt ++ [w] ++ P3_nt ++ cl : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    simp only [← Multiset.coe_add, Multiset.coe_singleton]; exact hpart
  have hnd_all : (P1_nt ++ [w] ++ P3_nt ++ cl).Nodup :=
    (Multiset.coe_eq_coe.mp hpart_app).nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1
  have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hw_not1 : w ∉ P1_nt := fun h => (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).2.2 w h w (by simp) rfl
  have hw_not3 : w ∉ P3_nt := fun h => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 w (by simp) w h rfl
  have hw_notc : w ∉ cl := fun h => (List.nodup_append.mp hnd_all).2.2 w (by simp) w h rfl
  have hdisj13 : ∀ u ∈ P1_nt, u ∉ P3_nt := fun u h1 h3 => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 u (by simp [h1]) u h3 rfl
  have hdisj1c : ∀ u ∈ P1_nt, u ∉ cl := fun u h1 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h1]) u hc rfl
  have hdisj3c : ∀ u ∈ P3_nt, u ∉ cl := fun u h3 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h3]) u hc rfl
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h1; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h3; omega)
    else if u = w then (b_cur[w.val + 1]'(by omega)).ops.map (fun op => (op, fw))
    else []
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h1; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h3; omega)
    else if u = w then (c_in[w.val + 1]'(by omega)).ops.map (fun op => (op, fw))
    else []
  have hmem_all : ∀ u : Fin (M - 1), u ∈ P1_nt ∨ u = w ∨ u ∈ P3_nt ∨ u ∈ cl := fun u => by
    have hm : u ∈ ((P1_nt ++ [w] ++ P3_nt ++ cl : List _) : Multiset _) := by
      rw [hpart_app]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [List.mem_append, or_assoc] using Multiset.mem_coe.mp hm
  refine ⟨wOps0, cOps0, wOpsI, cOpsI, hpls0_get 0 (by simp), hpls0_get 1 (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only [wOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u) (by omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; omega) (by change 2 * _ + 1 < L1_pairs.length; omega)).1]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u) (by omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; omega) (by change 2 * _ + 1 < L3_pairs.length; omega)).1]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        by_cases huw : u = w
        · subst huw; simp [Function.comp_def]
        · rw [if_neg huw]; have huc : u ∈ cl := ((hmem_all u).resolve_left h1).resolve_left huw |>.resolve_left h3
          simp [(hcl_ops_nil u huc).1]
  · intro u; dsimp only [cOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u + 1) (by omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; omega) (by change 2 * _ + 1 < L1_pairs.length; omega)).2]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u + 1) (by omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; omega) (by change 2 * _ + 1 < L3_pairs.length; omega)).2]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        by_cases huw : u = w
        · subst huw; simp [Function.comp_def]
        · rw [if_neg huw]; have huc : u ∈ cl := ((hmem_all u).resolve_left h1).resolve_left huw |>.resolve_left h3
          simp [(hcl_ops_nil u huc).2]
  · intro u h1
    have hidx := List.idxOf_lt_length_of_mem h1
    have hm1 : ∀ p ∈ pls1[2 * P1_nt.idxOf u]'(by omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls1[2 * P1_nt.idxOf u + 1]'(by omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm2 p hp)⟩
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [wOpsI, dif_neg hw_not1, dif_neg hw_not3, ↓reduceIte] at hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
    · simp only [cOpsI, dif_neg hw_not1, dif_neg hw_not3, ↓reduceIte] at hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
  · intro u h3
    have hn1 : u ∉ P1_nt := fun h => hdisj13 u h h3
    have hidx := List.idxOf_lt_length_of_mem h3
    have hm1 : ∀ p ∈ pls3[2 * P3_nt.idxOf u]'(by omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls3[2 * P3_nt.idxOf u + 1]'(by omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm2 p hp)⟩
  · intro u huc
    have h1 : u ∉ P1_nt := fun h => hdisj1c u h huc
    have h3 : u ∉ P3_nt := fun h => hdisj3c u h huc
    have hnw : u ≠ w := fun h => hw_notc (h ▸ huc)
    simp [wOpsI, cOpsI, h1, h3, hnw]
  · intro f
    have hms0 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls0_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms0
    rcases List.length_eq_two.mp hpls0_len with ⟨A0, B0, hAB⟩
    have hfl : pls0.flatten = A0 ++ B0 := by simp [hAB]
    rw [hfl, List.map_append, List.sum_append] at hms0; simpa [wOps0, cOps0, hAB] using hms0
  · intro f
    let g : Fin (M - 1) → ℕ := fun u =>
      ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
      ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
    rw [← Finset.sum_add_distrib]
    have hfr : (∑ u : Fin (M - 1), g u) = ((List.finRange (M - 1)).map g).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hfr]
    have hp_g := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map g).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hp_g
    rw [← hp_g]
    have hcl_g : (cl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have h1 : u ∉ P1_nt := fun h => hdisj1c u h hu
      have h3 : u ∉ P3_nt := fun h => hdisj3c u h hu
      have hnw : u ≠ w := fun h => hw_notc (h ▸ hu)
      simp [g, wOpsI, cOpsI, h1, h3, hnw])
    have hgw : g w = if fw = f then (b_cur[w.val + 1]'(by omega)).dF + (c_in[w.val + 1]'(by omega)).dF else 0 := by
      have hmc : ∀ (L : List S5Op), ((L.map (fun op => (op, fw))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
          if fw = f then s5OpsDF L else 0 := by
        intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
      simp only [g, wOpsI, cOpsI, dif_neg hw_not1, dif_neg hw_not3, ↓reduceIte, hmc, S5Item.dF]; split_ifs <;> omega
    have hflat_g : ∀ (L : List (Fin (M - 1))) (pls : List (List (S5Op × Fin 3)))
        (hnd : L.Nodup) (hlp : pls.length = 2 * L.length)
        (hget : ∀ u (hu : u ∈ L), g u = ((pls[2 * L.idxOf u]'(by have := List.idxOf_lt_length_of_mem hu; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
            ((pls[2 * L.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem hu; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum),
        (L.map g).sum = (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum := by
      intro L pls hnd hlp hget
      let phi : List (S5Op × Fin 3) → ℕ := fun K => (K.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
      have hfl : (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum = (pls.map phi).sum := by
        clear * - ; induction pls with | nil => simp [phi] | cons a r ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]; rfl
      rw [hfl]
      have hL_of : (L.map g).sum = ∑ i : Fin L.length, (phi (pls[2 * i.val]'(by omega)) + phi (pls[2 * i.val + 1]'(by omega))) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]
        have hm : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
        have hidx : L.idxOf (L[i]'(by simpa using hi)) = i := List.Nodup.idxOf_getElem hnd i (by simpa using hi)
        simpa [hidx, phi] using hget _ hm
      rw [hL_of]
      have h2sum : ∀ (n : ℕ) (K : List ℕ) (hK : K.length = 2 * n),
          (∑ i : Fin n, (K[2 * i.val]'(by omega) + K[2 * i.val + 1]'(by omega))) = K.sum := by
        intro n; induction n with
        | zero => intro K hK; have := List.eq_nil_of_length_eq_zero hK; subst this; simp
        | succ n ihn =>
          intro K hK; cases K with | nil => simp at hK | cons a r1 => cases r1 with | nil => simp at hK; omega | cons b r2 =>
            rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, mul_zero, zero_add, Fin.val_succ,
              List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
            have hr2 := ihn r2 (by simp at hK; omega)
            have hcongr : (∑ i : Fin n, ((a :: b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega) +
                (b :: r2)[2 * (i.val + 1)]'(by simp at hK ⊢; omega))) =
                ∑ i : Fin n, (r2[2 * i.val]'(by simp at hK; omega) + r2[2 * i.val + 1]'(by simp at hK; omega)) :=
              Finset.sum_congr rfl (fun i _ => by
                simp only [show 2 * (i.val + 1) = (2 * i.val) + 2 by omega, List.getElem_cons_succ])
            rw [hcongr, hr2]; omega
      simpa using h2sum L.length (pls.map phi) (by simp [hlp])
    have hP1_g := hflat_g P1_nt pls1 hnd1 (by omega) (fun u hu => by simp [g, wOpsI, cOpsI, hu])
    have hP3_g := hflat_g P3_nt pls3 hnd3 (by omega) (fun u hu => by
      have hn1 : u ∉ P1_nt := fun h => hdisj13 u h hu; simp [g, wOpsI, cOpsI, hn1, hu])
    have hms1 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls1_ms
    have hms3 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls3_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms1 hms3
    rw [hcl_g, add_zero, hgw, hP1_g, hP3_g, hms1, hms3]


private lemma s5_twoBin_lighter_last {α : Type*} (cost : α → ℕ) (l1 s1 l3 s3 : ℕ) :
    ∀ (L P1_in P3_in P1 P3 : List α),
      List.Pairwise (fun a b => cost a ≥ cost b) L →
      (∀ u ∈ P1_in, ∀ v ∈ L, cost v ≤ cost u) →
      (∀ u ∈ P3_in, ∀ v ∈ L, cost v ≤ cost u) →
      s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
        L P1_in P3_in = some (P1, P3) →
      (P1_in.length < P1.length →
        ∃ (x : α) (Q1 Q3 : List α), P1 = x :: Q1 ∧ (Q3 : Multiset α) ≤ (P3 : Multiset α) ∧
          (∀ u ∈ Q1 ++ Q3, cost x ≤ cost u) ∧
          ((Q1.map cost).sum ≤ (Q3.map cost).sum ∨
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost x ≤ s3))) ∧
      (P3_in.length < P3.length →
        ∃ (y : α) (Q1 Q3 : List α), P3 = y :: Q3 ∧ (Q1 : Multiset α) ≤ (P1 : Multiset α) ∧
          (∀ u ∈ Q1 ++ Q3, cost y ≤ cost u) ∧
          ((Q3.map cost).sum < (Q1.map cost).sum ∨
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost y ≤ s1))) := by
  intro L
  induction L with
  | nil =>
    intro P1_in P3_in P1 P3 _ _ _ h
    simp only [s5TwoBinRun, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨fun h => by omega, fun h => by omega⟩
  | cons a rest ih =>
    intro P1_in P3_in P1 P3 hpw h1ge h3ge hrun
    have hpw_r := (List.pairwise_cons.mp hpw).2
    have ha_ge := (List.pairwise_cons.mp hpw).1
    have h1ge_r : ∀ u ∈ P1_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => h1ge u hu v (by simp [hv])
    have h3ge_r : ∀ u ∈ P3_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => h3ge u hu v (by simp [hv])
    have h1ge_a : ∀ u ∈ a :: P1_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => by
      rcases List.mem_cons.mp hu with rfl | h; exact ha_ge v hv; exact h1ge_r u h v hv
    have h3ge_a : ∀ u ∈ a :: P3_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => by
      rcases List.mem_cons.mp hu with rfl | h; exact ha_ge v hv; exact h3ge_r u h v hv
    have hsub_run : ∀ (M A1 A3 B1 B3 : List α),
        s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
          M A1 A3 = some (B1, B3) →
        (A1 : Multiset α) ≤ (B1 : Multiset α) ∧ (A3 : Multiset α) ≤ (B3 : Multiset α) := by
      intro M; induction M with
      | nil => intro A1 A3 B1 B3 h; simp [s5TwoBinRun] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
      | cons x xs ihx =>
        intro A1 A3 B1 B3 h; simp only [s5TwoBinRun] at h
        split_ifs at h
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨h1, (Multiset.le_cons_self _ _).trans h3⟩
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨h1, (Multiset.le_cons_self _ _).trans h3⟩
    have hge_prev : ∀ u ∈ P1_in ++ P3_in, cost a ≤ cost u := fun u hu => by
      rcases List.mem_append.mp hu with h | h; exact h1ge u h a (by simp); exact h3ge u h a (by simp)
    simp only [s5TwoBinRun] at hrun
    by_cases hc1 : P1_in.length + 1 ≤ l1 ∧ (P1_in.map cost).sum + cost a ≤ s1
    · by_cases hc3 : P3_in.length + 1 ≤ l3 ∧ (P3_in.map cost).sum + cost a ≤ s3
      · simp only [hc1, hc3, and_self, ↓reduceIte] at hrun
        by_cases hle : (P1_in.map cost).sum ≤ (P3_in.map cost).sum
        · simp only [hle, decide_true, ↓reduceIte] at hrun
          rcases ih (a :: P1_in) P3_in P1 P3 hpw_r h1ge_a h3ge_r hrun with ⟨ih1, ih3⟩
          rcases hsub_run rest (a :: P1_in) P3_in P1 P3 hrun with ⟨hs1, hs3⟩
          refine ⟨fun hlt => ?_, ih3⟩
          by_cases hgt : (a :: P1_in).length < P1.length
          · exact ih1 hgt
          · have hcard : P1.length = (a :: P1_in).length := by
              have := Multiset.card_le_card hs1; simp at this hgt ⊢; omega
            have heq_ms : (a :: P1_in : Multiset α) = (P1 : Multiset α) :=
              Multiset.eq_of_le_of_card_le hs1 (by simp [hcard])
            have hrun_eq : P1 = a :: P1_in := by
              have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                  s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                    M A1 A3 = some (B1, B3) → B1.length = A1.length → B1 = A1 := by
                intro M; induction M with
                | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.1.symm
                | cons x xs ihx =>
                  intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                  split_ifs at h
                  · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                  · exact ihx _ _ _ _ h hl
                  · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                  · exact ihx _ _ _ _ h hl
              exact hlen_le rest (a :: P1_in) P3_in P1 P3 hrun hcard
            exact ⟨a, P1_in, P3_in, hrun_eq, hs3, hge_prev, Or.inl hle⟩
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hrun
          rcases ih P1_in (a :: P3_in) P1 P3 hpw_r h1ge_r h3ge_a hrun with ⟨ih1, ih3⟩
          rcases hsub_run rest P1_in (a :: P3_in) P1 P3 hrun with ⟨hs1, hs3⟩
          refine ⟨ih1, fun hlt => ?_⟩
          by_cases hgt : (a :: P3_in).length < P3.length
          · exact ih3 hgt
          · have hcard : P3.length = (a :: P3_in).length := by
              have := Multiset.card_le_card hs3; simp at this hgt ⊢; omega
            have hrun_eq : P3 = a :: P3_in := by
              have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                  s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                    M A1 A3 = some (B1, B3) → B3.length = A3.length → B3 = A3 := by
                intro M; induction M with
                | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.2.symm
                | cons x xs ihx =>
                  intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                  split_ifs at h
                  · exact ihx _ _ _ _ h hl
                  · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
                  · exact ihx _ _ _ _ h hl
                  · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
              exact hlen_le rest P1_in (a :: P3_in) P1 P3 hrun hcard
            exact ⟨a, P1_in, P3_in, hrun_eq, hs1, hge_prev, Or.inl (by omega)⟩
      · simp only [hc1, hc3, and_false, ↓reduceIte] at hrun
        rcases ih (a :: P1_in) P3_in P1 P3 hpw_r h1ge_a h3ge_r hrun with ⟨ih1, ih3⟩
        rcases hsub_run rest (a :: P1_in) P3_in P1 P3 hrun with ⟨hs1, hs3⟩
        refine ⟨fun hlt => ?_, ih3⟩
        by_cases hgt : (a :: P1_in).length < P1.length
        · exact ih1 hgt
        · have hcard : P1.length = (a :: P1_in).length := by
            have := Multiset.card_le_card hs1; simp at this hgt ⊢; omega
          have hrun_eq : P1 = a :: P1_in := by
            have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                  M A1 A3 = some (B1, B3) → B1.length = A1.length → B1 = A1 := by
              intro M; induction M with
              | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.1.symm
              | cons x xs ihx =>
                intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                split_ifs at h
                · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                · exact ihx _ _ _ _ h hl
                · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                · exact ihx _ _ _ _ h hl
            exact hlen_le rest (a :: P1_in) P3_in P1 P3 hrun hcard
          exact ⟨a, P1_in, P3_in, hrun_eq, hs3, hge_prev, Or.inr hc3⟩
    · by_cases hc3 : P3_in.length + 1 ≤ l3 ∧ (P3_in.map cost).sum + cost a ≤ s3
      · simp only [hc1, hc3, false_and, ↓reduceIte] at hrun
        rcases ih P1_in (a :: P3_in) P1 P3 hpw_r h1ge_r h3ge_a hrun with ⟨ih1, ih3⟩
        rcases hsub_run rest P1_in (a :: P3_in) P1 P3 hrun with ⟨hs1, hs3⟩
        refine ⟨ih1, fun hlt => ?_⟩
        by_cases hgt : (a :: P3_in).length < P3.length
        · exact ih3 hgt
        · have hcard : P3.length = (a :: P3_in).length := by
            have := Multiset.card_le_card hs3; simp at this hgt ⊢; omega
          have hrun_eq : P3 = a :: P3_in := by
            have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                  M A1 A3 = some (B1, B3) → B3.length = A3.length → B3 = A3 := by
              intro M; induction M with
              | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.2.symm
              | cons x xs ihx =>
                intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                split_ifs at h
                · exact ihx _ _ _ _ h hl
                · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
                · exact ihx _ _ _ _ h hl
                · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
            exact hlen_le rest P1_in (a :: P3_in) P1 P3 hrun hcard
          exact ⟨a, P1_in, P3_in, hrun_eq, hs1, hge_prev, Or.inr hc1⟩
      · rw [if_neg (fun h => hc1 h.1), if_neg hc1, if_neg hc3] at hrun; simp at hrun


private lemma s5_dm2_min_two_le_A {M p q t C0 K0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1))) (hnd : nt.Nodup)
    (hge2 : ∀ u ∈ nt, 2 ≤ cost u) (hlen : nt.length + n0 = M - 1)
    (hsum : (nt.map cost).sum + n0 + K0 = (p - 1) + (q - 1) + C0)
    {y1 y2 : Fin (M - 1)} (hy1 : y1 ∈ nt) (hy2 : y2 ∈ nt) (hne : y1 ≠ y2) :
    min (cost y1) (cost y2) ≤ C0 + p - 1 := by
  by_contra hgt
  have hm1 : ({y1, y2} : Multiset (Fin (M - 1))) ≤ (nt : Multiset (Fin (M - 1))) := by
    rw [Multiset.le_iff_count]; intro u
    have hndm := Multiset.coe_nodup.mpr hnd
    by_cases h1 : u = y1
    · subst h1; have hp := List.count_pos_iff.mpr hy1; simp [hne]; omega
    · by_cases h2 : u = y2
      · subst h2; have hp := List.count_pos_iff.mpr hy2; simp [Ne.symm hne]; omega
      · simp [h1, h2]
  rcases Multiset.le_iff_exists_add.mp hm1 with ⟨rem, hrem⟩
  have hrcard : rem.card = M - 3 - n0 := by
    have := congrArg Multiset.card hrem; simp at this; clear * - this hlen hM3; omega
  have hr2 : 2 * rem.card ≤ (rem.map cost).sum := by
    have hle : ∀ m : Multiset (Fin (M - 1)), (∀ u ∈ m, 2 ≤ cost u) → 2 * m.card ≤ (m.map cost).sum := by
      intro m; refine Multiset.induction_on m (by simp) (fun a s ih ha => ?_)
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      have := ha a (by simp); have := ih (fun x hx => ha x (Multiset.mem_cons_of_mem hx)); omega
    exact hle rem (fun u hu => hge2 u (Multiset.mem_coe.mp (by rw [hrem]; exact Multiset.mem_add.mpr (Or.inr hu))))
  have hms_sum := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hrem
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_coe, Multiset.sum_coe] at hms_sum
  have hnt2 : 2 ≤ nt.length := by have := congrArg Multiset.card hrem; simp at this; omega
  clear * - hgt hms_sum hr2 hrcard hsum hlen hnt2 hC0 hqt hp2 hM3 hMt1; omega


private lemma s5_dm2_l2_cond_pure {hi0 hi1 hi2 k0 k1 k3 W0 W1 W3 u0 u1 u3 cl_len : ℕ}
    (hsum : hi0 + hi1 + hi2 = 2 * (k0 + k1 + k3) + (W0 + W1 + W3 + u0 + u1 + u3) + cl_len)
    (hside : (hi0 + hi1 = 2 * k1 ∧ hi0 % 2 = 0 ∧ hi1 % 2 = 0 ∧ W1 + u1 = 0 ∧ 1 ≤ W0 + W3 + u0 + u3) ∨
      (hi0 + hi2 = 2 * k3 ∧ hi0 % 2 = 0 ∧ hi2 % 2 = 0 ∧ W3 + u3 = 0 ∧ 1 ≤ W0 + W1 + u0 + u1) ∨
      (cl_len = 0 ∧ W0 + u0 = 0 ∧ hi1 % 2 = 0 ∧ W1 + u1 = 0 ∧ 2 * k1 ≤ hi0 + hi1 ∧ 2 * k3 + W3 + u3 + 1 ≤ hi0 + hi2 ∧ 1 ≤ W3 + u3) ∨
      (cl_len = 0 ∧ W0 + u0 = 0 ∧ hi2 % 2 = 0 ∧ W3 + u3 = 0 ∧ 2 * k3 ≤ hi0 + hi2 ∧ 2 * k1 + W1 + u1 + 1 ≤ hi0 + hi1 ∧ 1 ≤ W1 + u1)) :
    let lo0 := hi0 - (W0 + W1 + W3 + u0 + u1 + u3)
    let lo1 := hi1 - (W0 + W1 + u0 + u1 + cl_len)
    let lo2 := hi2 - (W0 + W3 + u0 + u3 + cl_len)
    (lo0 + 1) / 2 ≤ hi0 / 2 ∧
    (lo1 + 1) / 2 ≤ min (hi1 / 2) (k0 + k1) ∧
    (lo2 + 1) / 2 ≤ min (hi2 / 2) (k0 + k3) ∧
    (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ k0 + k1 + k3 ∧
    k0 + k1 + k3 ≤ hi0 / 2 + min (hi1 / 2) (k0 + k1) + min (hi2 / 2) (k0 + k3) := by
  rcases hside with h | h | h | h <;> omega


private lemma s5_dm2_preseed_two {M p q t C0 K0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (_hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1))) (hnd : nt.Nodup)
    (hge2 : ∀ u ∈ nt, 2 ≤ cost u) (hleB : ∀ u ∈ nt, cost u ≤ C0 + q - 1)
    (hlen : nt.length + n0 = M - 1)
    (hsum : (nt.map cost).sum + n0 + K0 = (p - 1) + (q - 1) + C0)
    {u1 u2 : Fin (M - 1)} (hu1 : u1 ∈ nt) (hu2 : u2 ∈ nt) (hne : u1 ≠ u2)
    (hrem_bd : ∀ v ∈ nt, v ≠ u1 → v ≠ u2 → cost v ≤ C0 + K0 + 1) :
    ∃ P1 P3 : List (Fin (M - 1)),
      (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1.length ≤ p - 1 ∧ (P1.map cost).sum ≤ C0 + p - 1 ∧
      P3.length ≤ q - 1 ∧ (P3.map cost).sum ≤ C0 + q - 1 ∧
      ((u1 ∈ P1 ∧ u2 ∈ P3) ∨ (u2 ∈ P1 ∧ u1 ∈ P3)) := by
  let a := if cost u1 ≤ cost u2 then u1 else u2
  let b := if cost u1 ≤ cost u2 then u2 else u1
  have hab_ne : a ≠ b := by dsimp only [a, b]; split_ifs <;> [exact hne; exact hne.symm]
  have ha_in : a ∈ nt := by dsimp only [a]; split_ifs <;> assumption
  have hb_in : b ∈ nt := by dsimp only [b]; split_ifs <;> assumption
  have ha_le_A : cost a ≤ C0 + p - 1 := by
    have hmin := s5_dm2_min_two_le_A hM3 hp2 hqt hMt1 hC0 cost nt hnd hge2 hlen hsum hu1 hu2 hne
    dsimp only [a]; split_ifs with h <;> omega
  have hb_le_B : cost b ≤ C0 + q - 1 := hleB b hb_in
  let rest := nt.filter (fun v => decide (v ≠ a ∧ v ≠ b))
  have hms_sp : (rest : Multiset (Fin (M - 1))) + ({a} : Multiset _) + ({b} : Multiset _) = (nt : Multiset _) := by
    apply Multiset.ext.mpr; intro x
    have hndm := Multiset.coe_nodup.mpr hnd
    simp only [rest, ← Multiset.filter_coe, Multiset.count_add, Multiset.count_filter,
      Multiset.count_singleton, Multiset.coe_count]
    by_cases hxa : x = a
    · subst hxa; simp [hab_ne, List.Nodup.count hnd, ha_in]
    · by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hab_ne, List.Nodup.count hnd, hb_in]
      · simp [hxa, hxb]
  have hsound := s5TwoBinRun_sound cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1)
    (fun _ _ _ => true) rest [a] [b]
    (by simp; omega) (by simp; exact ha_le_A) (by simp; omega) (by simp; exact hb_le_B)
  cases hrun : s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) (fun _ _ _ => true) rest [a] [b] with
  | some res =>
    rcases res with ⟨P1, P3⟩
    rcases hsound.1 P1 P3 hrun with ⟨hms, hl1, hs1, hl3, hs3⟩
    have hsub_keep : ∀ (L A1 A3 B1 B3 : List (Fin (M - 1))),
        s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) (fun _ _ _ => true) L A1 A3 = some (B1, B3) →
        (A1 : Multiset (Fin (M - 1))) ≤ (B1 : Multiset (Fin (M - 1))) ∧
        (A3 : Multiset (Fin (M - 1))) ≤ (B3 : Multiset (Fin (M - 1))) := by
      intro L; induction L with
      | nil => intro A1 A3 B1 B3 h; simp [s5TwoBinRun] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
      | cons x xs ih =>
        intro A1 A3 B1 B3 h; simp only [s5TwoBinRun] at h
        split_ifs at h
        · rcases ih _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ih _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ih _ _ _ _ h with ⟨h1, h3⟩; exact ⟨h1, (Multiset.le_cons_self _ _).trans h3⟩
    rcases hsub_keep rest [a] [b] P1 P3 hrun with ⟨haP1, hbP3⟩
    have ha_m : a ∈ P1 := Multiset.mem_coe.mp (Multiset.subset_of_le haP1 (by simp))
    have hb_m : b ∈ P3 := Multiset.mem_coe.mp (Multiset.subset_of_le hbP3 (by simp))
    refine ⟨P1, P3, by rw [hms]; simpa using hms_sp, hl1, hs1, hl3, hs3, ?_⟩
    dsimp only [a, b] at ha_m hb_m; split_ifs at ha_m hb_m
    · exact Or.inl ⟨ha_m, hb_m⟩
    · exact Or.inr ⟨ha_m, hb_m⟩
  | none =>
    exfalso
    rcases hsound.2 hrun with ⟨v, pref, suf, Q1, Q3, hsp, hms, hl1, hs1, hl3, hs3, hno1, hno3⟩
    have hv_rest : v ∈ rest := by rw [hsp]; simp
    have hv_f := List.mem_filter.mp hv_rest
    have hv_in : v ∈ nt := hv_f.1
    have hv_ne : v ≠ u1 ∧ v ≠ u2 := by
      have hne_ab : v ≠ a ∧ v ≠ b := by simpa using hv_f.2
      dsimp only [a, b] at hne_ab
      split_ifs at hne_ab
      · exact ⟨hne_ab.1, hne_ab.2⟩
      · exact ⟨hne_ab.2, hne_ab.1⟩
    have hcv_bd : cost v ≤ C0 + K0 + 1 := hrem_bd v hv_in hv_ne.1 hv_ne.2
    have hQ_le_nt : (Q1 : Multiset _) + (Q3 : Multiset _) + ({v} : Multiset _) ≤ (nt : Multiset _) := by
      have hpr : (pref : Multiset _) + ({v} : Multiset _) ≤ (rest : Multiset _) := by
        rw [hsp]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        rw [← add_assoc]; exact Multiset.le_add_right _ _
      calc (Q1 : Multiset _) + (Q3 : Multiset _) + {v}
          = (pref : Multiset _) + {v} + {a} + {b} := by rw [hms]; simp only [Multiset.coe_singleton]; abel
        _ ≤ (rest : Multiset _) + {a} + {b} := add_le_add (add_le_add hpr le_rfl) le_rfl
        _ = (nt : Multiset _) := hms_sp
    have hQ_len : Q1.length + Q3.length + 1 ≤ nt.length := by
      have := Multiset.card_le_card hQ_le_nt; simpa using this
    have hQ_sum : (Q1.map cost).sum + (Q3.map cost).sum + cost v ≤ (nt.map cost).sum := by
      rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := cost) hQ_le_nt) with ⟨r, hr⟩
      have := congrArg Multiset.sum hr; simp [Multiset.map_add, Multiset.sum_add] at this; omega
    have hQ1_ge2 : 2 * Q1.length ≤ (Q1.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := Q1.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hge2 x (Multiset.mem_coe.mp (Multiset.subset_of_le hQ_le_nt (by simp [hx]))))
      simp at h1; omega
    have hQ3_ge2 : 2 * Q3.length ≤ (Q3.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := Q3.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hge2 x (Multiset.mem_coe.mp (Multiset.subset_of_le hQ_le_nt (by simp [hx]))))
      simp at h1; omega
    have hC0_1 : 1 ≤ C0 := by clear * - hMt1 hC0; omega
    have hf1 : Q1.length = p - 1 ∨ C0 + p - 1 < (Q1.map cost).sum + cost v := by clear * - hl1 hno1; omega
    have hf3 : Q3.length = q - 1 ∨ C0 + q - 1 < (Q3.map cost).sum + cost v := by clear * - hl3 hno3; omega
    rcases hf1 with h1 | h1
    · rcases hf3 with h3 | h3
      · clear * - h1 h3 hQ_len hlen hMpq hM3; omega
      · clear * - h1 h3 hQ1_ge2 hQ_sum hsum hp2 hC0_1; omega
    · rcases hf3 with h3 | h3
      · clear * - h1 h3 hQ3_ge2 hQ_sum hsum hq3 hC0_1; omega
      · clear * - h1 h3 hQ_sum hsum hcv_bd hC0_1 hp2 hq3; omega


private lemma s5_dm2_W0pos_E3a_ge2 {M p q t K0 W0 b₁ c₁ cl_len : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hK0_1 : cl_len + 1 ≤ K0) (hK0_W0 : 2 ≤ W0 → cl_len + 2 ≤ K0)
    (cost kfn W u1fn : Fin (M - 1) → ℕ) (nt P1_nt P3_nt : List (Fin (M - 1)))
    (hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hpart_len : P1_nt.length + P3_nt.length + cl_len = M - 1)
    (hW_tot : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (hP1_len : P1_nt.length ≤ p - 1) (hP1_sum : (P1_nt.map cost).sum ≤ (t - M) + p - 1)
    (hrun : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hP1_eq : (P1_nt.map cost).sum = (t - M) + p - 1 ∧ (P1_nt.map W).sum = 0 ∧ (P1_nt.map u1fn).sum = 0)
    (hP3_eq : (P3_nt.map cost).sum + K0 = q - 1)
    (hP3_2l : 2 * P3_nt.length ≤ (P3_nt.map cost).sum)
    (hP1_ge2 : 2 ≤ P1_nt.length) :
    ∃ Q1 Q3 : List (Fin (M - 1)),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      Q1.length ≤ p - 1 ∧ Q3.length ≤ q - 1 ∧
      (Q1.map cost).sum ≤ (t - M) + p - 1 ∧ (Q3.map cost).sum ≤ (t - M) + q - 1 ∧
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
  rcases (s5_twoBin_lighter_last cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      nt [] [] P1_nt P3_nt hnt_pw (by simp) (by simp) hrun).1 (by simp; omega) with
    ⟨x, Q1, Q3, hP1_cons, hQ3_le, hge_x, hbr⟩
  have hQ1_ne : 1 ≤ Q1.length := by rw [hP1_cons] at hP1_ge2; simp at hP1_ge2; omega
  have hQ1_ge2 : 2 ≤ (Q1.map cost).sum := by
    cases hq1 : Q1 with | nil => simp [hq1] at hQ1_ne | cons a _ =>
      have ha : a ∈ nt := Multiset.mem_coe.mp (by rw [← hnt_ms, hP1_cons, hq1]; simp)
      have := hnt_ge2 a ha; simp only [List.map_cons, List.sum_cons]; omega
  have hQ3_ne_of_gt : (t - M) + K0 ≤ cost x → 1 ≤ Q3.length := by
    intro hcx_ge; by_contra h0; have hnil : Q3 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hbr; simp only [List.map_nil, List.sum_nil, zero_add] at hbr
    rcases hbr with hle | hno
    · omega
    · have hx_leB : cost x ≤ (t - M) + q - 1 := by
        rw [hP1_cons] at hP1_eq; simp at hP1_eq; clear * - hP1_eq hpq; omega
      exact hno ⟨by simp only [List.length_nil]; clear * - hq3; omega, hx_leB⟩
  have hcnt_lb : ∀ (B : ℕ), B ≤ cost x → 1 ≤ Q3.length →
      let m := Q1.length + Q3.length + 1
      3 ≤ m ∧ m * B + 2 * (M - 1 - m - cl_len) + K0 ≤ 3 * (t - M) + 2 * M - 2 := by
    intro B hB hQ3ne m
    have hm3 : 3 ≤ m := by dsimp only [m]; omega
    have hsub : (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({x} : Multiset (Fin (M - 1))) ≤ (nt : Multiset (Fin (M - 1))) := by
      rw [← hnt_ms, hP1_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      calc (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({x} : Multiset (Fin (M - 1)))
          = ({x} : Multiset (Fin (M - 1))) + (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) := by abel
        _ ≤ ({x} : Multiset (Fin (M - 1))) + (Q1 : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) :=
            add_le_add le_rfl hQ3_le
    rcases Multiset.le_iff_exists_add.mp hsub with ⟨rem, hrem⟩
    have hrcard : rem.card = M - 1 - m - cl_len := by
      have h1 := congrArg Multiset.card hrem; have h2 := congrArg Multiset.card hnt_ms
      simp at h1 h2; dsimp only [m]; clear * - h1 h2 hpart_len; omega
    have hrem2 : 2 * rem.card ≤ (rem.map cost).sum := by
      have hle : ∀ s : Multiset (Fin (M - 1)), (∀ u ∈ s, 2 ≤ cost u) → 2 * s.card ≤ (s.map cost).sum := by
        intro s; refine Multiset.induction_on s (by simp) (fun a t ih ha => ?_)
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have := ha a (by simp); have := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz)); omega
      exact hle rem (fun u hu => hnt_ge2 u (Multiset.mem_coe.mp (by rw [hrem]; exact Multiset.mem_add.mpr (Or.inr hu))))
    have hQ13_ge : (Q1.length + Q3.length) * B ≤ (Q1.map cost).sum + (Q3.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := (Q1 ++ Q3).map cost) (a := B) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩; exact le_trans hB (hge_x u hu))
      simp [List.map_append, List.sum_append] at h1; exact h1
    have hms_s := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hrem
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hms_s
    have hnt_s : (nt.map cost).sum = (P1_nt.map cost).sum + (P3_nt.map cost).sum := by
      have h := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hnt_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h; exact h.symm
    have hmul_eq : m * B = (Q1.length + Q3.length) * B + B := by dsimp only [m]; rw [Nat.add_mul, one_mul]
    exact ⟨hm3, by clear * - hmul_eq hQ13_ge hB hrem2 hrcard hms_s hnt_s hsum_all hpq hqt hMt1 hM3; omega⟩
  have hcx_le : cost x ≤ (t - M) + K0 := by
    by_contra hgt
    rcases hcnt_lb ((t - M) + K0 + 1) (by omega) (hQ3_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ3_le; rw [hP1_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0 + 1
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_1; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_1 hm_le hMt1 hM3; omega
  have hno_E3b' : ¬ ((t - M) + (q - 1 - (x :: P3_nt).length) = 2 * ((x :: P3_nt).map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad
    have hhc3' := hcost_e (x :: P3_nt)
    have hcx_eq : cost x = (t - M) + K0 ∧ (P3_nt.map W).sum = 0 ∧ (P3_nt.map u1fn).sum = 0 := by
      simp at hhc3' hbad; clear * - hbad hhc3' hP3_eq hcx_le hq3 hMt1; omega
    have hK0_ge2 : cl_len + 2 ≤ K0 := hK0_W0 (by clear * - hW_tot hP1_eq hcx_eq hb1 hc1; omega)
    rcases hcnt_lb ((t - M) + K0) (by omega) (hQ3_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ3_le; rw [hP1_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_ge2; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_ge2 hm_le hMt1 hM3; omega
  have hno_E3a' : ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad; have hhc1' := hcost_e Q1
    have hcx2 : 2 ≤ cost x := hnt_ge2 x (Multiset.mem_coe.mp (by rw [← hnt_ms, hP1_cons]; simp))
    rw [hP1_cons] at hP1_eq; simp at hP1_eq; clear * - hbad hhc1' hP1_eq hcx2 hp2; omega
  exact ⟨Q1, x :: P3_nt, by rw [← hnt_ms, hP1_cons]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel,
    by rw [hP1_cons] at hP1_len; simp at hP1_len; omega,
    by simp; clear * - hP3_2l hP3_eq hK0_1 hq3; omega,
    by rw [hP1_cons] at hP1_sum; simp at hP1_sum; omega,
    by simp; clear * - hP3_eq hcx_le hq3 hMt1; omega, hno_E3a', hno_E3b'⟩


private lemma s5_dm2_W0pos_E3b_ge2 {M p q t K0 W0 b₁ c₁ cl_len : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hK0_1 : cl_len + 1 ≤ K0) (hK0_W0 : 2 ≤ W0 → cl_len + 2 ≤ K0)
    (cost kfn W u1fn : Fin (M - 1) → ℕ) (nt P1_nt P3_nt : List (Fin (M - 1)))
    (hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt) (hnd_nt : nt.Nodup) (hnd3 : P3_nt.Nodup)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hpart_len : P1_nt.length + P3_nt.length + cl_len = M - 1)
    (hW_tot : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (hP3_len : P3_nt.length ≤ q - 1) (hP3_sum : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hrun : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hP3_eq : (P3_nt.map cost).sum = (t - M) + q - 1 ∧ (P3_nt.map W).sum = 0 ∧ (P3_nt.map u1fn).sum = 0)
    (hP1_eq : (P1_nt.map cost).sum + K0 = p - 1)
    (hP1_2l : 2 * P1_nt.length ≤ (P1_nt.map cost).sum)
    (hP3_ge2 : 2 ≤ P3_nt.length) :
    ∃ Q1 Q3 : List (Fin (M - 1)),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      Q1.length ≤ p - 1 ∧ Q3.length ≤ q - 1 ∧
      (Q1.map cost).sum ≤ (t - M) + p - 1 ∧ (Q3.map cost).sum ≤ (t - M) + q - 1 ∧
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
  rcases (s5_twoBin_lighter_last cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      nt [] [] P1_nt P3_nt hnt_pw (by simp) (by simp) hrun).2 (by simp; omega) with
    ⟨y, Q1, Q3, hP3_cons, hQ1_le, hge_y, hbr⟩
  have hQ3_ne : 1 ≤ Q3.length := by rw [hP3_cons] at hP3_ge2; simp at hP3_ge2; omega
  have hQ1_ne_of_gt : (t - M) + K0 ≤ cost y → 1 ≤ Q1.length := by
    intro hcy_ge; by_contra h0; have hnil : Q1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hbr; simp at hbr
    cases hq3c : Q3 with
    | nil => simp [hq3c] at hQ3_ne
    | cons z _ =>
      have hyz_ne : y ≠ z := by rw [hP3_cons, hq3c] at hnd3; exact fun h => (List.nodup_cons.mp hnd3).1 (by simp [h])
      have hmin := s5_dm2_min_two_le_A hM3 hp2 hqt hMt1 (K0 := K0 - cl_len) (n0 := cl_len) rfl cost nt hnd_nt hnt_ge2
        (by have := congrArg Multiset.card hnt_ms; simp at this; clear * - this hpart_len; omega)
        (by have h := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hnt_ms
            simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h; rw [← h]
            clear * - hsum_all hK0_1; omega)
        (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_cons]; simp))
        (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_cons, hq3c]; simp)) hyz_ne
      have hzy := hge_y z (by simp [hq3c])
      have hbr' := hbr (by clear * - hp2; omega)
      clear * - hbr' hmin hzy hp2; omega
  have hcnt_lb : ∀ (B : ℕ), B ≤ cost y → 1 ≤ Q1.length →
      let m := Q1.length + Q3.length + 1
      3 ≤ m ∧ m * B + 2 * (M - 1 - m - cl_len) + K0 ≤ 3 * (t - M) + 2 * M - 2 := by
    intro B hB hQ1ne m
    have hm3 : 3 ≤ m := by dsimp only [m]; omega
    have hsub : (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({y} : Multiset (Fin (M - 1))) ≤ (nt : Multiset (Fin (M - 1))) := by
      rw [← hnt_ms, hP3_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      calc (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({y} : Multiset (Fin (M - 1)))
          = (Q1 : Multiset (Fin (M - 1))) + (({y} : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1)))) := by abel
        _ ≤ (P1_nt : Multiset (Fin (M - 1))) + (({y} : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1)))) :=
            add_le_add hQ1_le le_rfl
    rcases Multiset.le_iff_exists_add.mp hsub with ⟨rem, hrem⟩
    have hrcard : rem.card = M - 1 - m - cl_len := by
      have h1 := congrArg Multiset.card hrem; have h2 := congrArg Multiset.card hnt_ms
      simp at h1 h2; dsimp only [m]; clear * - h1 h2 hpart_len; omega
    have hrem2 : 2 * rem.card ≤ (rem.map cost).sum := by
      have hle : ∀ s : Multiset (Fin (M - 1)), (∀ u ∈ s, 2 ≤ cost u) → 2 * s.card ≤ (s.map cost).sum := by
        intro s; refine Multiset.induction_on s (by simp) (fun a t ih ha => ?_)
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have := ha a (by simp); have := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz)); omega
      exact hle rem (fun u hu => hnt_ge2 u (Multiset.mem_coe.mp (by rw [hrem]; exact Multiset.mem_add.mpr (Or.inr hu))))
    have hQ13_ge : (Q1.length + Q3.length) * B ≤ (Q1.map cost).sum + (Q3.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := (Q1 ++ Q3).map cost) (a := B) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩; exact le_trans hB (hge_y u hu))
      simp [List.map_append, List.sum_append] at h1; exact h1
    have hms_s := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hrem
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hms_s
    have hnt_s : (nt.map cost).sum = (P1_nt.map cost).sum + (P3_nt.map cost).sum := by
      have h := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hnt_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h; exact h.symm
    have hmul_eq : m * B = (Q1.length + Q3.length) * B + B := by dsimp only [m]; rw [Nat.add_mul, one_mul]
    exact ⟨hm3, by clear * - hmul_eq hQ13_ge hB hrem2 hrcard hms_s hnt_s hsum_all hpq hqt hMt1 hM3; omega⟩
  have hcy_le : cost y ≤ (t - M) + K0 := by
    by_contra hgt
    rcases hcnt_lb ((t - M) + K0 + 1) (by omega) (hQ1_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ1_le; rw [hP3_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0 + 1
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_1; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_1 hm_le hMt1 hM3; omega
  have hno_E3a' : ¬ ((t - M) + (p - 1 - (y :: P1_nt).length) = 2 * ((y :: P1_nt).map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad; have hhc1' := hcost_e (y :: P1_nt)
    have hcy_eq : cost y = (t - M) + K0 ∧ (P1_nt.map W).sum = 0 ∧ (P1_nt.map u1fn).sum = 0 := by
      simp at hhc1' hbad; clear * - hbad hhc1' hP1_eq hcy_le hp2 hMt1; omega
    have hK0_ge2 : cl_len + 2 ≤ K0 := hK0_W0 (by clear * - hW_tot hP3_eq hcy_eq hb1 hc1; omega)
    rcases hcnt_lb ((t - M) + K0) (by omega) (hQ1_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ1_le; rw [hP3_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_ge2; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_ge2 hm_le hMt1 hM3; omega
  have hno_E3b' : ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad; have hhc3' := hcost_e Q3
    have hcy2 : 2 ≤ cost y := hnt_ge2 y (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_cons]; simp))
    rw [hP3_cons] at hP3_eq; simp at hP3_eq; clear * - hbad hhc3' hP3_eq hcy2 hq3; omega
  exact ⟨y :: P1_nt, Q3, by rw [← hnt_ms, hP3_cons]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel,
    by simp; clear * - hP1_2l hP1_eq hK0_1 hp2; omega,
    by rw [hP3_cons] at hP3_len; simp at hP3_len; omega,
    by simp; clear * - hP1_eq hcy_le hp2 hMt1; omega,
    by rw [hP3_cons] at hP3_sum; simp at hP3_sum; omega, hno_E3a', hno_E3b'⟩


private lemma s5_dm2_W0pos_E3a_d00pos {M p q t K0 W0 b₁ c₁ cl_len : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hK0_1 : cl_len + 1 ≤ K0) (hK0_W0 : W0 + cl_len ≤ K0)
    (cost kfn D W u1fn : Fin (M - 1) → ℕ) (nt P3_nt : List (Fin (M - 1))) (x : Fin (M - 1))
    (hcost_d : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_ms : (x ::ₘ (P3_nt : Multiset (Fin (M - 1)))) = (nt : Multiset (Fin (M - 1))))
    (hpart_len : 1 + P3_nt.length + cl_len = M - 1)
    (hW_tot : W0 + W x + (P3_nt.map W).sum = b₁ + c₁)
    (hP1_eq : cost x = (t - M) + p - 1 ∧ W x = 0 ∧ u1fn x = 0)
    (hP3_eq : (P3_nt.map cost).sum + K0 = q - 1)
    (hP3_len : P3_nt.length ≤ q - 1) (hP3_2l : 2 * P3_nt.length ≤ (P3_nt.map cost).sum)
    (hE3a : (t - M) + (p - 2) = 2 * kfn x ∧ (t - M) % 2 = 1)
    (h2Dx : 2 * D x ≤ p + q + t - (2 * M + 1)) :
    ∃ Q1 Q3 : List (Fin (M - 1)),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      Q1.length ≤ p - 1 ∧ Q3.length ≤ q - 1 ∧
      (Q1.map cost).sum ≤ (t - M) + p - 1 ∧ (Q3.map cost).sum ≤ (t - M) + q - 1 ∧
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
  have hDx_eq : D x = (t - M) + p - 2 := by have := hcost_d x; clear * - this hP1_eq hp2 hMt1; omega
  have htight : p = 3 ∧ q = t := by
    have hhi1_odd : (p - 2) % 2 = 1 := by clear * - hE3a; omega
    clear * - h2Dx hDx_eq hqt hp2 hhi1_odd hMt1 hM4; omega
  rcases htight with ⟨hp3, hqt_eq⟩
  have hcx_eq : cost x = (t - M) + 2 := by have := hcost_d x; clear * - this hDx_eq hP1_eq hp3; omega
  by_cases hK0_ge3 : 3 ≤ K0 ∨ (2 ≤ K0 ∧ 1 ≤ (P3_nt.map W).sum + (P3_nt.map u1fn).sum)
  · exact ⟨[], x :: P3_nt, by rw [← hnt_ms]; simp, by simp,
      by simp; clear * - hP3_2l hP3_eq hK0_1 hq3; omega,
      by simp, by simp; clear * - hP3_eq hcx_eq hK0_ge3 hq3 hMt1; omega,
      by simp; clear * - hMt1; omega,
      by intro hbad; have hhc3' := hcost_e (x :: P3_nt); simp at hbad hhc3'
         clear * - hbad hhc3' hP3_eq hcx_eq hK0_ge3 hq3 hMt1; omega⟩
  · have hcl0 : cl_len = 0 := by
      by_contra hpos
      have hcl1 : cl_len = 1 := by clear * - hK0_ge3 hK0_1 hpos; omega
      have hK2 : K0 = 2 := by clear * - hK0_ge3 hK0_1 hcl1; omega
      have hW3z : (P3_nt.map W).sum = 0 := by clear * - hK0_ge3 hK2; omega
      have hW0_1 : W0 ≤ 1 := by clear * - hK0_W0 hK2 hcl1; omega
      clear * - hW_tot hP1_eq hW3z hW0_1 hb1 hc1; omega
    have hP3_len_M : P3_nt.length = M - 2 := by clear * - hpart_len hcl0 hM4; omega
    have hP3_ge2 : 2 ≤ P3_nt.length := by clear * - hP3_len_M hM4; omega
    rcases list_exists_min_by P3_nt (by intro h; rw [h] at hP3_ge2; simp at hP3_ge2) cost with ⟨jy, hjy, hmin_y⟩
    let y := P3_nt[jy]'hjy
    have hy_in : y ∈ P3_nt := List.getElem_mem hjy
    have h2cy : P3_nt.length * cost y ≤ (P3_nt.map cost).sum := by
      simpa using list_length_mul_le_sum (L := P3_nt.map cost) (a := cost y) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩; exact hmin_y i hi)
    have hcy_lt : cost y < (t - M) + 2 := by
      by_contra hge
      have hmul1 : (M - 2) * ((t - M) + 2) ≤ P3_nt.length * cost y := by
        rw [hP3_len_M]; exact Nat.mul_le_mul_left (M - 2) (by omega)
      have hmul3 : (M - 2) * (t - M) + 2 * (M - 2) = (M - 2) * ((t - M) + 2) := by
        rw [Nat.mul_comm 2 (M - 2), ← Nat.mul_add]
      have hmul4 : 2 * (t - M) ≤ (M - 2) * (t - M) := Nat.mul_le_mul_right _ (by omega)
      clear * - h2cy hP3_eq hqt_eq hK0_1 hM4 hMt1 hmul1 hmul3 hmul4; omega
    let P3' := P3_nt.erase y
    have hP3_ms : (P3' : Multiset (Fin (M - 1))) + ({y} : Multiset (Fin (M - 1))) = (P3_nt : Multiset (Fin (M - 1))) := by
      dsimp only [P3']; rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add]
      exact Multiset.cons_erase (Multiset.mem_coe.mpr hy_in)
    have hP3'_sum : (P3'.map cost).sum + cost y = (P3_nt.map cost).sum := by
      have h := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP3_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.map_coe, Multiset.sum_coe] at h; exact h
    have hcy_ge2 : 2 ≤ cost y := hnt_ge2 y (Multiset.mem_coe.mp (by rw [← hnt_ms]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy_in)))
    have hP3'_len : P3'.length + 1 = P3_nt.length := by have := congrArg Multiset.card hP3_ms; simp at this; exact this
    exact ⟨[y], x :: P3', by rw [← hnt_ms, ← hP3_ms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; abel,
      by simp; clear * - hp3; omega, by simp; clear * - hP3'_len hP3_len; omega,
      by simp; clear * - hcy_lt hp3; omega, by simp; clear * - hP3'_sum hP3_eq hcx_eq hcy_ge2 hK0_1 hq3 hMt1; omega,
      by intro hbad; have hhc1' := hcost_e [y]; simp at hbad hhc1'; clear * - hbad hhc1' hcy_lt hp3; omega,
      by intro hbad; have hhc3' := hcost_e (x :: P3'); simp at hbad hhc3'
         clear * - hbad hhc3' hP3'_sum hP3_eq hcx_eq hcy_ge2 hK0_1 hP3'_len hP3_len hq3 hMt1; omega⟩


private lemma s5_dm2_W0pos_E3_setup {M p q t b₁ c₁ eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (eb_int ec_int : List ℕ) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0) :
    (∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum) ∧
    (∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum) ∧
    (P1_nt.length + P3_nt.length + cl.length = M - 1) ∧
    (W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁) ∧
    ((P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M)) := by
  have hop_pos := s5_op_df_ge1
  have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
    clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
  have hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum := by
    intro p_pred L; induction L with | nil => simp | cons a r ih =>
      rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
  have hu_sp : ∀ u : Fin (M - 1), 2 * kfn u + u1fn u = D u := fun u => by
    have h1 := (s5_ops_split_le2 ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)).2
    rw [hk_eq u, hu1_eq u, hD_eq u, S5Item.dF, S5Item.dF, ← happ]; exact h1
  have h0_sp : 2 * k0 + u0 = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
    have h1 := (s5_ops_split_le2 ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops) (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)).2
    rw [hk0_eq, hu0_eq, S5Item.dF, S5Item.dF, ← happ]; exact h1
  have hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum := by
    intro L; induction L with | nil => simp | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hcost_def a, ← hu_sp a, ih]; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
    congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
  have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
    congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
  have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
      (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
  have hW_fr : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
    rw [List.map_congr_left (fun u _ => hW_eq u), hadd, hW1, hW2]
  have hD_fr : ((List.finRange (M - 1)).map D).sum =
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
    rw [List.map_congr_left (fun u _ => hD_eq u), hadd]
  have hW_tot : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; omega)
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero, hW_fr] at hp_W
    clear * - hp_W hW0_eq heb_tot hec_tot; omega
  have hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M) := by
    have hcl_c : (cl.map (fun u => D u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hcl_z u hu)
    have hsp_b := s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c := s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hce : ∀ l : List (Fin (M - 1)), (l.map cost).sum = l.length + (l.map (fun u => D u + W u)).sum := by
      intro l; induction l with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, hcost_def a, ih]; omega
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    rw [hcl_c, add_zero, hadd (List.finRange (M - 1)) D W, hD_fr, hW_fr] at hp
    rw [hce P1_nt, hce P3_nt]
    clear * - hp hsp_b hsp_c h0_sp hW0_eq hK0_eq heb_tot hec_tot hsum_f hpart_len hMt1 hp2 hq3 hM3; omega
  exact ⟨hflat_flt, hcost_e, hpart_len, hW_tot, hsum_all⟩


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it



private def mkDummyOp (w : Bool) (x : ℕ) : S5Op :=
  if x ≤ 1 then (if w then S5Op.attachC 2 [] else S5Op.attachW 2 [])
  else if w then S5Op.pairW 2 3 (List.replicate (x - 2) (S5Op.attachC 2 [])) []
  else S5Op.pairC 3 2 (List.replicate (x - 2) (S5Op.attachC 2 [])) []

private lemma mkDummyOp_props (w : Bool) (x : ℕ) (hx : 1 ≤ x) :
    (mkDummyOp w x).isW = w ∧ s5OpValid (mkDummyOp w x) ∧ s5OpDF (mkDummyOp w x) = x ∧
    ∀ y k, mkDummyOp w x ≠ S5Op.partC y k := by
  have hrep_v : ∀ m, s5OpsValid true (List.replicate m (S5Op.attachC 2 [])) := fun m => by
    induction m with | zero => trivial | succ m ih => exact ⟨rfl, ⟨le_rfl, trivial⟩, ih⟩
  have hrep_df : ∀ m, s5OpsDF (List.replicate m (S5Op.attachC 2 [])) = m := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => simp only [List.replicate_succ, s5OpsDF, s5OpDF, add_zero, ih]; omega
  by_cases h1 : x ≤ 1
  · have hx1 : x = 1 := by omega
    subst hx1; cases w <;> simp [mkDummyOp, S5Op.isW, s5OpValid, s5OpsValid, s5OpDF, s5OpsDF]
  · cases w
    · refine ⟨by simp [mkDummyOp, h1, S5Op.isW],
        by simp [mkDummyOp, h1, s5OpValid, s5OpsValid, hrep_v],
        by simp [mkDummyOp, h1, s5OpDF, s5OpsDF, hrep_df]; omega,
        fun y k => by simp [mkDummyOp, h1]⟩
    · refine ⟨by simp [mkDummyOp, h1, S5Op.isW],
        by simp [mkDummyOp, h1, s5OpValid, s5OpsValid, hrep_v],
        by simp [mkDummyOp, h1, s5OpDF, s5OpsDF, hrep_df]; omega,
        fun y k => by simp [mkDummyOp, h1]⟩

private lemma mkDummyOps_props (w : Bool) (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) :
    let ops := xs.map (mkDummyOp w)
    s5OpsValid w ops ∧ ops.map s5OpDF = xs ∧ (∀ op ∈ ops, ∀ y k, op ≠ S5Op.partC y k) := by
  induction xs with
  | nil => exact ⟨trivial, rfl, fun _ h => by simp at h⟩
  | cons x tl ih =>
    rcases ih (fun y hy => hxs y (by simp [hy])) with ⟨hv, hmap, hnp⟩
    rcases mkDummyOp_props w x (hxs x (by simp)) with ⟨hw, hvx, hdfx, hnpx⟩
    refine ⟨⟨hw, hvx, hv⟩, by simp [hdfx, hmap], fun op hop => by
      simp only [List.map_cons, List.mem_cons] at hop
      rcases hop with rfl | htl; exact hnpx; exact hnp op htl⟩

private lemma list_perm_to_equiv {α : Type*} :
    ∀ {L1 L2 : List α} (_hp : L1.Perm L2),
      ∃ σ : Perm (Fin L1.length), ∀ i : Fin L1.length,
        L1[i.val]'i.isLt = L2[(σ i).val]'(_hp.length_eq ▸ (σ i).isLt) := by
  intro L1 L2 hp
  induction hp with
  | nil => exact ⟨1, fun i => Fin.elim0 i⟩
  | @cons x l1 l2 h ih =>
    rcases ih with ⟨σ, hσ⟩
    let σ' : Perm (Fin (l1.length + 1)) :=
      { toFun := Fin.cases 0 (fun i => (σ i).succ)
        invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
        left_inv := fun i => Fin.cases rfl (fun j => by simp) i
        right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
    refine ⟨σ', fun i => Fin.cases rfl (fun j => by
      simpa [σ'] using hσ j) i⟩
  | @swap x y l =>
    let i0 : Fin (l.length + 2) := ⟨0, by omega⟩
    let i1 : Fin (l.length + 2) := ⟨1, by omega⟩
    refine ⟨Equiv.swap i0 i1, fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 => simp [i0, i1]
    | 1 => simp [i0, i1]
    | m + 2 =>
      have hne0 : (⟨m + 2, hk⟩ : Fin (l.length + 2)) ≠ i0 := by simp [i0]
      have hne1 : (⟨m + 2, hk⟩ : Fin (l.length + 2)) ≠ i1 := by simp [i1]
      simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  | @trans l1 l2 l3 h12 h23 ih1 ih2 =>
    rcases ih1 with ⟨σ1, hσ1⟩
    rcases ih2 with ⟨σ2, hσ2⟩
    let e : Fin l1.length ≃ Fin l2.length := finCongr h12.length_eq
    let σ2' : Perm (Fin l1.length) := e.trans (σ2.trans e.symm)
    refine ⟨σ1.trans σ2', fun i => ?_⟩
    have h1 := hσ1 i
    have h2 := hσ2 (e (σ1 i))
    simpa [σ2', e] using h1.trans h2

private lemma list_finRange_filter_to_finset_card {N : ℕ} (P : Fin N → Fin 3) (k : Fin 3) :
    ((List.finRange N).filter (fun u => decide (P u = k))).length = (univ.filter (P · = k)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext u; simp

private lemma list_nodup_filter_mem_iff {N : ℕ} (L : List (Fin N)) (hnd : L.Nodup) (P : Fin N → Fin 3) (k : Fin 3)
    (hiff : ∀ u, P u = k ↔ u ∈ L) :
    L.length = (univ.filter (P · = k)).card ∧
    ∀ (f : Fin N → ℕ), (L.map f).sum = ∑ u ∈ univ.filter (P · = k), f u := by
  have hfe : L.toFinset = univ.filter (P · = k) := by
    ext u; simp [hiff u]
  refine ⟨by rw [← List.toFinset_card_of_nodup hnd, hfe], fun f => ?_⟩
  rw [← Multiset.sum_coe, ← Multiset.map_coe, ← hfe, Finset.sum_eq_multiset_sum, List.toFinset_val, List.dedup_eq_self.mpr hnd]

private lemma card_fin_filter_eq_list_filter_length {α : Type*} {m : ℕ} (L : List α) (hL : L.length = m) (p : α → Bool) :
    (univ.filter (fun i : Fin m => p (L[i.val]'(hL.symm ▸ i.isLt)) = true)).card =
    (L.filter p).length := by
  induction L generalizing m with
  | nil => subst hL; simp
  | cons a tl ih =>
    cases m with
    | zero => simp at hL
    | succ m' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      rw [Finset.card_filter, Fin.sum_univ_succ, List.filter_cons]
      have htail : (∑ i : Fin m', if p ((a :: tl)[i.succ.val]'(by simp [hL])) = true then 1 else 0) =
          (univ.filter (fun i : Fin m' => p (tl[i.val]'(hL.symm ▸ i.isLt)) = true)).card := by
        rw [Finset.card_filter]; rfl
      rw [htail, ih hL]
      cases hp : p a <;> simp [hp, Nat.add_comm]

private lemma list_count_eq_card_fin_filter {α : Type*} [DecidableEq α] {m : ℕ} (L : List α) (hL : L.length = m) (x : α) :
    L.count x = (univ.filter (fun i : Fin m => L[i.val]'(hL.symm ▸ i.isLt) = x)).card := by
  induction L generalizing m with
  | nil => subst hL; simp
  | cons a tl ih =>
    cases m with
    | zero => simp at hL
    | succ m' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
      rw [List.count_cons, Finset.card_filter, Fin.sum_univ_succ]
      have htl : (∑ j : Fin m', if (a :: tl)[j.succ.val]'(by simp [hL]) = x then 1 else 0) =
          (univ.filter (fun j : Fin m' => tl[j.val]'(hL.symm ▸ j.isLt) = x)).card := by
        rw [Finset.card_filter]; rfl
      rw [htl, ← ih hL]
      by_cases hax : a = x <;> simp [hax, Nat.add_comm]


private def S5BoxCert (_d p q t b₁ c₁ d_00 : ℕ) (eb_int ec_int : List ℕ) (b_cur c_in : List S5Item) : Prop :=
  ∀ (n : ℕ) (hbn : b_cur.length = n + 3) (hcn : c_in.length = n + 3)
    (hebn : eb_int.length = n + 2) (hecn : ec_int.length = n + 2),
    ∃ (m : Fin 3 → ℕ) (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin (n + 3) → List (Fin 3)),
      let U k := univ.filter (P · = k)
      let O (s : Bool) (i : Fin (n + 3)) := (if s then b_cur[i.val]'(by omega) else c_in[i.val]'(by omega)).ops.map s5OpDF
      let F k := (U k).card + (U (k + 2)).card + 1 +
        (∑ s : Bool, ∑ i : Fin (n + 3), (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
      (∀ s i, (tg s i).length = (O s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d_00 = 0) ∧
      (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
      ∀ k, (∑ u ∈ U k, (eb_int[u.val]'(by omega) + ec_int[u.val]'(by omega))) ≤ m k + m (k + 1)

private lemma s5_originA1_apply_theta {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2
    d_00 d_start d_end eb0 ec0 : ℕ}
    (_hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (_hM_eq : M = l₁ + l₂ + l₃ - 2) (hd00_ok : l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1 ∨ d_00 = 0)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hb_all : ∀ it ∈ b_cur, it.valid true) (_hc_all : ∀ it ∈ c_in, it.valid false)
    (wOps0 cOps0 : List (S5Op × Fin 3))
    (hw0_map : wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen _hM3; omega)).ops)
    (hc0_map : cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen _hM3; omega)).ops)
    (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3))
    (hwI_map : ∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen u; omega)).ops)
    (hcI_map : ∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen u; omega)).ops)
    (_js _je : Fin (M - 1)) (_d_int eb_int ec_int : List ℕ)
    (_hdil : _d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (_hd_tot : d_00 + d_start + d_end + _d_int.sum = sr)
    (_hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen _hM3; omega)).deg)
    (_hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen _hM3; omega)).deg)
    (_hpt : ∀ i (hi : i < M - 1),
      2 + _d_int[i]'(by clear * - _hdil hi; omega) + (if i = _je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + _d_int[i]'(by clear * - _hdil hi; omega) + (if i = _js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (_heb_tot : eb0 + eb_int.sum = c₁) (_hec_tot : ec0 + ec_int.sum = b₁)
    (_hjs_ne : 0 < d_start → 0 < d_end → _js ≠ _je)
    (P1_0 P2_0 P3_0 : List (Fin (M - 1)))
    (hP1l : P1_0.length = l₁ - 1) (hP2l : P2_0.length = l₂ - 1) (hP3l : P3_0.length = l₃ - 1)
    (hP_ms : (P1_0 : Multiset (Fin (M - 1))) + (P2_0 : Multiset (Fin (M - 1))) +
      (P3_0 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hP1_t : ∀ u ∈ P1_0, (∀ p ∈ wOpsI u, p.2.val = 0 ∨ p.2.val = 1) ∧
      (∀ p ∈ cOpsI u, p.2.val = 0 ∨ p.2.val = 1))
    (hP2_t : ∀ u ∈ P2_0, (∀ p ∈ wOpsI u, p.2.val = 1 ∨ p.2.val = 2) ∧
      (∀ p ∈ cOpsI u, p.2.val = 1 ∨ p.2.val = 2))
    (hP3_t : ∀ u ∈ P3_0, (∀ p ∈ wOpsI u, p.2.val = 2 ∨ p.2.val = 0) ∧
      (∀ p ∈ cOpsI u, p.2.val = 2 ∨ p.2.val = 0))
    (hF0 : (l₁ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t)
    (hF1 : (l₁ + l₂ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p)
    (hF2 : (l₂ + l₃ - 1) +
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q)
    (hE_eq : m0 + m1 + m2 = b₁ + c₁)
    (hW1 : (P1_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m0 + m1)
    (hW2 : (P2_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m1 + m2)
    (hW3 : (P3_0.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum ≤ m2 + m0)
    (_hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  intro n hbn _ _ _
  have hMn : M = n + 3 := hblen.symm.trans hbn
  subst hMn
  change List (Fin (n + 2)) at P1_0 P2_0 P3_0
  change Fin (n + 2) → List (S5Op × Fin 3) at wOpsI cOpsI
  have hnodup_all : ((P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2)))).Nodup := by
    change (P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2))) = (List.finRange (n + 2) : Multiset (Fin (n + 2))) at hP_ms
    rw [hP_ms]; exact Multiset.coe_nodup.mpr (List.nodup_finRange (n + 2))
  have hnd1 : P1_0.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_right _ _ |>.trans (Multiset.le_add_right _ _)) hnodup_all)
  have hnd2 : P2_0.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_left _ _ |>.trans (Multiset.le_add_right _ _)) hnodup_all)
  have hnd3 : P3_0.Nodup := Multiset.coe_nodup.mp (Multiset.nodup_of_le (Multiset.le_add_left _ _) hnodup_all)
  have hdisj12 : ∀ u, u ∈ P1_0 → u ∉ P2_0 := fun u h1 h2 => by
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup_all u
    have h1' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h1); have h2' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h2)
    simp only [Multiset.count_add] at hc; omega
  have hdisj13 : ∀ u, u ∈ P1_0 → u ∉ P3_0 := fun u h1 h3 => by
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup_all u
    have h1' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h1); have h3' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h3)
    simp only [Multiset.count_add] at hc; omega
  have hdisj23 : ∀ u, u ∈ P2_0 → u ∉ P3_0 := fun u h2 h3 => by
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup_all u
    have h2' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h2); have h3' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr h3)
    simp only [Multiset.count_add] at hc; omega
  have hcov : ∀ u : Fin (n + 2), u ∈ P1_0 ∨ u ∈ P2_0 ∨ u ∈ P3_0 := fun u => by
    change (P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2))) = (List.finRange (n + 2) : Multiset (Fin (n + 2))) at hP_ms
    have hm : u ∈ (P1_0 : Multiset (Fin (n + 2))) + (P2_0 : Multiset (Fin (n + 2))) + (P3_0 : Multiset (Fin (n + 2))) := by
      rw [hP_ms]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [Multiset.mem_add, or_assoc] using hm
  let P : Fin (n + 2) → Fin 3 := fun u => if u ∈ P1_0 then 0 else if u ∈ P2_0 then 1 else 2
  have hP0 : ∀ u, P u = 0 ↔ u ∈ P1_0 := fun u => by
    dsimp only [P]
    by_cases h1 : u ∈ P1_0
    · simp [h1]
    · by_cases h2 : u ∈ P2_0 <;> simp [h1, h2]
  have hP1 : ∀ u, P u = 1 ↔ u ∈ P2_0 := fun u => by
    dsimp only [P]; split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h2' => absurd h2' (hdisj12 _ h1)⟩
    · simp [h2]
    · simp [h2]
  have hP2 : ∀ u, P u = 2 ↔ u ∈ P3_0 := fun u => by
    dsimp only [P]; split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h3' => absurd h3' (hdisj13 _ h1)⟩
    · exact ⟨fun h => absurd h (by decide), fun h3' => absurd h3' (hdisj23 _ h2)⟩
    · exact ⟨fun _ => by rcases hcov u with a | b | c; exact absurd a h1; exact absurd b h2; exact c, fun _ => rfl⟩
  rcases list_nodup_filter_mem_iff P1_0 hnd1 P 0 hP0 with ⟨hU0c, hU0s⟩
  rcases list_nodup_filter_mem_iff P2_0 hnd2 P 1 hP1 with ⟨hU1c, hU1s⟩
  rcases list_nodup_filter_mem_iff P3_0 hnd3 P 2 hP2 with ⟨hU2c, hU2s⟩
  let m : Fin 3 → ℕ := fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2
  let tg : Bool → Fin (n + 3) → List (Fin 3) := fun s i =>
    Fin.cases (if s then wOps0.map Prod.snd else cOps0.map Prod.snd)
      (fun u => if s then (wOpsI u).map Prod.snd else (cOpsI u).map Prod.snd) i
  have hzip_eq : ∀ (L : List (S5Op × Fin 3)) (k : Fin 3),
      (((L.map Prod.fst).map s5OpDF).zip (L.map Prod.snd) |>.map (fun z => if z.2 = k then z.1 else 0)).sum =
      (L.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun L k => by
    induction L with | nil => rfl | cons a tl ih => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih]
  have hsum_face : ∀ k : Fin 3,
      (∑ s : Bool, ∑ i : Fin (n + 3),
        ((((if s then b_cur[i.val]'(by omega) else c_in[i.val]'(by omega)).ops.map s5OpDF).zip (tg s i)).map
          (fun z => if z.2 = k then z.1 else 0)).sum) =
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) := fun k => by
    rw [Fintype.sum_bool, Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 2)]
    have h0w : ((((b_cur[0]'(by omega)).ops.map s5OpDF).zip (tg true 0)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := by
      rw [← hw0_map]; exact hzip_eq wOps0 k
    have h0c : ((((c_in[0]'(by omega)).ops.map s5OpDF).zip (tg false 0)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := by
      rw [← hc0_map]; exact hzip_eq cOps0 k
    have hIw : ∀ u : Fin (n + 2), ((((b_cur[u.val + 1]'(by omega)).ops.map s5OpDF).zip (tg true u.succ)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun u => by
      rw [← hwI_map u]; exact hzip_eq (wOpsI u) k
    have hIc : ∀ u : Fin (n + 2), ((((c_in[u.val + 1]'(by omega)).ops.map s5OpDF).zip (tg false u.succ)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun u => by
      rw [← hcI_map u]; exact hzip_eq (cOpsI u) k
    simp only [↓reduceIte, Bool.false_eq_true, Fin.val_zero, Fin.val_succ, h0w, h0c, hIw, hIc]
    omega
  have hF0' : (l₁ + l₃ - 1) + (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum) + m0 = t := hF0
  have hF1' : (l₁ + l₂ - 1) + (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum) + m1 = p := hF1
  have hF2' : (l₂ + l₃ - 1) + (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum) + m2 = q := hF2
  refine ⟨m, P, tg, ?_, ?_, ?_, by simp [Fin.sum_univ_three, m, hE_eq], ?_, ?_, ?_, ?_⟩
  · intro s i; refine Fin.cases ?_ ?_ i
    · cases s <;> simp [tg, ← hw0_map, ← hc0_map]
    · intro u; cases s <;> simp [tg, ← hwI_map u, ← hcI_map u]
  · rcases hd00_ok with h1 | h2 | h3 | h4
    · exact Or.inl (by rw [← hU0c, hP1l]; omega)
    · exact Or.inr (Or.inl (by rw [← hU1c, hP2l]; omega))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hU2c, hP3l]; omega)))
    · exact Or.inr (Or.inr (Or.inr h4))
  · intro s u f hf
    dsimp only [tg] at hf; simp only [Fin.cases_succ] at hf
    rcases hcov u with h1 | h2 | h3
    · rw [(hP0 u).mpr h1]; intro heq; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_map] at hf <;>
        rcases hf with ⟨z, hz, rfl⟩
      · have := (hP1_t u h1).2 z hz; rw [heq] at this; simp at this
      · have := (hP1_t u h1).1 z hz; rw [heq] at this; simp at this
    · rw [(hP1 u).mpr h2]; intro heq; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_map] at hf <;>
        rcases hf with ⟨z, hz, rfl⟩
      · have := (hP2_t u h2).2 z hz; rw [heq] at this; simp at this
      · have := (hP2_t u h2).1 z hz; rw [heq] at this; simp at this
    · rw [(hP2 u).mpr h3]; intro heq; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false, List.mem_map] at hf <;>
        rcases hf with ⟨z, hz, rfl⟩
      · have := (hP3_t u h3).2 z hz; rw [heq] at this; simp at this
      · have := (hP3_t u h3).1 z hz; rw [heq] at this; simp at this
  · dsimp only; simp only [zero_add]; rw [← hU0c, ← hU2c, hP1l, hP3l, hsum_face 0]; dsimp only [m]; clear * - hl1 hl3 hF0'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU1c, ← hU0c, hP2l, hP1l, hsum_face 1]; dsimp only [m]; clear * - hl1 hl2 hF1'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU2c, ← hU1c, hP3l, hP2l, hsum_face 2]; dsimp only [m]; clear * - hl2 hl3 hF2'; omega
  · intro k; fin_cases k
    · simpa [m] using hU0s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW1
    · simpa [m] using hU1s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW2
    · simpa [m] using hU2s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW3


private lemma s5_originA1_M4_sym {d t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (ht5 : 5 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = 4) (hclen : c_in.length = 4)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin 3) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = 3) (hebl : eb_int.length = 3) (hecl : ec_int.length = 3)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg)
    (hpt : ∀ i (hi : i < 3),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hdom_d00 : 0 < d_00 → ∀ i (hi : i < 3), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0)
    (hO0_z : (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF = 0)
    (hW0_z : eb0 + ec0 = 0)
    (hcost : ∀ u : Fin 3,
      1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = t - 2)
    (hd : d = t + t + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d t t t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  have hd00_z : d_00 = 0 := by
    by_contra hpos
    have h0 := hdom_d00 (by omega) 0 (by decide)
    have h1 := hdom_d00 (by omega) 1 (by decide)
    have h2 := hdom_d00 (by omega) 2 (by decide)
    rcases List.length_eq_three.mp hebl with ⟨a0, a1, a2, ha⟩
    rcases List.length_eq_three.mp hecl with ⟨b0', b1', b2', hb⟩
    simp [ha, hb] at h0 h1 h2 heb_tot hec_tot
    clear * - h0 h1 h2 heb_tot hec_tot hW0_z hb1 hc1; omega
  have hnil_of_dF0 : ∀ (side : Bool) (it : S5Item), it.valid side → it.dF = 0 → it.ops = [] := by
    intro side it hv hd0
    cases h : it.ops with
    | nil => rfl
    | cons op r =>
      exfalso
      have hopv : s5OpValid op := by have := hv.2; rw [h] at this; exact this.2.1
      have hpos : 1 ≤ s5OpDF op := by
        cases op with
        | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
        | loop12 _ => simp [s5OpDF]; omega
        | pairW _ _ _ _ => simp [s5OpDF]; omega
        | attachC _ _ => simp [s5OpDF]
        | pairC _ _ _ _ => simp [s5OpDF]; omega
        | attachW _ _ => simp [s5OpDF]
        | b2c1 _ => simp [s5OpDF]; omega
      simp [S5Item.dF, h, s5OpsDF] at hd0; omega
  have hb0_ops : (b_cur[0]'(by omega)).ops = [] :=
    hnil_of_dF0 true _ (hb_all _ (List.getElem_mem _)) (by omega)
  have hc0_ops : (c_in[0]'(by omega)).ops = [] :=
    hnil_of_dF0 false _ (hc_all _ (List.getElem_mem _)) (by omega)
  let wOpsI : Fin 3 → List (S5Op × Fin 3) := fun u => (b_cur[u.val + 1]'(by omega)).ops.map (fun op => (op, u))
  let cOpsI : Fin 3 → List (S5Op × Fin 3) := fun u => (c_in[u.val + 1]'(by omega)).ops.map (fun op => (op, u))
  let m0 := eb_int[0]'(by omega) + ec_int[0]'(by omega)
  let m1 := eb_int[1]'(by omega) + ec_int[1]'(by omega)
  let m2 := eb_int[2]'(by omega) + ec_int[2]'(by omega)
  have hmap_op : ∀ (L : List S5Op) (u f : Fin 3),
      ((L.map (fun op => (op, u))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if u = f then s5OpsDF L else 0 := by
    intro L u f; induction L with
    | nil => simp [s5OpsDF]
    | cons op r ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
  have hW_sum : m0 + m1 + m2 = b₁ + c₁ := by
    rcases List.length_eq_three.mp hebl with ⟨a0, a1, a2, ha⟩
    rcases List.length_eq_three.mp hecl with ⟨b0', b1', b2', hb⟩
    dsimp only [m0, m1, m2]; simp [ha, hb] at heb_tot hec_tot ⊢
    clear * - heb_tot hec_tot hW0_z; omega
  have hPms : (([⟨0, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) +
      (([⟨1, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) +
      (([⟨2, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) =
      (List.finRange 3 : Multiset (Fin 3)) := by decide
  have hF_eval : ∀ f : Fin 3,
      (∑ u : Fin 3, ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin 3, ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) =
      (b_cur[f.val + 1]'(by omega)).dF + (c_in[f.val + 1]'(by omega)).dF := by
    intro f; dsimp only [wOpsI, cOpsI, S5Item.dF]
    simp_rw [hmap_op]; simp
  exact s5_originA1_apply_theta (l₁ := 2) (l₂ := 2) (l₃ := 2) (m0 := m0) (m1 := m1) (m2 := m2)
    (by decide) (by decide) (by decide) (by decide) rfl (Or.inr (Or.inr (Or.inr hd00_z)))
    b_cur c_in hblen hclen hb_all hc_all [] [] (by simp [hb0_ops]) (by simp [hc0_ops])
    wOpsI cOpsI (fun u => by simp [wOpsI, Function.comp_def]) (fun u => by simp [cOpsI, Function.comp_def])
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    [⟨0, by decide⟩] [⟨1, by decide⟩] [⟨2, by decide⟩] rfl rfl rfl hPms
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h0 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) =
            (b_cur[1]'(by omega)).dF + (c_in[1]'(by omega)).dF := hF_eval 0
        have hc0 := hcost 0; simp only [Fin.val_zero, zero_add] at hc0; dsimp only [m0] at *
        clear * - h0 hc0 ht5; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h1 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
            (b_cur[2]'(by omega)).dF + (c_in[2]'(by omega)).dF := hF_eval 1
        have hc1' := hcost 1; simp only [Fin.val_one, Nat.reduceAdd] at hc1'; dsimp only [m1] at *
        clear * - h1 hc1' ht5; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h2 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
            (b_cur[3]'(by omega)).dF + (c_in[3]'(by omega)).dF := hF_eval 2
        have hc2 := hcost 2; simp only [Fin.val_two, Nat.reduceAdd] at hc2; dsimp only [m2] at *
        clear * - h2 hc2 ht5; omega)
    hW_sum
    (by simp [m0]) (by simp [m1]) (by simp [m2]) hd


private lemma s5_originA1_box_apply {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0_fst : (pl0.map Prod.fst : Multiset S5Op) =
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fst : (pl1.map Prod.fst : Multiset S5Op) =
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl3_fst : (pl3.map Prod.fst : Multiset S5Op) =
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fac : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_fac : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hF0_lo : (t - M) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hF0_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ t - M)
    (hF1_lo : (p - 1 - P1_nt.length) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hF1_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1_nt.length)
    (hF2_lo : (q - 1 - P3_nt.length) - ((eb0 + ec0) +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hF2_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3_nt.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  have hop_pos := s5_op_df_ge1
  have hsplit_ops := s5_ops_split_2_1
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let u0L := ops0_all.filter (fun op => decide (s5OpDF op = 1))
  let u1L := ops1_all.filter (fun op => decide (s5OpDF op = 1))
  let u3L := ops3_all.filter (fun op => decide (s5OpDF op = 1))
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
  let F0 := (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum
  let F1 := (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum
  let F2 := (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum
  have hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [] := by
    intro u hu
    have hz := hcl_z u hu
    constructor
    · cases h : (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos true _ (hb_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
    · cases h : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos false _ (hc_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
  have hW_tot : W0 + W1 + W3 = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hfr_W : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
      have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
      have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2]
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero, hfr_W] at hp_W
    dsimp only [W0, W1, W3]; clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hflat_df : ∀ L : List (List S5Op), s5OpsDF L.flatten = (L.map s5OpsDF).sum := by
      clear * - ; intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
        simp only [List.flatten_cons, List.map_cons, List.sum_cons, ← ih]
        induction a with | nil => simp [s5OpsDF] | cons x xs ihx => simp [s5OpsDF, ihx]; omega
    have happ_df : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := happ_df _ _
    have h1 : s5OpsDF ops1_all = (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
      dsimp only [ops1_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have h3 : s5OpsDF ops3_all = (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
      dsimp only [ops3_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    rw [h0, h1, h3]; clear * - hp_D hsp_b hsp_c; omega
  have hsum_pl3 : ∀ L : List (S5Op × Fin 3),
      (L.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = ((L.map Prod.fst).map s5OpDF).sum := by
    clear * - ; intro L; induction L with | nil => simp | cons a r ih =>
      rcases a with ⟨op, f⟩; simp only [List.map_cons, List.sum_cons]
      have h012 : (if f = 0 then s5OpDF op else 0) + (if f = 1 then s5OpDF op else 0) +
          (if f = 2 then s5OpDF op else 0) = s5OpDF op := by fin_cases f <;> simp
      linarith only [ih, h012]
  have hpl1_z2 : (pl1.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hpl1_fac z hz with h | h <;> simp [h])
  have hpl3_z1 : (pl3.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
      rcases hpl3_fac z hz with h | h <;> simp [h])
  have hsp0 := hsplit_ops ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp1 := hsplit_ops ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp3 := hsplit_ops ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩
    rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h
    · exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    · exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hF_tot : F0 + F1 + F2 + u0L.length + u1L.length + u3L.length = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have h0 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl0_fst
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl1_fst
    have h3 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl3_fst
    simp only [Multiset.map_coe, Multiset.sum_coe] at h0 h1 h3
    have hs0 := hsum_pl3 pl0; have hs1 := hsum_pl3 pl1; have hs3 := hsum_pl3 pl3
    rw [hpl1_z2, add_zero] at hs1; rw [hpl3_z1, add_zero] at hs3
    dsimp only [F0, F1, F2, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all] at *
    clear * - h0 h1 h3 hs0 hs1 hs3 hsp0 hsp1 hsp3 hD_tot; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  rcases s5_hall3_tokens_1_clean (hi0 := t - M) (hi1 := p - 1 - P1_nt.length)
      (hi2 := q - 1 - P3_nt.length) (F0 := F0) (F1 := F1) (F2 := F2) (D_gt1 := F0 + F1 + F2)
      (W0 := W0) (W1 := W1) (W3 := W3) (u0 := u0L.length) (u1 := u1L.length) (u3 := u3L.length)
      (n0 := cl.length) rfl
      (by clear * - hsum_f hF_tot hW_tot hpart_len hMt1 hP1_len hP3_len hp2 hq3 hM3; omega)
      hF0_hi hF1_hi hF2_hi
      (by clear * - hF0_lo; dsimp only [F0, W0, W1, W3, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all, W]; omega)
      (by clear * - hF1_lo; dsimp only [F1, W0, W1, u0L, u1L, ops0_all, ops1_all, W]; omega)
      (by clear * - hF2_lo; dsimp only [F2, W0, W3, u0L, u3L, ops0_all, ops3_all, W]; omega) with
    ⟨n0_1, n0_3, m0, m1, m2, a0, a1, a2, b0', b1', c0', c2',
      hn0_sum, hm_sum, hW1_le, hW3_le, ha_sum, hb_sum, hc_sum, hF0_eq, hF1_eq, hF2_eq⟩
  rcases s5_assign_1ops_3 u0L (fun op hop => by simpa using (List.mem_filter.mp hop).2) ha_sum with
    ⟨pl0_1, hpl01_fst, h01_0, h01_1, h01_2⟩
  rcases s5_assign_1ops_2 u1L 0 1 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hb_sum with
    ⟨pl1_1, hpl11_fst, hpl11_fac, h11_0, h11_1, h11_other⟩
  rcases s5_assign_1ops_2 u3L 0 2 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hc_sum with
    ⟨pl3_1, hpl31_fst, hpl31_fac, h31_0, h31_2, h31_other⟩
  have hbag0_fst : ((pl0 ++ pl0_1).map Prod.fst : Multiset S5Op) = (ops0_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl0_fst, hpl01_fst]; exact hsp0.1
  have hbag1_fst : ((pl1 ++ pl1_1).map Prod.fst : Multiset S5Op) = (ops1_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl1_fst, hpl11_fst]; exact hsp1.1
  have hbag3_fst : ((pl3 ++ pl3_1).map Prod.fst : Multiset S5Op) = (ops3_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl3_fst, hpl31_fst]; exact hsp3.1
  rcases s5_box_l1_split_ops hM3 b_cur c_in hblen hclen P1_nt P3_nt cl hpart hcl_ops_nil
      (pl0 ++ pl0_1) (pl1 ++ pl1_1) (pl3 ++ pl3_1) hbag0_fst hbag1_fst hbag3_fst
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl1_fac p h; exact hpl11_fac p h)
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl3_fac p h; exact hpl31_fac p h) with
    ⟨wOps0, cOps0, wOpsI, cOpsI, hw0_fst, hc0_fst, hwI_fst, hcI_fst, hP1_fac, hP3_fac, hcl_opsI,
     hsum_face_0, hsum_face_I⟩
  let cl1 := cl.take n0_1; let cl3 := cl.drop n0_1
  let P1 := P1_nt ++ cl1; let P3 := P3_nt ++ cl3
  have hcl1_len : cl1.length = n0_1 := by simp [cl1]; clear * - hn0_sum; omega
  have hcl3_len : cl3.length = n0_3 := by simp [cl3]; clear * - hn0_sum; omega
  have hPms : (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hsp : (cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))) = (cl : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add, List.take_append_drop]
    dsimp only [P1, P3]
    calc _ = (P1_nt : Multiset _) + (P3_nt : Multiset _) + ((cl1 : Multiset _) + (cl3 : Multiset _)) := by
          simp only [← Multiset.coe_add]; abel
      _ = _ := by rw [hsp]; exact hpart
  have hP13_len : P1.length + P3.length = M - 1 := by
    have := congrArg Multiset.card hPms; simp at this; clear * - this; omega
  have hcl_W_fn : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, u ∈ cl) → (L.map W).sum = 0 := fun L hL =>
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u (hL u hu); dsimp only [W]; clear * - this; omega)
  exact s5_originA1_apply_theta (l₁ := P1.length + 1) (l₂ := 1) (l₃ := P3.length + 1)
    (m0 := m0) (m1 := m1) (m2 := m2) hM3 (by clear * - ; omega) le_rfl (by clear * - ; omega)
    (by clear * - hP13_len hM3; omega) (Or.inr (Or.inl rfl))
    b_cur c_in hblen hclen hb_all hc_all wOps0 cOps0 hw0_fst hc0_fst wOpsI cOpsI hwI_fst hcI_fst
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    P1 [] P3 (by clear * - ; omega) rfl (by clear * - ; omega) (by simpa using hPms)
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | hc1'
      · exact ⟨fun p hp => by rcases (hP1_fac u h1).1 p hp with h | h <;> simp [h],
          fun p hp => by rcases (hP1_fac u h1).2 p hp with h | h <;> simp [h]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_take hc1'); simp [h0.1, h0.2])
    (fun _ h => (List.not_mem_nil h).elim)
    (fun u hu => by
      rcases List.mem_append.mp hu with h3 | hc3'
      · exact ⟨fun p hp => by rcases (hP3_fac u h3).1 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])],
          fun p hp => by rcases (hP3_fac u h3).2 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_drop hc3'); simp [h0.1, h0.2])
    (by have h0 := hsum_face_0 0; have hI := hsum_face_I 0
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_0] at h0; rw [h11_0, h31_0] at hI
        dsimp only [F0] at hF0_eq
        clear * - h0 hI hF0_eq hP13_len hMt1 hM3; omega)
    (by have h0 := hsum_face_0 1; have hI := hsum_face_I 1
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_1] at h0; rw [h11_1, hpl3_z1, h31_other 1 (by decide) (by decide)] at hI
        have hP1l : P1.length = P1_nt.length + n0_1 := by simp [P1, hcl1_len]
        dsimp only [F1] at hF1_eq
        clear * - h0 hI hF1_eq hP1l hP1_len hp2; omega)
    (by have h0 := hsum_face_0 2; have hI := hsum_face_I 2
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_2] at h0; rw [hpl1_z2, h11_other 2 (by decide) (by decide), h31_2] at hI
        have hP3l : P3.length = P3_nt.length + n0_3 := by simp [P3, hcl3_len]
        dsimp only [F2] at hF2_eq
        clear * - h0 hI hF2_eq hP3l hP3_len hq3; omega)
    (by rw [hm_sum]; exact hW_tot)
    (by change (P1.map W).sum ≤ m0 + m1
        simp only [P1, List.map_append, List.sum_append, hcl_W_fn cl1 (fun u hu => List.mem_of_mem_take hu), add_zero]
        exact hW1_le)
    (by simp)
    (by change (P3.map W).sum ≤ m2 + m0
        simp only [P3, List.map_append, List.sum_append, hcl_W_fn cl3 (fun u hu => List.mem_of_mem_drop hu), add_zero]
        exact hW3_le)
    hd


private lemma s5_originA1_box_apply_l2_eq2 {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (h00_ok : d_00 = 0 ∨ M = 3)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1))) (w : Fin (M - 1)) (fw : Fin 3)
    (hfw : fw = 1 ∨ fw = 2)
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + ({w} : Multiset (Fin (M - 1))) +
      (P3_nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_hi : P1_nt.length + 2 + (if fw = 1 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ p)
    (hP3_hi : P3_nt.length + 2 + (if fw = 2 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ q)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0_fst : (pl0.map Prod.fst : Multiset S5Op) =
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fst : (pl1.map Prod.fst : Multiset S5Op) =
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl3_fst : (pl3.map Prod.fst : Multiset S5Op) =
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fac : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_fac : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hF0_lo : (t - M + 1) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hF0_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ t - M + 1)
    (hF1_lo : (p - 2 - P1_nt.length - (if fw = 1 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0)) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hF1_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤
      p - 2 - P1_nt.length - (if fw = 1 then
        (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
        (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0))
    (hF2_lo : (q - 2 - P3_nt.length - (if fw = 2 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0)) - ((eb0 + ec0) +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hF2_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤
      q - 2 - P3_nt.length - (if fw = 2 then
        (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
        (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  have _ := hp2; have _ := hq3
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let Dw := (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF
  let Ww := W w
  let W0 := eb0 + ec0
  let W1 := (P1_nt.map W).sum
  let W3 := (P3_nt.map W).sum
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let u0L := ops0_all.filter (fun op => decide (s5OpDF op = 1))
  let u1L := ops1_all.filter (fun op => decide (s5OpDF op = 1))
  let u3L := ops3_all.filter (fun op => decide (s5OpDF op = 1))
  let F0 := (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum
  let F1 := (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum
  let F2 := (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum
  have hop_pos := s5_op_df_ge1
  have hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [] := by
    intro u hu; have hz := hcl_z u hu
    constructor
    · cases h : (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops with
      | nil => rfl
      | cons op _ => exfalso; have := hop_pos true _ (hb_all _ (List.getElem_mem _)) op (by rw [h]; simp)
                     simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
    · cases h : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops with
      | nil => rfl
      | cons op _ => exfalso; have := hop_pos false _ (hc_all _ (List.getElem_mem _)) op (by rw [h]; simp)
                     simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
  have hsplit_ops := s5_ops_split_2_1
  have hW_tot : W0 + W1 + Ww + W3 = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero] at hp_W
    have hfr_W : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
      have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
      have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2]
    rw [hfr_W] at hp_W; dsimp only [W0, W1, Ww, W3]; clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + Dw + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have hflat : ∀ L : List (Fin (M - 1)),
        s5OpsDF (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten =
        (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
      intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons, happ, ih]; rfl
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := happ _ _
    have h1 := hflat P1_nt; have h3 := hflat P3_nt
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    rw [h0, h1, h3]; dsimp only [Dw]; clear * - hp_D hsp_b hsp_c; omega
  have hsum_pl3 : ∀ L : List (S5Op × Fin 3),
      (L.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (L.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = ((L.map Prod.fst).map s5OpDF).sum := by
    clear * - ; intro L; induction L with | nil => simp | cons a r ih =>
      rcases a with ⟨op, f⟩; simp only [List.map_cons, List.sum_cons]
      have h012 : (if f = 0 then s5OpDF op else 0) + (if f = 1 then s5OpDF op else 0) +
          (if f = 2 then s5OpDF op else 0) = s5OpDF op := by fin_cases f <;> simp
      linarith only [ih, h012]
  have hpl1_z2 : (pl1.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; rcases hpl1_fac z hz with h | h <;> simp [h])
  have hpl3_z1 : (pl3.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; rcases hpl3_fac z hz with h | h <;> simp [h])
  have hsp0 := hsplit_ops ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h; exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp1 := hsplit_ops ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h; exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp3 := hsplit_ops ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h; exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hF_tot : F0 + F1 + F2 + u0L.length + u1L.length + u3L.length + Dw = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have h0 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl0_fst
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl1_fst
    have h3 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl3_fst
    simp only [Multiset.map_coe, Multiset.sum_coe] at h0 h1 h3
    have hs0 := hsum_pl3 pl0; have hs1 := hsum_pl3 pl1; have hs3 := hsum_pl3 pl3
    rw [hpl1_z2, add_zero] at hs1; rw [hpl3_z1, add_zero] at hs3
    dsimp only [F0, F1, F2, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all] at *
    clear * - h0 h1 h3 hs0 hs1 hs3 hsp0 hsp1 hsp3 hD_tot; omega
  have hpart_len : P1_nt.length + 1 + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  let lw1 := if fw = 1 then Dw + Ww else 0
  let lw2 := if fw = 2 then Dw + Ww else 0
  have hlw_sum : lw1 + lw2 = Dw + Ww := by
    dsimp only [lw1, lw2]; rcases hfw with rfl | rfl <;> simp
  rcases s5_hall3_tokens_1_clean (hi0 := t - M + 1) (hi1 := p - 2 - P1_nt.length - lw1)
      (hi2 := q - 2 - P3_nt.length - lw2) (F0 := F0) (F1 := F1) (F2 := F2) (D_gt1 := F0 + F1 + F2)
      (W0 := W0) (W1 := W1) (W3 := W3) (u0 := u0L.length) (u1 := u1L.length) (u3 := u3L.length)
      (n0 := cl.length) rfl
      (by clear * - hsum_f hF_tot hW_tot hpart_len hMt1 hP1_hi hP3_hi hlw_sum hp2 hq3 hM3
          dsimp only [lw1, lw2, Dw, Ww, W] at *; omega)
      hF0_hi (by simpa [lw1, Dw, Ww, W] using hF1_hi) (by simpa [lw2, Dw, Ww, W] using hF2_hi)
      (by clear * - hF0_lo; dsimp only [F0, W0, W1, W3, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all, W]; omega)
      (by clear * - hF1_lo; dsimp only [F1, W0, W1, u0L, u1L, ops0_all, ops1_all, W, lw1, Dw, Ww]; omega)
      (by clear * - hF2_lo; dsimp only [F2, W0, W3, u0L, u3L, ops0_all, ops3_all, W, lw2, Dw, Ww]; omega) with
    ⟨n0_1, n0_3, m0, m1, m2, a0, a1, a2, b0', b1', c0', c2',
      hn0_sum, hm_sum, hW1_le, hW3_le, ha_sum, hb_sum, hc_sum, hF0_eq, hF1_eq, hF2_eq⟩
  rcases s5_assign_1ops_3 u0L (fun op hop => by simpa using (List.mem_filter.mp hop).2) ha_sum with
    ⟨pl0_1, hpl01_fst, h01_0, h01_1, h01_2⟩
  rcases s5_assign_1ops_2 u1L 0 1 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hb_sum with
    ⟨pl1_1, hpl11_fst, hpl11_fac, h11_0, h11_1, h11_other⟩
  rcases s5_assign_1ops_2 u3L 0 2 (by decide) (fun op hop => by simpa using (List.mem_filter.mp hop).2) hc_sum with
    ⟨pl3_1, hpl31_fst, hpl31_fac, h31_0, h31_2, h31_other⟩
  have hbag0_fst : ((pl0 ++ pl0_1).map Prod.fst : Multiset S5Op) = (ops0_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl0_fst, hpl01_fst]; exact hsp0.1
  have hbag1_fst : ((pl1 ++ pl1_1).map Prod.fst : Multiset S5Op) = (ops1_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl1_fst, hpl11_fst]; exact hsp1.1
  have hbag3_fst : ((pl3 ++ pl3_1).map Prod.fst : Multiset S5Op) = (ops3_all : Multiset S5Op) := by
    rw [List.map_append, ← Multiset.coe_add, hpl3_fst, hpl31_fst]; exact hsp3.1
  rcases s5_box_l2_eq2_split_ops hM3 b_cur c_in hblen hclen P1_nt P3_nt cl w fw hpart hcl_ops_nil
      (pl0 ++ pl0_1) (pl1 ++ pl1_1) (pl3 ++ pl3_1) hbag0_fst hbag1_fst hbag3_fst
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl1_fac p h; exact hpl11_fac p h)
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl3_fac p h; exact hpl31_fac p h) with
    ⟨wOps0, cOps0, wOpsI, cOpsI, hw0_fst, hc0_fst, hwI_fst, hcI_fst, hP1_fac, hw_fac, hP3_fac, hcl_opsI,
     hsum_face_0, hsum_face_I⟩
  let cl1 := cl.take n0_1; let cl3 := cl.drop n0_1
  let P1 := P1_nt ++ cl1; let P3 := P3_nt ++ cl3
  have hcl1_len : cl1.length = n0_1 := by simp [cl1]; clear * - hn0_sum; omega
  have hcl3_len : cl3.length = n0_3 := by simp [cl3]; clear * - hn0_sum; omega
  have hPms : (P1 : Multiset (Fin (M - 1))) + (([w] : List (Fin (M - 1))) : Multiset (Fin (M - 1))) +
      (P3 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hsp : (cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))) = (cl : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add, List.take_append_drop]
    dsimp only [P1, P3]; calc _ = (P1_nt : Multiset _) + ({w} : Multiset _) + (P3_nt : Multiset _) +
          ((cl1 : Multiset _) + (cl3 : Multiset _)) := by simp only [← Multiset.coe_add, Multiset.coe_singleton]; abel
      _ = _ := by rw [hsp]; exact hpart
  have hP13_len : P1.length + 1 + P3.length = M - 1 := by
    have := congrArg Multiset.card hPms; simp at this; clear * - this; omega
  have hcl_W_fn : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, u ∈ cl) → (L.map W).sum = 0 := fun L hL =>
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u (hL u hu); dsimp only [W]; clear * - this; omega)
  let m1' := m1 + (if fw = 1 then Ww else 0)
  let m2' := m2 + (if fw = 2 then Ww else 0)
  have h00_th : P1.length + 1 = 1 ∨ (2 : ℕ) = 1 ∨ P3.length + 1 = 1 ∨ d_00 = 0 := by
    rcases h00_ok with hd0 | hM3eq
    · exact Or.inr (Or.inr (Or.inr hd0))
    · have : P1.length = 0 ∨ P3.length = 0 := by clear * - hP13_len hM3eq; omega
      rcases this with h | h; exact Or.inl (by simp [h]); exact Or.inr (Or.inr (Or.inl (by simp [h])))
  exact s5_originA1_apply_theta (l₁ := P1.length + 1) (l₂ := 2) (l₃ := P3.length + 1)
    (m0 := m0) (m1 := m1') (m2 := m2') hM3 (by clear * - ; omega) (by decide) (by clear * - ; omega)
    (by clear * - hP13_len hM3; omega) h00_th
    b_cur c_in hblen hclen hb_all hc_all wOps0 cOps0 hw0_fst hc0_fst
    wOpsI cOpsI hwI_fst hcI_fst js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne P1 [w] P3 (by clear * - ; omega) rfl (by clear * - ; omega) hPms
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | hc1'
      · exact ⟨fun p hp => by rcases (hP1_fac u h1).1 p hp with h | h <;> simp [h],
          fun p hp => by rcases (hP1_fac u h1).2 p hp with h | h <;> simp [h]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_take hc1'); simp [h0.1, h0.2])
    (fun u hu => by simp at hu; subst hu; exact ⟨fun p hp => by rw [hw_fac.1 p hp]; rcases hfw with rfl | rfl <;> simp, fun p hp => by rw [hw_fac.2 p hp]; rcases hfw with rfl | rfl <;> simp⟩)
    (fun u hu => by
      rcases List.mem_append.mp hu with h3 | hc3'
      · exact ⟨fun p hp => by rcases (hP3_fac u h3).1 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])],
          fun p hp => by rcases (hP3_fac u h3).2 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_drop hc3'); simp [h0.1, h0.2])
    (by have h0 := hsum_face_0 0; have hI := hsum_face_I 0
        have hfw0 : fw ≠ 0 := by rcases hfw with rfl | rfl <;> decide
        simp only [List.map_append, List.sum_append, if_neg hfw0, add_zero] at h0 hI
        rw [h01_0] at h0; rw [h11_0, h31_0] at hI
        dsimp only [F0] at hF0_eq; clear * - h0 hI hF0_eq hP13_len hMt1 hM3; omega)
    (by have h0 := hsum_face_0 1; have hI := hsum_face_I 1
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_1] at h0; rw [h11_1, hpl3_z1, h31_other 1 (by decide) (by decide)] at hI
        have hP1l : P1.length = P1_nt.length + n0_1 := by simp [P1, hcl1_len]
        dsimp only [F1, m1', lw1, Dw, Ww, W] at hF1_eq hP1_hi ⊢
        rcases hfw with rfl | rfl <;> (simp at hI hF1_eq hP1_hi ⊢; clear * - h0 hI hF1_eq hP1l hP1_hi hp2; omega))
    (by have h0 := hsum_face_0 2; have hI := hsum_face_I 2
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_2] at h0; rw [hpl1_z2, h11_other 2 (by decide) (by decide), h31_2] at hI
        have hP3l : P3.length = P3_nt.length + n0_3 := by simp [P3, hcl3_len]
        dsimp only [F2, m2', lw2, Dw, Ww, W] at hF2_eq hP3_hi ⊢
        rcases hfw with rfl | rfl <;> (simp at hI hF2_eq hP3_hi ⊢; clear * - h0 hI hF2_eq hP3l hP3_hi hq3; omega))
    (by dsimp only [m1', m2']; rcases hfw with rfl | rfl <;> (simp; clear * - hm_sum hW_tot; omega))
    (by change (P1.map W).sum ≤ m0 + m1'
        simp only [P1, List.map_append, List.sum_append, hcl_W_fn cl1 (fun u hu => List.mem_of_mem_take hu), add_zero]
        dsimp only [m1']; clear * - hW1_le; omega)
    (by change Ww ≤ m1' + m2'
        dsimp only [m1', m2']; rcases hfw with rfl | rfl <;> (simp; clear * - ; omega))
    (by change (P3.map W).sum ≤ m2' + m0
        simp only [P3, List.map_append, List.sum_append, hcl_W_fn cl3 (fun u hu => List.mem_of_mem_drop hu), add_zero]
        dsimp only [m2']; clear * - hW3_le; omega)
    hd


private lemma s5_dm2_apply_part {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_sum : (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hno_par :
      let W : Fin (M - 1) → ℕ := fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
      let ops0 := ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops)
      let ops1 := (P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let ops3 := (P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let k1 := (ops1.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let k3 := (ops3.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let u0 := (ops0.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u1 := (ops1.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u3 := (ops3.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
      let hi0 := t - M; let hi1 := p - 1 - P1_nt.length; let hi2 := q - 1 - P3_nt.length
      ¬ (W0 + W1 + u0 + u1 + cl.length = 0 ∧ hi1 % 2 = 1) ∧
      ¬ (W0 + W3 + u0 + u3 + cl.length = 0 ∧ hi2 % 2 = 1) ∧
      ¬ (hi1 + W0 + W3 + u0 + u3 = 0 ∧ (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧
        (hi2 - (W0 + W3 + u0 + u3 + cl.length)) % 2 = 1) ∧
      ¬ (hi2 + W0 + W1 + u0 + u1 = 0 ∧ (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧
        (hi1 - (W0 + W1 + u0 + u1 + cl.length)) % 2 = 1) ∧
      ¬ (hi0 + hi1 = 2 * k1 ∧ hi0 % 2 = 1) ∧
      ¬ (hi0 + hi2 = 2 * k3 ∧ hi0 % 2 = 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops1 := ops1_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops3 := ops3_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let u0 := (ops0_all.filter (fun op => decide (s5OpDF op = 1))).length
  let u1 := (ops1_all.filter (fun op => decide (s5OpDF op = 1))).length
  let u3 := (ops3_all.filter (fun op => decide (s5OpDF op = 1))).length
  have hop_bd := s5_ops_split_le2
  have hop_pos := s5_op_df_ge1
  have h0b := hop_bd ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
    · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
  have h1b := hop_bd ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h
    · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
    · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
  have h3b := hop_bd ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h
    · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
    · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
  have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
    clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
  have hflat : ∀ L : List (Fin (M - 1)),
      s5OpsDF (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten =
      (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
    intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, happ, ih]; rfl
  have hcost_sp : ∀ L : List (Fin (M - 1)),
      (L.map (fun u => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) + W u)).sum =
      L.length + (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum + (L.map W).sum := by
    intro L; induction L with | nil => simp | cons a r ih => simp [ih]; omega
  have hW_tot : (eb0 + ec0) + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero] at hp_W
    have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2] at hp_W
    clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF :=
      happ _ _
    rw [h0, hflat P1_nt, hflat P3_nt]
    clear * - hp_D hsp_b hsp_c; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  have hB1 : 2 * ops1.length + (P1_nt.map W).sum + u1 ≤ (t - M) + (p - 1 - P1_nt.length) := by
    have hc := hcost_sp P1_nt; have hf := hflat P1_nt; have h1b2 := h1b.2
    dsimp only [W, ops1, u1, ops1_all] at h1b2 hc hf hP1_sum ⊢
    clear * - hP1_sum hc hf h1b2 hP1_len hp2; omega
  have hB3 : 2 * ops3.length + (P3_nt.map W).sum + u3 ≤ (t - M) + (q - 1 - P3_nt.length) := by
    have hc := hcost_sp P3_nt; have hf := hflat P3_nt; have h3b2 := h3b.2
    dsimp only [W, ops3, u3, ops3_all] at h3b2 hc hf hP3_sum ⊢
    clear * - hP3_sum hc hf h3b2 hP3_len hq3; omega
  rcases s5_exact2_cond_of_part (hi0 := t - M) (hi1 := p - 1 - P1_nt.length) (hi2 := q - 1 - P3_nt.length)
      (k0 := ops0.length) (k1 := ops1.length) (k3 := ops3.length)
      (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
      (u0 := u0) (u1 := u1) (u3 := u3) (n0 := cl.length)
      (by clear * - hMt1; omega) (by clear * - hW_tot hb1 hc1; omega)
      (by clear * - hpart_len hMpq hP1_len hP3_len hp2 hq3 hM3; omega)
      (by dsimp only [ops0, ops1, ops3, u0, u1, u3] at h0b h1b h3b ⊢
          clear * - hsum_f hD_tot h0b h1b h3b hW_tot hpart_len hMt1 hP1_len hP3_len hp2 hq3 hM3; omega)
      hB1 hB3 hno_par.1 hno_par.2.1 hno_par.2.2.1 hno_par.2.2.2.1 hno_par.2.2.2.2.1 hno_par.2.2.2.2.2 with
    ⟨hL0, hL1, hL2, hlo, hhi⟩
  rcases s5_place_2ops_exact ops0 ops1 ops3 h0b.1 h1b.1 h3b.1 hL0 hL1 hL2 hlo hhi with
    ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  exact s5_originA1_box_apply hM3 hp2 hq3 hMt1 b_cur c_in hblen hclen hb_all hc_all
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
    P1_nt P3_nt cl hpart hcl_z hP1_len hP3_len pl0 pl1 pl3
    (by rw [hfst0]) (by rw [hfst1]) (by rw [hfst3]) hfac1 hfac3
    h0lo h0hi h1lo h1hi h2lo h2hi hd


private lemma s5_dm2_apply_l2 {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (h00_ok : d_00 = 0 ∨ M = 3)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1))) (w : Fin (M - 1)) (fw : Fin 3) (hfw : fw = 1 ∨ fw = 2)
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + ({w} : Multiset (Fin (M - 1))) +
      (P3_nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_hi : P1_nt.length + 2 + (if fw = 1 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ p)
    (hP3_hi : P3_nt.length + 2 + (if fw = 2 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ q)
    (hcond :
      let W : Fin (M - 1) → ℕ := fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
      let Dw := (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF
      let ops0 := ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops)
      let ops1 := (P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let ops3 := (P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let k0 := (ops0.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let k1 := (ops1.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let k3 := (ops3.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let u0 := (ops0.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u1 := (ops1.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u3 := (ops3.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
      let hi0 := t - M + 1
      let hi1 := p - 2 - P1_nt.length - (if fw = 1 then Dw + W w else 0)
      let hi2 := q - 2 - P3_nt.length - (if fw = 2 then Dw + W w else 0)
      let lo0 := hi0 - (W0 + W1 + W3 + u0 + u1 + u3)
      let lo1 := hi1 - (W0 + W1 + u0 + u1 + cl.length)
      let lo2 := hi2 - (W0 + W3 + u0 + u3 + cl.length)
      (lo0 + 1) / 2 ≤ hi0 / 2 ∧
      (lo1 + 1) / 2 ≤ min (hi1 / 2) (k0 + k1) ∧
      (lo2 + 1) / 2 ≤ min (hi2 / 2) (k0 + k3) ∧
      (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ k0 + k1 + k3 ∧
      k0 + k1 + k3 ≤ hi0 / 2 + min (hi1 / 2) (k0 + k1) + min (hi2 / 2) (k0 + k3))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops1 := ops1_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops3 := ops3_all.filter (fun op => decide (2 ≤ s5OpDF op))
  have hop_pos : ∀ (side : Bool) (it : S5Item), it.valid side → ∀ op ∈ it.ops, 1 ≤ s5OpDF op := by
    intro side it hv op hop
    have hopv := ((s5e1_s5OpsValid_iff side it.ops).mp hv.2 op hop).2
    cases op with
    | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
    | loop12 _ => simp [s5OpDF]; omega | pairW _ _ _ _ => simp [s5OpDF]; omega | attachC _ _ => simp [s5OpDF]
    | pairC _ _ _ _ => simp [s5OpDF]; omega | attachW _ _ => simp [s5OpDF] | b2c1 _ => simp [s5OpDF]; omega
  have h2eq : ∀ (L : List S5Op), (∀ op ∈ L, s5OpDF op ≤ 2) →
      ∀ op ∈ L.filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2 := fun L hL op hop => by
    have h := List.mem_filter.mp hop; have := hL op h.1; simp at h; omega
  have h0b := h2eq ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h; exact h2_b _ (List.getElem_mem _) op h; exact h2_c _ (List.getElem_mem _) op h)
  have h1b := h2eq ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h; exact h2_b _ (List.getElem_mem _) op h; exact h2_c _ (List.getElem_mem _) op h)
  have h3b := h2eq ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h; exact h2_b _ (List.getElem_mem _) op h; exact h2_c _ (List.getElem_mem _) op h)
  rcases hcond with ⟨hL0, hL1, hL2, hlo, hhi⟩
  rcases s5_place_2ops_exact ops0 ops1 ops3 h0b h1b h3b hL0 hL1 hL2 hlo hhi with
    ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  exact s5_originA1_box_apply_l2_eq2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
    P1_nt P3_nt cl w fw hfw hpart hcl_z hP1_hi hP3_hi pl0 pl1 pl3
    (by rw [hfst0]) (by rw [hfst1]) (by rw [hfst3]) hfac1 hfac3
    h0lo h0hi h1lo h1hi h2lo h2hi hd


private lemma s5_dm2_W0z_side_repair {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (h00_ok : d_00 = 0 ∨ M = 3)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hnt_ge2 : ∀ u ∈ P1_nt ++ P3_nt, 1 ≤ (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_sum : (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hW0z : eb0 + ec0 = 0)
    (hu0z : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0)
    (hsep : (∃ y1 y2 : Fin (M - 1), y1 ∈ P3_nt ∧ y2 ∈ P3_nt ∧ y1 ≠ y2 ∧
      1 ≤ (eb_int[y1.val]'(hebl.symm ▸ y1.isLt) + ec_int[y1.val]'(hecl.symm ▸ y1.isLt)) +
        (((b_cur[y1.val + 1]'(s5_lt_succ_len hblen y1.isLt)).ops ++ (c_in[y1.val + 1]'(s5_lt_succ_len hclen y1.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
      1 ≤ (eb_int[y2.val]'(hebl.symm ▸ y2.isLt) + ec_int[y2.val]'(hecl.symm ▸ y2.isLt)) +
        (((b_cur[y2.val + 1]'(s5_lt_succ_len hblen y2.isLt)).ops ++ (c_in[y2.val + 1]'(s5_lt_succ_len hclen y2.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length) ∨
      (∃ x1 x2 : Fin (M - 1), x1 ∈ P1_nt ∧ x2 ∈ P1_nt ∧ x1 ≠ x2 ∧
      1 ≤ (eb_int[x1.val]'(hebl.symm ▸ x1.isLt) + ec_int[x1.val]'(hecl.symm ▸ x1.isLt)) +
        (((b_cur[x1.val + 1]'(s5_lt_succ_len hblen x1.isLt)).ops ++ (c_in[x1.val + 1]'(s5_lt_succ_len hclen x1.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
      1 ≤ (eb_int[x2.val]'(hebl.symm ▸ x2.isLt) + ec_int[x2.val]'(hecl.symm ▸ x2.isLt)) +
        (((b_cur[x2.val + 1]'(s5_lt_succ_len hblen x2.isLt)).ops ++ (c_in[x2.val + 1]'(s5_lt_succ_len hclen x2.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let D : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF
  let cost : Fin (M - 1) → ℕ := fun u => 1 + D u + W u
  let u1fn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  let kfn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length
  let ops0 := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let k0 := (ops0.filter (fun op => decide (2 ≤ s5OpDF op))).length
  have hop_pos := s5_op_df_ge1
  have hflt_sp : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      2 * (L.filter (fun op => decide (2 ≤ s5OpDF op))).length +
        (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := fun L hL =>
    (s5_ops_split_le2 L hL).2
  have hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter p_pred).length)).sum := by
    intro p_pred L; induction L with | nil => simp | cons a r ih =>
      rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
  have hu_sp : ∀ u : Fin (M - 1), 2 * kfn u + u1fn u = D u := fun u => by
    have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h1 := hflt_sp ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
    dsimp only [kfn, u1fn, D]; rw [S5Item.dF, S5Item.dF, ← happ]; exact h1
  have h0_sp : 2 * k0 = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
    have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h1 := hflt_sp ops0 (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
    dsimp only [ops0] at hu0z h1; dsimp only [k0, ops0]; rw [hu0z, add_zero, happ] at h1; exact h1
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  have hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + cl.length + 2 * k0 = (p - 1) + (q - 1) + (t - M) := by
    have hcl_c : (cl.map (fun u => D u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hcl_z u hu)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hce : ∀ l : List (Fin (M - 1)), (l.map cost).sum = l.length + (l.map (fun u => D u + W u)).sum := by
      intro l; induction l with | nil => simp | cons a r ih => simp [cost, ih]; omega
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    rw [hcl_c, add_zero, hadd (List.finRange (M - 1)) D W,
      hadd (List.finRange (M - 1)) (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF) (fun u => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF),
      hadd (List.finRange (M - 1)) (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt)) (fun u => ec_int[u.val]'(hecl.symm ▸ u.isLt)),
      hW1, hW2] at hp
    rw [hce P1_nt, hce P3_nt]
    clear * - hp hsp_b hsp_c h0_sp heb_tot hec_tot hW0z hsum_f hpart_len hMt1 hp2 hq3 hM3; omega
  have hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum := by
    intro L; induction L with | nil => simp | cons a r ih => simp [cost, ← hu_sp a, ih]; omega
  by_cases hok0 :
      ¬ (eb0 + ec0 + (P1_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + cl.length = 0 ∧ (p - 1 - P1_nt.length) % 2 = 1) ∧
      ¬ (eb0 + ec0 + (P3_nt.map W).sum + 0 + (P3_nt.map u1fn).sum + cl.length = 0 ∧ (q - 1 - P3_nt.length) % 2 = 1) ∧
      ¬ ((p - 1 - P1_nt.length) + (eb0 + ec0) + (P3_nt.map W).sum + 0 + (P3_nt.map u1fn).sum = 0 ∧
        ((t - M) - (eb0 + ec0 + (P1_nt.map W).sum + (P3_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + (P3_nt.map u1fn).sum)) % 2 = 1 ∧
        ((q - 1 - P3_nt.length) - (eb0 + ec0 + (P3_nt.map W).sum + 0 + (P3_nt.map u1fn).sum + cl.length)) % 2 = 1) ∧
      ¬ ((q - 1 - P3_nt.length) + (eb0 + ec0) + (P1_nt.map W).sum + 0 + (P1_nt.map u1fn).sum = 0 ∧
        ((t - M) - (eb0 + ec0 + (P1_nt.map W).sum + (P3_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + (P3_nt.map u1fn).sum)) % 2 = 1 ∧
        ((p - 1 - P1_nt.length) - (eb0 + ec0 + (P1_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + cl.length)) % 2 = 1) ∧
      ¬ ((t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1)
  · exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
      P1_nt P3_nt cl hpart hcl_z hP1_len hP3_len hP1_sum hP3_sum
      (by simpa only [hflat_flt, hu0z] using hok0) hd
  · have hW13_sum : (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ := by
      have h1 := hcost_e P1_nt; have h3 := hcost_e P3_nt
      have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
      have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; omega)
      have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
      have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [hcl_W, add_zero, show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, hW1, hW2] at hp_W
      clear * - hp_W heb_tot hec_tot hW0z; omega
    have hwu_both_ok : ∀ (Q1 Q3 : List (Fin (M - 1))),
        1 ≤ (Q1.map W).sum + (Q1.map u1fn).sum → 1 ≤ (Q3.map W).sum + (Q3.map u1fn).sum →
        (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
        Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
        ¬ (eb0 + ec0 + (Q1.map W).sum + 0 + (Q1.map u1fn).sum + cl.length = 0 ∧ (p - 1 - Q1.length) % 2 = 1) ∧
        ¬ (eb0 + ec0 + (Q3.map W).sum + 0 + (Q3.map u1fn).sum + cl.length = 0 ∧ (q - 1 - Q3.length) % 2 = 1) ∧
        ¬ ((p - 1 - Q1.length) + (eb0 + ec0) + (Q3.map W).sum + 0 + (Q3.map u1fn).sum = 0 ∧
          ((t - M) - (eb0 + ec0 + (Q1.map W).sum + (Q3.map W).sum + 0 + (Q1.map u1fn).sum + (Q3.map u1fn).sum)) % 2 = 1 ∧
          ((q - 1 - Q3.length) - (eb0 + ec0 + (Q3.map W).sum + 0 + (Q3.map u1fn).sum + cl.length)) % 2 = 1) ∧
        ¬ ((q - 1 - Q3.length) + (eb0 + ec0) + (Q1.map W).sum + 0 + (Q1.map u1fn).sum = 0 ∧
          ((t - M) - (eb0 + ec0 + (Q1.map W).sum + (Q3.map W).sum + 0 + (Q1.map u1fn).sum + (Q3.map u1fn).sum)) % 2 = 1 ∧
          ((p - 1 - Q1.length) - (eb0 + ec0 + (Q1.map W).sum + 0 + (Q1.map u1fn).sum + cl.length)) % 2 = 1) ∧
        ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
        ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
      intro Q1 Q3 hq1 hq3' hs1 hs3 hl1 hl3
      have hc1' := hcost_e Q1; have hc3' := hcost_e Q3
      refine ⟨by clear * - hq1; omega, by clear * - hq3'; omega, by clear * - hq3'; omega, by clear * - hq1; omega, ?_, ?_⟩ <;>
        (clear * - hq1 hq3' hs1 hs3 hl1 hl3 hc1' hc3' hp2 hq3; omega)
    have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
      (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
    have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
    have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
    have hP1_sum' : (P1_nt.map cost).sum ≤ (t - M) + p - 1 := hP1_sum
    have hP3_sum' : (P3_nt.map cost).sum ≤ (t - M) + q - 1 := hP3_sum
    have hW0_eq0 : eb0 + ec0 = 0 := by clear * - hW0z; omega
    rcases hsep with ⟨y1, y2, hy1, hy2, hyne, hwu1, hwu2⟩ | ⟨x1, x2, hx1, hx2, hxne, hwu1, hwu2⟩
    · have hwu3_ge2 : 2 ≤ (P3_nt.map W).sum + (P3_nt.map u1fn).sum := by
        have hle : (y1 ::ₘ {y2} : Multiset (Fin (M - 1))) ≤ (P3_nt : Multiset (Fin (M - 1))) := by
          rw [Multiset.le_iff_count]; intro u
          by_cases h1 : u = y1
          · subst h1; simp [hyne]; exact hy1
          · by_cases h2 : u = y2
            · subst h2; simp [Ne.symm hyne]; exact hy2
            · simp [h1, h2]
        rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := fun u => W u + u1fn u) hle) with ⟨rem, hrem⟩
        have hs := congrArg Multiset.sum hrem
        have hadd : ∀ l : List (Fin (M - 1)), (l.map (fun u => W u + u1fn u)).sum = (l.map W).sum + (l.map u1fn).sum := by
          intro l; induction l with | nil => simp | cons a r ih => simp [ih]; omega
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_cons,
          Multiset.sum_singleton, Multiset.map_coe, Multiset.sum_coe] at hs
        rw [hadd] at hs
        have h1' : 1 ≤ W y1 + u1fn y1 := hwu1
        have h2' : 1 ≤ W y2 + u1fn y2 := hwu2
        clear * - h1' h2' hs; omega
      have hwu1_z : (P1_nt.map W).sum + (P1_nt.map u1fn).sum = 0 := by
        by_contra hpos
        exact hok0 (hwu_both_ok P1_nt P3_nt (by omega) (by omega) hP1_sum hP3_sum hP1_len hP3_len)
      have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by
        by_contra h0
        have heq0 : p - 1 - P1_nt.length = 0 := by omega
        have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
        have hP3_sum' : (P3_nt.map cost).sum ≤ (t - M) + q - 1 := hP3_sum
        apply hok0
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · clear * - heq0; omega
        · clear * - hwu3_ge2 hP3_sum' hP3_len hhc3 hq3; omega
      let w := if cost y1 ≤ cost y2 then y1 else y2
      let w_oth := if cost y1 ≤ cost y2 then y2 else y1
      have hw_in : w ∈ P3_nt := by dsimp only [w]; split_ifs <;> assumption
      have hwo_in : w_oth ∈ P3_nt := by dsimp only [w_oth]; split_ifs <;> assumption
      have hw_ne : w ≠ w_oth := by dsimp only [w, w_oth]; split_ifs <;> [exact hyne; exact hyne.symm]
      have hw_le : cost w ≤ cost w_oth := by dsimp only [w, w_oth]; split_ifs <;> omega
      have hwu_w : 1 ≤ W w + u1fn w := by dsimp only [w, W, u1fn]; split_ifs <;> assumption
      have hwu_wo : 1 ≤ W w_oth + u1fn w_oth := by dsimp only [w_oth, W, u1fn]; split_ifs <;> assumption
      let P3' := P3_nt.erase w
      have hP3_ms : (P3' : Multiset _) + ({w} : Multiset _) = (P3_nt : Multiset _) := by
        dsimp only [P3']; rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase (Multiset.mem_coe.mpr hw_in)
      have hP3'_len : P3'.length + 1 = P3_nt.length := by have := congrArg Multiset.card hP3_ms; simp at this; exact this
      have hwo_in' : w_oth ∈ P3' := by
        have hm : w_oth ∈ (P3' : Multiset _) + ({w} : Multiset _) := by rw [hP3_ms]; exact Multiset.mem_coe.mpr hwo_in
        rcases Multiset.mem_add.mp hm with h | h; exact Multiset.mem_coe.mp h; simp [Ne.symm hw_ne] at h
      have hP3'_sum : (P3'.map cost).sum + cost w = (P3_nt.map cost).sum := by
        have h := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP3_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h; exact h
      have hP3'_wu : (P3'.map W).sum + (P3'.map u1fn).sum + (W w + u1fn w) = (P3_nt.map W).sum + (P3_nt.map u1fn).sum := by
        have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hP3_ms
        have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map u1fn).sum) hP3_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h1 h2; clear * - h1 h2; omega
      have hP3'_wu_pos : 1 ≤ (P3'.map W).sum + (P3'.map u1fn).sum := by
        have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hwo_in')
        have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hwo_in'); omega
      by_cases hmv : (P1_nt.map cost).sum + cost w ≤ (t - M) + p - 1
      · have h1_wu : 1 ≤ ((w :: P1_nt).map W).sum + ((w :: P1_nt).map u1fn).sum := by
          simp only [List.map_cons, List.sum_cons]; clear * - hwu_w; omega
        have h1_sum : ((w :: P1_nt).map cost).sum ≤ (t - M) + p - 1 := by
          simp only [List.map_cons, List.sum_cons]; clear * - hmv; omega
        have h3_sum : (P3'.map cost).sum ≤ (t - M) + q - 1 := by clear * - hP3'_sum hP3_sum'; omega
        have h1_len : (w :: P1_nt).length ≤ p - 1 := by simp only [List.length_cons]; clear * - hhi1_pos; omega
        have h3_len : P3'.length ≤ q - 1 := by clear * - hP3'_len hP3_len; omega
        have hok := hwu_both_ok (w :: P1_nt) P3' h1_wu hP3'_wu_pos h1_sum h3_sum h1_len h3_len
        exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
          js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
          (w :: P1_nt) P3' cl
          (by rw [← hpart, ← hP3_ms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
          hcl_z h1_len h3_len h1_sum h3_sum
          (by simp only [hflat_flt, hu0z]; exact hok) hd
      · have hhi2_ge : D w + W w ≤ q - 1 - P3_nt.length := by
          have hrem_lb : cost w_oth + 2 * (P3'.length - 1) ≤ (P3'.map cost).sum := by
            have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hwo_in')
            have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) h1
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
            have h3 : 2 * ((P3' : Multiset _).erase w_oth).card ≤ (((P3' : Multiset _).erase w_oth).map cost).sum := by
              have hle : ∀ m : Multiset (Fin (M - 1)), (∀ u ∈ m, 2 ≤ cost u) → 2 * m.card ≤ (m.map cost).sum := by
                intro m; refine Multiset.induction_on m (by simp) (fun a s ih ha => ?_)
                simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
                have := ha a (by simp); have := ih (fun x hx => ha x (Multiset.mem_cons_of_mem hx)); omega
              exact hle _ (fun u hu => by
                have hm : u ∈ P3_nt := Multiset.mem_coe.mp (by rw [← hP3_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hu)))
                have := hnt_ge2 u (by simp [hm]); dsimp only [cost, D, W]; omega)
            have hc := congrArg Multiset.card h1
            simp only [Multiset.card_cons, Multiset.coe_card] at hc
            clear * - h2 h3 hc; omega
          have hP3'_pos : 1 ≤ P3'.length := List.length_pos_of_mem hwo_in'
          clear * - hmv hsum_all hP3'_sum hrem_lb hw_le hP3'_len hP3'_pos hP3_len hp2 hq3 hMt1; dsimp only [cost] at *; omega
        have hhi2_ge1 : 1 ≤ q - 1 - P3_nt.length := by have := hu_sp w; clear * - hhi2_ge hwu_w this; omega
        have hhi1_odd : (p - 1 - P1_nt.length) % 2 = 1 := by
          by_contra hev
          have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
          apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · clear * - hev; omega
          · clear * - hwu3_ge2 hP3_sum' hP3_len hhc3 hq3; omega
        by_cases hcl_ne : cl ≠ []
        · cases hcl_eq : cl with
          | nil => exact (hcl_ne hcl_eq).elim
          | cons c0 cl' =>
            have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
            have hE3a : (t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1 := by
              by_contra hnot
              have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
              apply hok0; refine ⟨by omega, by omega, by omega, by omega, hnot, ?_⟩
              clear * - hwu3_ge2 hP3_sum' hP3_len hhc3 hq3; omega
            have hc0_z := hcl_z c0 (by simp [hcl_eq])
            exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
              js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
              P1_nt P3_nt cl' c0 2 (Or.inr rfl)
              (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
              (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
              (by simp; omega) (by simp; clear * - hhi2_ge1 hq3 hc0_z; omega)
              (by have hDWc : (b_cur[c0.val + 1]'(s5_lt_succ_len hblen c0.isLt)).dF + (c_in[c0.val + 1]'(s5_lt_succ_len hclen c0.isLt)).dF +
                    (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := hc0_z
                  have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                  simp only [hflat_flt, hu0z, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                  exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                    (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                    (u0 := 0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                    (by clear * - hsum_all hhc1 hhc3 hW0_eq0 hcll hP1_len hP3_len hhi1_pos hhi2_ge1 hp2 hq3 hMt1; omega)
                    (Or.inl ⟨by clear * - hE3a hhi1_pos hp2 hMt1; omega,
                      by clear * - hE3a hMt1; omega, by clear * - hE3a hhi1_pos hp2; omega, hwu1_z,
                      by clear * - hwu3_ge2; omega⟩)) hd
        · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
          have hhc1 := hcost_e P1_nt; have hhc3' := hcost_e P3'
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3' [] w 2 (Or.inr rfl)
            (by rw [← hpart, hcl_nil, ← hP3_ms]; simp only [Multiset.coe_nil, add_zero]; abel)
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp; omega) (by simp; dsimp only [D, W] at hhi2_ge; clear * - hhi2_ge hP3'_len hP3_len hq3; omega)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw : cost w = 1 + (D w + W w) := by dsimp only [cost]; omega
                simp only [hflat_flt, hu0z, List.length_nil, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3'.map kfn).sum)
                  (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3'.map W).sum)
                  (u0 := 0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3'.map u1fn).sum)
                  (by dsimp only [D, W] at hcw hhi2_ge; clear * - hsum_all hP3'_sum hcw hhc1 hhc3' hW0_eq0 hcl0 hP1_len hP3'_len hP3_len hhi1_pos hhi2_ge hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inr (Or.inl ⟨rfl, by clear * - hW0_eq0; omega,
                    by clear * - hhi1_odd hhi1_pos hp2; omega, hwu1_z,
                    by clear * - hP1_sum' hhc1 hwu1_z hP1_len hhi1_pos hp2 hMt1; omega,
                    by dsimp only [D, W] at hcw hhi2_ge; clear * - hP3_sum' hP3'_sum hcw hhc3' hP3'_len hP3_len hhi2_ge hq3 hMt1; omega,
                    by clear * - hP3'_wu_pos; omega⟩)))) hd
    · have hwu1_ge2 : 2 ≤ (P1_nt.map W).sum + (P1_nt.map u1fn).sum := by
        have hle : (x1 ::ₘ {x2} : Multiset (Fin (M - 1))) ≤ (P1_nt : Multiset (Fin (M - 1))) := by
          rw [Multiset.le_iff_count]; intro u
          by_cases h1 : u = x1
          · subst h1; simp [hxne]; exact hx1
          · by_cases h2 : u = x2
            · subst h2; simp [Ne.symm hxne]; exact hx2
            · simp [h1, h2]
        rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := fun u => W u + u1fn u) hle) with ⟨rem, hrem⟩
        have hs := congrArg Multiset.sum hrem
        have hadd : ∀ l : List (Fin (M - 1)), (l.map (fun u => W u + u1fn u)).sum = (l.map W).sum + (l.map u1fn).sum := by
          intro l; induction l with | nil => simp | cons a r ih => simp [ih]; omega
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_cons,
          Multiset.sum_singleton, Multiset.map_coe, Multiset.sum_coe] at hs
        rw [hadd] at hs
        have h1' : 1 ≤ W x1 + u1fn x1 := hwu1
        have h2' : 1 ≤ W x2 + u1fn x2 := hwu2
        clear * - h1' h2' hs; omega
      have hwu3_z : (P3_nt.map W).sum + (P3_nt.map u1fn).sum = 0 := by
        by_contra hpos
        exact hok0 (hwu_both_ok P1_nt P3_nt (by omega) (by omega) hP1_sum hP3_sum hP1_len hP3_len)
      have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by
        by_contra h0
        have heq0 : q - 1 - P3_nt.length = 0 := by omega
        have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
        have hP1_sum' : (P1_nt.map cost).sum ≤ (t - M) + p - 1 := hP1_sum
        apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · clear * - hwu1_ge2 hP1_sum' hP1_len hhc1 hp2; omega
        · clear * - heq0; omega
      let w := if cost x1 ≤ cost x2 then x1 else x2
      let w_oth := if cost x1 ≤ cost x2 then x2 else x1
      have hw_in : w ∈ P1_nt := by dsimp only [w]; split_ifs <;> assumption
      have hwo_in : w_oth ∈ P1_nt := by dsimp only [w_oth]; split_ifs <;> assumption
      have hw_ne : w ≠ w_oth := by dsimp only [w, w_oth]; split_ifs <;> [exact hxne; exact hxne.symm]
      have hw_le : cost w ≤ cost w_oth := by dsimp only [w, w_oth]; split_ifs <;> omega
      have hwu_w : 1 ≤ W w + u1fn w := by dsimp only [w, W, u1fn]; split_ifs <;> assumption
      have hwu_wo : 1 ≤ W w_oth + u1fn w_oth := by dsimp only [w_oth, W, u1fn]; split_ifs <;> assumption
      let P1' := P1_nt.erase w
      have hP1_ms : (P1' : Multiset _) + ({w} : Multiset _) = (P1_nt : Multiset _) := by
        dsimp only [P1']; rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase (Multiset.mem_coe.mpr hw_in)
      have hP1'_len : P1'.length + 1 = P1_nt.length := by have := congrArg Multiset.card hP1_ms; simp at this; exact this
      have hwo_in' : w_oth ∈ P1' := by
        have hm : w_oth ∈ (P1' : Multiset _) + ({w} : Multiset _) := by rw [hP1_ms]; exact Multiset.mem_coe.mpr hwo_in
        rcases Multiset.mem_add.mp hm with h | h; exact Multiset.mem_coe.mp h; simp [Ne.symm hw_ne] at h
      have hP1'_sum : (P1'.map cost).sum + cost w = (P1_nt.map cost).sum := by
        have h := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP1_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h; exact h
      have hP1'_wu : (P1'.map W).sum + (P1'.map u1fn).sum + (W w + u1fn w) = (P1_nt.map W).sum + (P1_nt.map u1fn).sum := by
        have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hP1_ms
        have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map u1fn).sum) hP1_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h1 h2; clear * - h1 h2; omega
      have hP1'_wu_pos : 1 ≤ (P1'.map W).sum + (P1'.map u1fn).sum := by
        have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hwo_in')
        have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hwo_in'); omega
      by_cases hmv : (P3_nt.map cost).sum + cost w ≤ (t - M) + q - 1
      · have h3_wu : 1 ≤ ((w :: P3_nt).map W).sum + ((w :: P3_nt).map u1fn).sum := by
          simp only [List.map_cons, List.sum_cons]; clear * - hwu_w; omega
        have h1_sum : (P1'.map cost).sum ≤ (t - M) + p - 1 := by clear * - hP1'_sum hP1_sum'; omega
        have h3_sum : ((w :: P3_nt).map cost).sum ≤ (t - M) + q - 1 := by
          simp only [List.map_cons, List.sum_cons]; clear * - hmv; omega
        have h1_len : P1'.length ≤ p - 1 := by clear * - hP1'_len hP1_len; omega
        have h3_len : (w :: P3_nt).length ≤ q - 1 := by simp only [List.length_cons]; clear * - hhi2_pos; omega
        have hok := hwu_both_ok P1' (w :: P3_nt) hP1'_wu_pos h3_wu h1_sum h3_sum h1_len h3_len
        exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
          js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
          P1' (w :: P3_nt) cl
          (by rw [← hpart, ← hP1_ms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
          hcl_z h1_len h3_len h1_sum h3_sum
          (by simp only [hflat_flt, hu0z]; exact hok) hd
      · have hhi1_ge : D w + W w ≤ p - 1 - P1_nt.length := by
          have hrem_lb : cost w_oth + 2 * (P1'.length - 1) ≤ (P1'.map cost).sum := by
            have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hwo_in')
            have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) h1
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
            have h3 : 2 * ((P1' : Multiset _).erase w_oth).card ≤ (((P1' : Multiset _).erase w_oth).map cost).sum := by
              have hle : ∀ m : Multiset (Fin (M - 1)), (∀ u ∈ m, 2 ≤ cost u) → 2 * m.card ≤ (m.map cost).sum := by
                intro m; refine Multiset.induction_on m (by simp) (fun a s ih ha => ?_)
                simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
                have := ha a (by simp); have := ih (fun x hx => ha x (Multiset.mem_cons_of_mem hx)); omega
              exact hle _ (fun u hu => by
                have hm : u ∈ P1_nt := Multiset.mem_coe.mp (by rw [← hP1_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hu)))
                have := hnt_ge2 u (by simp [hm]); dsimp only [cost, D, W]; omega)
            have hc := congrArg Multiset.card h1
            simp only [Multiset.card_cons, Multiset.coe_card] at hc
            clear * - h2 h3 hc; omega
          have hP1'_pos : 1 ≤ P1'.length := List.length_pos_of_mem hwo_in'
          clear * - hmv hsum_all hP1'_sum hrem_lb hw_le hP1'_len hP1'_pos hP1_len hp2 hq3 hMt1; dsimp only [cost] at *; omega
        have hhi1_ge1 : 1 ≤ p - 1 - P1_nt.length := by have := hu_sp w; clear * - hhi1_ge hwu_w this; omega
        have hhi2_odd : (q - 1 - P3_nt.length) % 2 = 1 := by
          by_contra hev
          have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
          apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · clear * - hwu1_ge2 hP1_sum' hP1_len hhc1 hp2; omega
          · clear * - hev; omega
        by_cases hcl_ne : cl ≠ []
        · cases hcl_eq : cl with
          | nil => exact (hcl_ne hcl_eq).elim
          | cons c0 cl' =>
            have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
            have hE3b : (t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1 := by
              by_contra hnot
              have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
              apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, hnot⟩
              clear * - hwu1_ge2 hP1_sum' hP1_len hhc1 hp2; omega
            have hc0_z := hcl_z c0 (by simp [hcl_eq])
            exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
              js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
              P1_nt P3_nt cl' c0 1 (Or.inl rfl)
              (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
              (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
              (by simp; clear * - hhi1_ge1 hp2 hc0_z; omega) (by simp; omega)
              (by have hDWc : (b_cur[c0.val + 1]'(s5_lt_succ_len hblen c0.isLt)).dF + (c_in[c0.val + 1]'(s5_lt_succ_len hclen c0.isLt)).dF +
                    (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := hc0_z
                  have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                  simp only [hflat_flt, hu0z, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                  exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                    (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                    (u0 := 0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                    (by clear * - hsum_all hhc1 hhc3 hW0_eq0 hcll hP1_len hP3_len hhi1_ge1 hhi2_pos hp2 hq3 hMt1; omega)
                    (Or.inr (Or.inl ⟨by clear * - hE3b hhi2_pos hq3 hMt1; omega,
                      by clear * - hE3b hMt1; omega, by clear * - hE3b hhi2_pos hq3; omega, hwu3_z,
                      by clear * - hwu1_ge2; omega⟩))) hd
        · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
          have hhc1' := hcost_e P1'; have hhc3 := hcost_e P3_nt
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1' P3_nt [] w 1 (Or.inl rfl)
            (by rw [← hpart, hcl_nil, ← hP1_ms])
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp; dsimp only [D, W] at hhi1_ge; clear * - hhi1_ge hP1'_len hP1_len hp2; omega) (by simp; clear * - hhi2_pos hq3; omega)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw : cost w = 1 + (D w + W w) := by dsimp only [cost]; omega
                simp only [hflat_flt, hu0z, List.length_nil, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1'.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := eb0 + ec0) (W1 := (P1'.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := 0) (u1 := (P1'.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by dsimp only [D, W] at hcw hhi1_ge; clear * - hsum_all hP1'_sum hcw hhc1' hhc3 hW0_eq0 hcl0 hP1'_len hP1_len hP3_len hhi1_ge hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inr (Or.inr ⟨rfl, by clear * - hW0_eq0; omega,
                    by clear * - hhi2_odd hhi2_pos hq3; omega, hwu3_z,
                    by clear * - hP3_sum' hhc3 hwu3_z hP3_len hhi2_pos hq3 hMt1; omega,
                    by dsimp only [D, W] at hcw hhi1_ge; clear * - hP1_sum' hP1'_sum hcw hhc1' hP1'_len hP1_len hhi1_ge hp2 hMt1; omega,
                    by clear * - hP1'_wu_pos; omega⟩)))) hd


private lemma s5_dm2_W0pos_E3b_branch {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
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
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0)
    (hnt_ge2 : ∀ u ∈ nt, 1 ≤ D u + W u)
    (_hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hW0u0 : 1 ≤ W0 + u0)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), W u + u1fn u = 0 → 2 * D u ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hnt_pw' : List.Pairwise (fun a b : Fin (M - 1) => cost a ≥ cost b) nt)
    (hrun' : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum)
    (hcost_e' : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1)
    (hW_tot' : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all' : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (_hP1_s : (P1_nt.map cost).sum ≤ (t - M) + p - 1)
    (hP3_s : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hE3b' : (t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1)
    (happly_noE3 : ∀ (Q1 Q3 : List (Fin (M - 1))),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
      Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
      (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) →
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) →
      S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  have hhc1 := hcost_e' P1_nt; have hhc3 := hcost_e' P3_nt
  have hP3_eq : (P3_nt.map cost).sum = (t - M) + q - 1 ∧ (P3_nt.map W).sum = 0 ∧ (P3_nt.map u1fn).sum = 0 := by
    clear * - hE3b' hhc3 hP3_s hP3_len hq3; omega
  have hP1_eq : (P1_nt.map cost).sum + K0 = p - 1 := by clear * - hP3_eq hsum_all' hp2 hq3 hMt1; omega
  have hP3_ne : 1 ≤ P3_nt.length := by
    by_contra h0; have hnil : P3_nt = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hE3b'; simp at hE3b'; clear * - hE3b' hMt1; omega
  have hP1_2l : 2 * P1_nt.length ≤ (P1_nt.map cost).sum := by
    have h1 := list_length_mul_le_sum (L := P1_nt.map cost) (a := 2) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
      have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms]; simp [hu]))
      rw [hcost_def u]; omega)
    simp at h1; omega
  by_cases hP3_ge2 : 2 ≤ P3_nt.length
  · have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
      (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
    have hnd_nt : nt.Nodup := Multiset.coe_nodup.mp (by
      rw [← hnt_ms]; simpa [Multiset.coe_add] using Multiset.coe_nodup.mpr (List.nodup_append.mp hnd_all).1)
    have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
    rcases s5_dm2_W0pos_E3b_ge2 hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1
        (by clear * - hK0_eq hW0u0; omega) (fun h => by clear * - hK0_eq h; omega)
        cost kfn W u1fn nt P1_nt P3_nt hcost_e' hnt_pw' hnd_nt hnd3
        (fun u hu => by have := hnt_ge2 u hu; rw [hcost_def u]; omega)
        hnt_ms hpart_len hW_tot' hsum_all' hP3_len hP3_s hrun' hP3_eq hP1_eq hP1_2l hP3_ge2 with
      ⟨Q1', Q3', hms', hl1', hl3', hs1', hs3', hne1', hne3'⟩
    exact happly_noE3 Q1' Q3' hms' hl1' hl3' hs1' hs3' hne1' hne3'
  · have hP3_1 : P3_nt.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hP3_1 with ⟨y, hP3_eq_y⟩
    have hmap_k : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum = (L.map kfn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hk_eq u).symm))
    have hmap_u1 : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)).sum = (L.map u1fn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hu1_eq u).symm))
    have hmap_W : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = (L.map W).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hW_eq u).symm))
    by_cases h00 : d_00 = 0 ∨ M = 3
    · by_cases hcl_ne : cl ≠ []
      · cases hcl_eq : cl with
        | nil => exact (hcl_ne hcl_eq).elim
        | cons c0 cl' =>
          have hc0_z : D c0 + W c0 = 0 := hcl_z c0 (by simp [hcl_eq])
          have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by clear * - hE3b' hhc3; omega
          have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by
            have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
            clear * - hP1_2l hP1_eq hK0_eq hW0u0 hcl1 hp2; omega
          have hDWc : (b_cur[c0.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (c_in[c0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := by
            rw [← hD_eq c0, ← hW_eq c0]; exact hc0_z
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3_nt cl' c0 1 (Or.inl rfl)
            (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun u hu => by rw [← hD_eq u, ← hW_eq u]; exact hcl_z u (by simp [hcl_eq, hu]))
            (by simp only [↓reduceIte, hDWc]; clear * - hhi1_pos hp2; omega)
            (by simp only [show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi2_pos hq3; omega)
            (by have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                simp only [hflat_flt, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                rw [hmap_k P1_nt, hmap_k P3_nt, hmap_u1 P1_nt, hmap_u1 P3_nt, hmap_W P1_nt, hmap_W P3_nt, ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := W0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := u0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hhc1 hhc3 hcll _hP1_len hP3_len hhi1_pos hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inl ⟨by clear * - hE3b' hhi2_pos hq3 hMt1; omega,
                    by clear * - hE3b' hMt1; omega, by clear * - hE3b' hhi2_pos hq3; omega,
                    by clear * - hP3_eq; omega, by clear * - hW0u0; omega⟩))) hd
      · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
        have hP1_ne : P1_nt ≠ [] := by intro h; rw [h, hcl_nil, hP3_eq_y] at hpart_len; simp at hpart_len; omega
        cases hP1_eq_c : P1_nt with
        | nil => exact (hP1_ne hP1_eq_c).elim
        | cons w P1' =>
          have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by clear * - hE3b' hhc3; omega
          have hP1'_hi : P1'.length + 2 + (D w + W w) ≤ p := by
            have h1 := list_length_mul_le_sum (L := P1'.map cost) (a := 2) (fun c hc => by
              rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
              have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms, hP1_eq_c]; simp [hu]))
              rw [hcost_def u]; omega)
            rw [hP1_eq_c] at hP1_eq; simp at hP1_eq h1
            have hcw := hcost_def w
            clear * - hP1_eq hK0_eq h1 hcw hW0u0 hp2; omega
          have hhc1' := hcost_e' P1'
          have hDWw : (b_cur[w.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (c_in[w.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) = D w + W w := by
            rw [hD_eq w, hW_eq w]
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1' P3_nt [] w 1 (Or.inl rfl)
            (by rw [← hpart, hcl_nil, hP1_eq_c]; simp only [Multiset.coe_nil, add_zero, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp only [↓reduceIte, hDWw]; exact hP1'_hi)
            (by simp only [show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi2_pos hq3; omega)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw := hcost_def w
                rw [hP1_eq_c] at hsum_all' hP1_eq _hP1_s _hP1_len hhc1
                simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum_all' hP1_eq _hP1_s _hP1_len hhc1
                simp only [hflat_flt, List.length_nil, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDWw]
                rw [hmap_k P1', hmap_k P3_nt, hmap_u1 P1', hmap_u1 P3_nt, hmap_W P1', hmap_W P3_nt, ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1'.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := W0) (W1 := (P1'.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := u0) (u1 := (P1'.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hcw hhc1' hhc3 hcl0 _hP1_len hP3_len hP1'_hi hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inl ⟨by clear * - hE3b' hhi2_pos hq3 hMt1; omega,
                    by clear * - hE3b' hMt1; omega, by clear * - hE3b' hhi2_pos hq3; omega,
                    by clear * - hP3_eq; omega, by clear * - hW0u0; omega⟩))) hd
    · exfalso
      have hm3 := (hd00_ok.resolve_left (fun h => h00 (Or.inl h))).resolve_left (fun h => h00 (Or.inr h))
      have hwyz : W y + u1fn y = 0 := by rw [hP3_eq_y] at hP3_eq; simp at hP3_eq; omega
      have hm3y := hm3 y hwyz
      have hDy_eq : D y = (t - M) + q - 2 := by
        have hcy := hcost_def y
        rw [hP3_eq_y] at hP3_eq; simp at hP3_eq; clear * - hP3_eq hcy hwyz hq3 hMt1; omega
      have hhi2_odd : (q - 2) % 2 = 1 := by rw [hP3_eq_y] at hE3b'; simp at hE3b'; omega
      have hM4 : 4 ≤ M := by have : M ≠ 3 := fun h => h00 (Or.inr h); omega
      clear * - hm3y hDy_eq hsum_f hpq hqt hq3 hp2 hb1 hc1 hhi2_odd hMt1 hM4; omega


private lemma s5_dm2_W0pos_E3a_branch {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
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
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0)
    (hnt_ge2 : ∀ u ∈ nt, 1 ≤ D u + W u)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hW0u0 : 1 ≤ W0 + u0)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), W u + u1fn u = 0 → 2 * D u ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hnt_pw' : List.Pairwise (fun a b : Fin (M - 1) => cost a ≥ cost b) nt)
    (hrun' : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum)
    (hcost_e' : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1)
    (hW_tot' : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all' : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (hP1_s : (P1_nt.map cost).sum ≤ (t - M) + p - 1)
    (_hP3_s : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hE3a' : (t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1)
    (happly_noE3 : ∀ (Q1 Q3 : List (Fin (M - 1))),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
      Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
      (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) →
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) →
      S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  have hhc1 := hcost_e' P1_nt; have hhc3 := hcost_e' P3_nt
  have hP1_eq : (P1_nt.map cost).sum = (t - M) + p - 1 ∧ (P1_nt.map W).sum = 0 ∧ (P1_nt.map u1fn).sum = 0 := by
    clear * - hE3a' hhc1 hP1_s hP1_len hp2; omega
  have hP3_eq : (P3_nt.map cost).sum + K0 = q - 1 := by clear * - hP1_eq hsum_all' hp2 hq3 hMt1; omega
  have hP1_ne : 1 ≤ P1_nt.length := by
    by_contra h0; have hnil : P1_nt = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hE3a'; simp at hE3a'; clear * - hE3a' hMt1; omega
  have hP3_2l : 2 * P3_nt.length ≤ (P3_nt.map cost).sum := by
    have h1 := list_length_mul_le_sum (L := P3_nt.map cost) (a := 2) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
      have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms]; simp [hu]))
      rw [hcost_def u]; omega)
    simp at h1; omega
  by_cases hP1_ge2 : 2 ≤ P1_nt.length
  · rcases s5_dm2_W0pos_E3a_ge2 hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1
        (by clear * - hK0_eq hW0u0; omega) (fun h => by clear * - hK0_eq h; omega)
        cost kfn W u1fn nt P1_nt P3_nt hcost_e' hnt_pw'
        (fun u hu => by have := hnt_ge2 u hu; rw [hcost_def u]; omega)
        hnt_ms hpart_len hW_tot' hsum_all' hP1_len hP1_s hrun' hP1_eq hP3_eq hP3_2l hP1_ge2 with
      ⟨Q1', Q3', hms', hl1', hl3', hs1', hs3', hne1', hne3'⟩
    exact happly_noE3 Q1' Q3' hms' hl1' hl3' hs1' hs3' hne1' hne3'
  · have hP1_1 : P1_nt.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hP1_1 with ⟨x, hP1_eq_x⟩
    have hmap_k : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum = (L.map kfn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hk_eq u).symm))
    have hmap_u1 : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)).sum = (L.map u1fn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hu1_eq u).symm))
    have hmap_W : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = (L.map W).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hW_eq u).symm))
    by_cases h00 : d_00 = 0 ∨ M = 3
    · by_cases hcl_ne : cl ≠ []
      · cases hcl_eq : cl with
        | nil => exact (hcl_ne hcl_eq).elim
        | cons c0 cl' =>
          have hc0_z : D c0 + W c0 = 0 := hcl_z c0 (by simp [hcl_eq])
          have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by clear * - hE3a' hhc1; omega
          have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by
            have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
            clear * - hP3_2l hP3_eq hK0_eq hW0u0 hcl1 hq3; omega
          have hDWc : (b_cur[c0.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (c_in[c0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := by
            rw [← hD_eq c0, ← hW_eq c0]; exact hc0_z
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3_nt cl' c0 2 (Or.inr rfl)
            (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun u hu => by rw [← hD_eq u, ← hW_eq u]; exact hcl_z u (by simp [hcl_eq, hu]))
            (by simp only [show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi1_pos hp2; omega)
            (by simp only [↓reduceIte, hDWc]; clear * - hhi2_pos hq3; omega)
            (by have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                simp only [hflat_flt, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                rw [hmap_k P1_nt, hmap_k P3_nt, hmap_u1 P1_nt, hmap_u1 P3_nt, hmap_W P1_nt, hmap_W P3_nt, ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := W0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := u0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hhc1 hhc3 hcll hP1_len hP3_len hhi1_pos hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inl ⟨by clear * - hE3a' hhi1_pos hp2 hMt1; omega,
                    by clear * - hE3a' hMt1; omega, by clear * - hE3a' hhi1_pos hp2; omega,
                    by clear * - hP1_eq; omega, by clear * - hW0u0; omega⟩)) hd
      · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
        have hP3_ne : P3_nt ≠ [] := by intro h; rw [h, hcl_nil, hP1_eq_x] at hpart_len; simp at hpart_len; omega
        cases hP3_eq_c : P3_nt with
        | nil => exact (hP3_ne hP3_eq_c).elim
        | cons w P3' =>
          have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by clear * - hE3a' hhc1; omega
          have hP3'_hi : P3'.length + 2 + (D w + W w) ≤ q := by
            have h1 := list_length_mul_le_sum (L := P3'.map cost) (a := 2) (fun c hc => by
              rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
              have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_eq_c]; simp [hu]))
              rw [hcost_def u]; omega)
            rw [hP3_eq_c] at hP3_eq; simp at hP3_eq h1
            have hcw := hcost_def w
            clear * - hP3_eq hK0_eq h1 hcw hW0u0 hq3; omega
          have hhc3' := hcost_e' P3'
          have hDWw : (b_cur[w.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (c_in[w.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) = D w + W w := by
            rw [hD_eq w, hW_eq w]
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3' [] w 2 (Or.inr rfl)
            (by rw [← hpart, hcl_nil, hP3_eq_c]; simp only [Multiset.coe_nil, add_zero, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp only [show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi1_pos hp2; omega)
            (by simp only [↓reduceIte, hDWw]; exact hP3'_hi)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw := hcost_def w
                rw [hP3_eq_c] at hsum_all' hP3_eq _hP3_s hP3_len hhc3
                simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum_all' hP3_eq _hP3_s hP3_len hhc3
                simp only [hflat_flt, List.length_nil, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDWw]
                rw [hmap_k P1_nt, hmap_k P3', hmap_u1 P1_nt, hmap_u1 P3', hmap_W P1_nt, hmap_W P3', ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3'.map kfn).sum)
                  (W0 := W0) (W1 := (P1_nt.map W).sum) (W3 := (P3'.map W).sum)
                  (u0 := u0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3'.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hcw hhc1 hhc3' hcl0 hP1_len hP3_len hhi1_pos hP3'_hi hp2 hq3 hMt1; omega)
                  (Or.inl ⟨by clear * - hE3a' hhi1_pos hp2 hMt1; omega,
                    by clear * - hE3a' hMt1; omega, by clear * - hE3a' hhi1_pos hp2; omega,
                    by clear * - hP1_eq; omega, by clear * - hW0u0; omega⟩)) hd
    · have hm3 := (hd00_ok.resolve_left (fun h => h00 (Or.inl h))).resolve_left (fun h => h00 (Or.inr h))
      have hM4 : 4 ≤ M := by have : M ≠ 3 := fun h => h00 (Or.inr h); omega
      have hP1_eq_x' : cost x = (t - M) + p - 1 ∧ W x = 0 ∧ u1fn x = 0 := by rw [hP1_eq_x] at hP1_eq; simpa using hP1_eq
      have hm3x := hm3 x (by clear * - hP1_eq_x'; omega)
      rcases s5_dm2_W0pos_E3a_d00pos (K0 := K0) (W0 := W0) (cl_len := cl.length) hM4 hp2 hq3 hqt hMt1 hb1 hc1
          (by clear * - hK0_eq hW0u0; omega) (by clear * - hK0_eq; omega)
          cost kfn D W u1fn nt P3_nt x hcost_def hcost_e'
          (fun u hu => by have := hnt_ge2 u hu; rw [hcost_def u]; omega)
          (by rw [← hnt_ms, hP1_eq_x]; simp)
          (by rw [hP1_eq_x] at hpart_len; simpa using hpart_len)
          (by rw [hP1_eq_x] at hW_tot'; simpa using hW_tot')
          hP1_eq_x' hP3_eq hP3_len hP3_2l
          (by rw [hP1_eq_x] at hE3a'; simp only [List.length_singleton, List.map_singleton, List.sum_singleton] at hE3a'
              exact ⟨by clear * - hE3a' hp2; omega, hE3a'.2⟩)
          (by clear * - hm3x hsum_f; omega) with
        ⟨Q1', Q3', hms', hl1', hl3', hs1', hs3', hne1', hne3'⟩
      exact happly_noE3 Q1' Q3' hms' hl1' hl3' hs1' hs3' hne1' hne3'


private lemma s5_dm2_W0pos_E3_dispatch {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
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
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0) (hnt_ge2 : ∀ u ∈ nt, 1 ≤ D u + W u)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_s : (P1_nt.map cost).sum ≤ (t - M) + p - 1) (hP3_s : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hW0u0 : 1 ≤ W0 + u0)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), W u + u1fn u = 0 → 2 * D u ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hnt_pw' : List.Pairwise (fun a b : Fin (M - 1) => cost a ≥ cost b) nt)
    (hrun' : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  rcases s5_dm2_W0pos_E3_setup hM3 hp2 hq3 hMt1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      eb_int ec_int hebl hecl heb_tot hec_tot hsum_f P1_nt P3_nt cl hpart
      D W cost u1fn kfn k0 u0 W0 K0 hD_eq hW_eq hcost_def hu1_eq hk_eq
      hk0_eq hu0_eq hW0_eq hK0_eq hcl_z with ⟨hflat_flt, hcost_e, hpart_len, hW_tot, hsum_all⟩
  have hmap_k : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum = (L.map kfn).sum :=
    fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hk_eq u).symm))
  have hmap_c : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum = (L.map cost).sum :=
    fun L => congrArg List.sum (List.map_congr_left (fun u _ => by rw [hcost_def u, hD_eq u, hW_eq u]))
  have happly_noE3 : ∀ (Q1 Q3 : List (Fin (M - 1))),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
      Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
      (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) →
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) →
      S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
    intro Q1 Q3 hms hl1 hl3 hs1 hs3 hne1 hne3
    exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
      Q1 Q3 cl (by rw [hms, ← hnt_ms]; exact hpart) (fun u hu => by rw [← hD_eq u, ← hW_eq u]; exact hcl_z u hu)
      hl1 hl3 (by rw [hmap_c]; exact hs1) (by rw [hmap_c]; exact hs3)
      (by simp only [hflat_flt]; rw [hmap_k Q1, hmap_k Q3, ← hu0_eq]
          exact ⟨by clear * - hW0u0 hW0_eq; omega, by clear * - hW0u0 hW0_eq; omega,
            by clear * - hW0u0 hW0_eq; omega, by clear * - hW0u0 hW0_eq; omega, hne1, hne3⟩) hd
  by_cases hE3a : (t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1
  · exact s5_dm2_W0pos_E3a_branch hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
      heb_tot hec_tot hjs_ne hsum_f nt P1_nt P3_nt cl hpart hnt_ms
      D W cost u1fn kfn k0 u0 W0 K0 hD_eq hW_eq hcost_def hu1_eq hk_eq
      hk0_eq hu0_eq hW0_eq hK0_eq hcl_z hnt_ge2 hP1_len hP3_len hW0u0 hd00_ok hd
      hnt_pw' hrun' hflat_flt hcost_e hpart_len hW_tot hsum_all hP1_s hP3_s hE3a happly_noE3
  · by_cases hE3b : (t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1
    · exact s5_dm2_W0pos_E3b_branch hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 b_cur c_in hblen hclen
        hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
        heb_tot hec_tot hjs_ne hsum_f nt P1_nt P3_nt cl hpart hnt_ms
        D W cost u1fn kfn k0 u0 W0 K0 hD_eq hW_eq hcost_def hu1_eq hk_eq
        hk0_eq hu0_eq hW0_eq hK0_eq hcl_z hnt_ge2 hP1_len hP3_len hW0u0 hd00_ok hd
        hnt_pw' hrun' hflat_flt hcost_e hpart_len hW_tot hsum_all hP1_s hP3_s hE3b happly_noE3
    · exact happly_noE3 P1_nt P3_nt hnt_ms hP1_len hP3_len hP1_s hP3_s hE3a hE3b


private lemma s5_dm2_W0pos_E3_repair {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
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
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hnt_pw : List.Pairwise (fun a b : Fin (M - 1) =>
      1 + ((b_cur[a.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).dF + (c_in[a.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).dF) +
        (eb_int[a.val]'(hebl.symm ▸ a.isLt) + ec_int[a.val]'(hecl.symm ▸ a.isLt)) ≥
      1 + ((b_cur[b.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub b.isLt)).dF + (c_in[b.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub b.isLt)).dF) +
        (eb_int[b.val]'(hebl.symm ▸ b.isLt) + ec_int[b.val]'(hecl.symm ▸ b.isLt))) nt)
    (hrun : s5TwoBinRun (fun u : Fin (M - 1) =>
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
      (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun (Q1 Q3 : List (Fin (M - 1))) (_ : Fin (M - 1)) => decide ((Q1.map (fun u : Fin (M - 1) =>
        1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤
        (Q3.map (fun u : Fin (M - 1) =>
        1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum))
      nt [] [] = some (P1_nt, P3_nt))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hnt_ge2 : ∀ u ∈ nt, 1 ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_sum : (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hW0pos : 1 ≤ (eb0 + ec0) +
      (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0 →
        2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in :=
  s5_dm2_W0pos_E3_dispatch hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
    hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne hsum_f nt P1_nt P3_nt cl hpart hnt_ms
    (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (fun u => 1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (eb0 + ec0)
    (2 * ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length) +
      (eb0 + ec0) +
      ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length) + cl.length)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl rfl rfl hcl_z hnt_ge2 hP1_len hP3_len hP1_sum hP3_sum hW0pos hd00_ok hnt_pw hrun hd


private lemma s5_originA1_Dm2_core {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hW_sep : 1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(by omega) + ec_int[u1.val]'(by omega)) +
          (((b_cur[u1.val + 1]'(by omega)).ops ++ (c_in[u1.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(by omega) + ec_int[u2.val]'(by omega)) +
          (((b_cur[u2.val + 1]'(by omega)).ops ++ (c_in[u2.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      (∀ u : Fin (M - 1), (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0 →
        2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) ∧
      ((1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length) ∨
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (eb_int[u1.val]'(by omega) + ec_int[u1.val]'(by omega)) +
            (((b_cur[u1.val + 1]'(by omega)).ops ++ (c_in[u1.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (eb_int[u2.val]'(by omega) + ec_int[u2.val]'(by omega)) +
            (((b_cur[u2.val + 1]'(by omega)).ops ++ (c_in[u2.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
          ∀ v : Fin (M - 1), v ≠ u1 → v ≠ u2 →
            1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) +
              (eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt)) ≤
              (t - M) + ((b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF) + (eb0 + ec0) + 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let D : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF
  let cost : Fin (M - 1) → ℕ := fun u => 1 + D u + W u
  let u1fn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  let kfn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length
  let D0 := (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF
  let W0 := eb0 + ec0
  let nt_raw := (List.finRange (M - 1)).filter (fun u => decide (0 < D u + W u))
  let cl := (List.finRange (M - 1)).filter (fun u => decide (D u + W u = 0))
  have hpart_raw : (nt_raw : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 := Multiset.filter_add_not (fun u : Fin (M - 1) => 0 < D u + W u) (List.finRange (M - 1) : Multiset _)
    have h2 : (cl : Multiset _) = Multiset.filter (fun u => ¬ 0 < D u + W u) (List.finRange (M - 1) : Multiset _) := by
      rw [Multiset.filter_coe]
      exact congrArg Multiset.ofList (List.filter_congr (fun u _ => by simp only [decide_eq_decide]; omega))
    rw [h2, ← Multiset.filter_coe]; simpa using h1
  let nt := s5SortBy cost nt_raw
  rcases s5SortBy_props cost nt_raw with ⟨hnt_ms_raw, hnt_pw⟩
  have hlen_nt : nt.length + cl.length = M - 1 := by
    have h1 := congrArg Multiset.card hpart_raw; have h2 := congrArg Multiset.card hnt_ms_raw; simp at h1 h2; dsimp only [nt]; omega
  have hnd_nt : nt.Nodup := Multiset.coe_nodup.mp (by
    rw [hnt_ms_raw]
    exact Multiset.coe_nodup.mpr (List.Nodup.filter _ (List.nodup_finRange _)))
  have hcl_z : ∀ u ∈ cl, D u + W u = 0 := fun u hu => by simpa using (List.mem_filter.mp hu).2
  have hnt_ge1 : ∀ u ∈ nt, 1 ≤ D u + W u := fun u hu => by
    have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hnt_ms_raw ▸ Multiset.mem_coe.mpr hu)
    have := (List.mem_filter.mp hm).2; simp at this; omega
  have hnt_sum : (nt.map cost).sum + cl.length + (D0 + 0 + W0) = (p - 1) + (q - 1) + (t - M) := by
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hce : ∀ l : List (Fin (M - 1)), (l.map cost).sum = l.length + (l.map (fun u => D u + W u)).sum := by
      intro l; induction l with | nil => simp | cons a r ih => simp [cost, ih]; omega
    have hcl_s : (cl.map (fun u => D u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hcl_z u hu)
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hpart_raw
    have hm := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hnt_ms_raw
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp hm
    rw [hce nt, hm]
    rw [hcl_s, add_zero, hadd (List.finRange (M - 1)) D W,
      hadd (List.finRange (M - 1)) (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF) (fun u => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF),
      hadd (List.finRange (M - 1)) (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt)) (fun u => ec_int[u.val]'(hecl.symm ▸ u.isLt)),
      hW1, hW2] at hp
    dsimp only [D0, W0]; clear * - hp hsp_b hsp_c heb_tot hec_tot hsum_f hlen_nt hMt1 hp2 hq3 hM3; omega
  by_cases hW0p : 1 ≤ W0 + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · rcases s5_2bin_greedy (O0 := D0) (u0 := 0) (W0 := W0) (n0 := cl.length) hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl
        cost nt hnt_pw (fun u hu => by have := hnt_ge1 u hu; dsimp only [cost]; omega)
        (fun u _ => hcost_leB u) hlen_nt hnt_sum
        (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) with
      ⟨P1_nt, P3_nt, hPms, hP1l, hP1s, hP3l, hP3s, hrun⟩ | ⟨_, _, _, h0z, _, _⟩
    · exact s5_dm2_W0pos_E3_repair hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all
        h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
        hsum_f nt P1_nt P3_nt cl hnt_pw hrun (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hPms hcl_z hnt_ge1
        hP1l hP3l hP1s hP3s hW0p
        (by rcases hd00_ok with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)) hd
    · exfalso
      have hlen_le_dF : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤ D0 := by
        have haux : ∀ L : List S5Op, (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
          intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
            simp only [List.filter_cons, s5OpsDF]; split_ifs with h1
            · simp at h1; simp; omega
            · omega
        have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
          intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
        simpa [D0, S5Item.dF, happ] using haux ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops)
      clear * - hW0p h0z hlen_le_dF; omega
  · have hW0z : eb0 + ec0 = 0 := by dsimp only [W0] at hW0p; omega
    have hu0z : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
      dsimp only [W0] at hW0p; omega
    have hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
        (((L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter p_pred).length =
        (L.map (fun u => (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter p_pred).length)).sum := by
      intro p_pred L; induction L with | nil => simp | cons a r ih =>
        rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
    have hce : ∀ L : List (Fin (M - 1)), 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum + L.length ≤ (L.map cost).sum := by
      intro L; induction L with | nil => simp | cons a r ih =>
        have hle : 2 * kfn a + u1fn a ≤ D a := by
          have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
            clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
          have h1 := (s5_ops_split_le2 ((b_cur[a.val + 1]'(s5_lt_succ_len hblen a.isLt)).ops ++ (c_in[a.val + 1]'(s5_lt_succ_len hclen a.isLt)).ops) (fun op hop => by
            rcases List.mem_append.mp hop with h | h
            · exact ⟨s5_op_df_ge1 true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
            · exact ⟨s5_op_df_ge1 false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)).2
          dsimp only [kfn, u1fn, D]; rw [S5Item.dF, S5Item.dF, ← happ]; clear * - h1; omega
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        dsimp only [cost] at ih ⊢; clear * - hle ih; omega
    have hmem_nt : ∀ u : Fin (M - 1), 1 ≤ W u + u1fn u → u ∈ nt := fun u hwu => by
      have hpos : 0 < D u + W u := by
        have hle : u1fn u ≤ D u := by
          have haux : ∀ L : List S5Op, (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
            clear * - ; intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
              simp only [List.filter_cons, s5OpsDF]; split_ifs with h1; simp at h1; simp; omega; omega
          have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
            clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
          dsimp only [u1fn, D]; rw [S5Item.dF, S5Item.dF, ← happ]; exact haux _
        clear * - hwu hle; omega
      exact Multiset.mem_coe.mp (by rw [hnt_ms_raw]; exact Multiset.mem_coe.mpr (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hpos]⟩))
    have happly_sep : ∀ (P1_nt P3_nt : List (Fin (M - 1))),
        (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
        P1_nt.length ≤ p - 1 → P3_nt.length ≤ q - 1 →
        (P1_nt.map cost).sum ≤ (t - M) + p - 1 → (P3_nt.map cost).sum ≤ (t - M) + q - 1 →
        1 ≤ (P1_nt.map W).sum + (P1_nt.map u1fn).sum →
        1 ≤ (P3_nt.map W).sum + (P3_nt.map u1fn).sum →
        S5BoxCert d p q t b₁ c₁ d_00 eb_int ec_int b_cur c_in := by
      intro P1_nt P3_nt hPms hP1l hP3l hP1s hP3s h1s h3s
      exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
        js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
        P1_nt P3_nt cl (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hcl_z hP1l hP3l hP1s hP3s
        (by simp only [hflat_flt]
            have hc1' := hce P1_nt; have hc3' := hce P3_nt
            dsimp only [W, u1fn, kfn, cost, D] at h1s h3s hc1' hc3' hP1s hP3s
            exact ⟨by clear * - h1s; omega, by clear * - h3s; omega, by clear * - h3s; omega, by clear * - h1s; omega,
              by clear * - h1s hc1' hP1s hP1l hp2; omega, by clear * - h3s hc3' hP3s hP3l hq3; omega⟩) hd
    by_cases h00 : d_00 = 0 ∨ M = 3
    · rcases hW_sep.resolve_left hW0p with ⟨u1, u2, hne, hwu1, hwu2⟩
      rcases s5_2bin_greedy (O0 := D0) (u0 := 0) (W0 := W0) (n0 := cl.length) hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl
          cost nt hnt_pw (fun u hu => by have := hnt_ge1 u hu; dsimp only [cost]; omega)
          (fun u _ => hcost_leB u) hlen_nt hnt_sum
          (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) with
        ⟨P1_nt, P3_nt, hPms, hP1l, hP1s, hP3l, hP3s, _⟩ | ⟨hM4, hpq_e, hqt_e, h0z, hcl0, hall_t2⟩
      · have hmem_12 : ∀ u : Fin (M - 1), 1 ≤ W u + u1fn u → u ∈ P1_nt ∨ u ∈ P3_nt := fun u hwu => by
          rcases Multiset.mem_add.mp (by rw [hPms]; exact Multiset.mem_coe.mpr (hmem_nt u hwu)) with h | h
          · exact Or.inl (Multiset.mem_coe.mp h)
          · exact Or.inr (Multiset.mem_coe.mp h)
        rcases hmem_12 u1 hwu1 with h1a | h1b <;> rcases hmem_12 u2 hwu2 with h2a | h2b
        · exact s5_dm2_W0z_side_repair hM3 hp2 hq3 hMt1 hMpq hb1 hc1 h00 b_cur c_in hblen hclen
            hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
            heb_tot hec_tot hjs_ne hsum_f P1_nt P3_nt cl (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hcl_z
            (fun u hu => hnt_ge1 u (Multiset.mem_coe.mp (by rw [← hPms]; simpa [Multiset.coe_add] using Multiset.mem_coe.mpr hu)))
            hP1l hP3l hP1s hP3s hW0z hu0z (Or.inr ⟨u1, u2, h1a, h2a, hne, hwu1, hwu2⟩) hd
        · exact happly_sep P1_nt P3_nt hPms hP1l hP3l hP1s hP3s
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h1a)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h1a)
                have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega)
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h2b)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h2b)
                have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega)
        · exact happly_sep P1_nt P3_nt hPms hP1l hP3l hP1s hP3s
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h2a)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h2a)
                have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega)
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h1b)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h1b)
                have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega)
        · exact s5_dm2_W0z_side_repair hM3 hp2 hq3 hMt1 hMpq hb1 hc1 h00 b_cur c_in hblen hclen
            hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
            heb_tot hec_tot hjs_ne hsum_f P1_nt P3_nt cl (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hcl_z
            (fun u hu => hnt_ge1 u (Multiset.mem_coe.mp (by rw [← hPms]; simpa [Multiset.coe_add] using Multiset.mem_coe.mpr hu)))
            hP1l hP3l hP1s hP3s hW0z hu0z (Or.inl ⟨u1, u2, h1b, h2b, hne, hwu1, hwu2⟩) hd
      · have hd0 : d_00 = 0 := h00.resolve_right (by omega)
        subst hM4; subst hpq_e; subst hqt_e
        exact s5_originA1_M4_sym (by omega) hb1 hc1 b_cur c_in hblen hclen hb_all hc_all
          js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
          (fun hpos => by omega) (by dsimp only [D0] at h0z; omega) hW0z
          (fun u => hall_t2 u (Multiset.mem_coe.mp (by
            have hcl_nil : cl = [] := List.eq_nil_of_length_eq_zero hcl0
            rw [hnt_ms_raw]; have hp := hpart_raw; rw [hcl_nil, Multiset.coe_nil, add_zero] at hp; rw [hp]
            exact Multiset.mem_coe.mpr (List.mem_finRange u)))) hd
    · have hpos_or_pre := ((hd00_ok.resolve_left (fun h => h00 (Or.inl h))).resolve_left (fun h => h00 (Or.inr h))).2
      rcases hpos_or_pre.resolve_left hW0p with ⟨u1, u2, hne, hwu1, hwu2, hrem_bd⟩
      rcases s5_dm2_preseed_two (K0 := D0 + W0) (n0 := cl.length) hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl
          cost nt hnd_nt (fun u hu => by have := hnt_ge1 u hu; dsimp only [cost]; omega)
          (fun u _ => hcost_leB u) hlen_nt (by clear * - hnt_sum; omega)
          (hmem_nt u1 hwu1) (hmem_nt u2 hwu2) hne
          (fun v _ h1 h2 => by have := hrem_bd v h1 h2; dsimp only [cost, D, W, D0, W0]; clear * - this; omega) with
        ⟨P1_nt, P3_nt, hPms, hP1l, hP1s, hP3l, hP3s, hsep12⟩
      exact happly_sep P1_nt P3_nt hPms hP1l hP3l hP1s hP3s
        (by rcases hsep12 with ⟨hm, _⟩ | ⟨hm, _⟩
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega)
        (by rcases hsep12 with ⟨_, hm⟩ | ⟨_, hm⟩
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega)


/-! ##### Section 5.5f: Exact `s5FullCap` Allocator, `M = 3` Hub Swap, Re-Saturated Hub Swaps, and `s5_originA1_Dm2_finish` -/



private lemma fin_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] {M : ℕ} (f : Fin M → α) (g : α → β) :
    (∑ i : Fin M, g (f i)) = ((List.ofFn f).map g).sum := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

private theorem main_proof : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n p q t sr b₁ c₁ d0 e0 k0 j di ek O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hO hsr hkt hkf hj hsumf hcost hW0 hd0
  let D (s : Bool) : Fin (n + 3) → ℕ :=
    Fin.cases (3 + d0 + e0 s + k0 s) (fun u => 2 + di u + (if u = j !s then e0 !s else 0) + ek s u)
  let bi (i : Fin (n + 3)) : S5Item := ⟨D true i, (O true i).map (mkDummyOp true)⟩
  let ci (i : Fin (n + 3)) : S5Item := ⟨D false i, (O false i).map (mkDummyOp false)⟩
  let b_cur : List S5Item := List.ofFn bi
  let c_in : List S5Item := List.ofFn ci
  let d_int : List ℕ := List.ofFn di
  let eb_int : List ℕ := List.ofFn (ek true)
  let ec_int : List ℕ := List.ofFn (ek false)
  have hblen : b_cur.length = n + 3 := List.length_ofFn
  have hclen : c_in.length = n + 3 := List.length_ofFn
  have hdil : d_int.length = n + 2 := List.length_ofFn
  have hebl : eb_int.length = n + 2 := List.length_ofFn
  have hecl : ec_int.length = n + 2 := List.length_ofFn
  have hM3 : 3 ≤ n + 3 := by omega
  have hbi_p : ∀ i, s5OpsValid true (bi i).ops ∧ (bi i).ops.map s5OpDF = O true i := fun i => by
    have h := mkDummyOps_props true (O true i) (fun x hx => (hO true i x hx).1); exact ⟨h.1, h.2.1⟩
  have hci_p : ∀ i, s5OpsValid false (ci i).ops ∧ (ci i).ops.map s5OpDF = O false i := fun i => by
    have h := mkDummyOps_props false (O false i) (fun x hx => (hO false i x hx).1); exact ⟨h.1, h.2.1⟩
  have hOps_df : ∀ (ops : List S5Op), s5OpsDF ops = (ops.map s5OpDF).sum := fun ops => by
    induction ops with | nil => rfl | cons x tl ih => simp [s5OpsDF, ih]
  have hOps_u1 : ∀ (ops1 ops2 : List S5Op),
      ((ops1 ++ ops2).filter (fun op => decide (s5OpDF op = 1))).length =
      (ops1.map s5OpDF).count 1 + (ops2.map s5OpDF).count 1 := fun ops1 ops2 => by
    have aux : ∀ (ops : List S5Op), (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
      induction ops with | nil => rfl | cons x tl ih =>
        simp only [List.filter_cons, List.map_cons, List.count_cons]; by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
    rw [List.filter_append, List.length_append, aux, aux]
  have hbi_df : ∀ i, (bi i).dF = (O true i).sum := fun i => by rw [S5Item.dF, hOps_df, (hbi_p i).2]
  have hci_df : ∀ i, (ci i).dF = (O false i).sum := fun i => by rw [S5Item.dF, hOps_df, (hci_p i).2]
  have hD_ge2 : ∀ s i, 2 ≤ D s i := fun s i => Fin.cases (by dsimp [D]; omega) (fun u => by dsimp [D]; omega) i
  have hb_all : ∀ it ∈ b_cur, it.valid true := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨hD_ge2 true i, (hbi_p i).1⟩
  have hc_all : ∀ it ∈ c_in, it.valid false := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨hD_ge2 false i, (hci_p i).1⟩
  have h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    exact (hO true i _ (by rw [← (hbi_p i).2]; exact List.mem_map_of_mem hop)).2
  have h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    exact (hO false i _ (by rw [← (hci_p i).2]; exact List.mem_map_of_mem hop)).2
  have hdf_tot : s5ItemsDF b_cur + s5ItemsDF c_in = ∑ s : Bool, ∑ i : Fin (n + 3), (O s i).sum := by
    rw [Fintype.sum_bool, s5ItemsDF, s5ItemsDF, ← fin_sum_eq_list_map_sum bi S5Item.dF, ← fin_sum_eq_list_map_sum ci S5Item.dF]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => hbi_df i)
    · exact Finset.sum_congr rfl (fun i _ => hci_df i)
  have hdt : d0 + e0 true + e0 false + d_int.sum = sr := by dsimp [d_int]; rw [List.sum_ofFn]; exact hsr
  have hebt : k0 true + eb_int.sum = c₁ := by dsimp [eb_int]; rw [List.sum_ofFn]; exact hkt
  have hect : k0 false + ec_int.sum = b₁ := by dsimp [ec_int]; rw [List.sum_ofFn]; exact hkf
  have hpt : ∀ i (hi : i < n + 2),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = (j false).val then e0 false else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = (j true).val then e0 true else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg := fun i hi => by
    simp only [d_int, eb_int, ec_int, b_cur, c_in, List.getElem_ofFn, bi, ci, D]
    have h1 : (⟨i + 1, by omega⟩ : Fin (n + 3)) = (⟨i, hi⟩ : Fin (n + 2)).succ := rfl
    rw [h1]; simp only [Fin.cases_succ, Fin.ext_iff]; exact ⟨rfl, rfl⟩
  have hcost' : ∀ u : Fin (n + 2),
      1 + ((b_cur[u.val + 1]'(by clear * - hblen; omega)).dF + (c_in[u.val + 1]'(by clear * - hclen; omega)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - (n + 3)) + q - 1 := fun u => by
    have h1 : (⟨u.val + 1, by omega⟩ : Fin (n + 3)) = u.succ := rfl
    simp only [b_cur, c_in, eb_int, ec_int, List.getElem_ofFn, h1, Fin.eta, hbi_df, hci_df]
    have := hcost u; clear * - this; omega
  have hb_ops : ∀ i : Fin (n + 3), (b_cur[i.val]'(hblen.symm ▸ i.isLt)).ops.map s5OpDF = O true i := fun i => by
    simp only [b_cur, List.getElem_ofFn, Fin.eta, (hbi_p i).2]
  have hc_ops : ∀ i : Fin (n + 3), (c_in[i.val]'(hclen.symm ▸ i.isLt)).ops.map s5OpDF = O false i := fun i => by
    simp only [c_in, List.getElem_ofFn, Fin.eta, (hci_p i).2]
  have heb_get : ∀ u : Fin (n + 2), eb_int[u.val]'(hebl.symm ▸ u.isLt) = ek true u := fun u => by
    simp only [eb_int, List.getElem_ofFn, Fin.eta]
  have hec_get : ∀ u : Fin (n + 2), ec_int[u.val]'(hecl.symm ▸ u.isLt) = ek false u := fun u => by
    simp only [ec_int, List.getElem_ofFn, Fin.eta]
  have hsumf' : p + q + t = (2 * (n + 3) + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁ := by
    clear * - hdf_tot hsumf; omega
  have hcert : S5BoxCert (p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) p q t b₁ c₁ d0 eb_int ec_int b_cur c_in :=
    s5_originA1_Dm2_core (d := p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      (j true) (j false) d_int eb_int ec_int hdil hebl hecl hdt (by simp [b_cur, bi, D]) (by simp [c_in, ci, D]) hpt
      hebt hect hj hsumf' hcost'
      (Or.inl (by rw [hOps_u1]; have hb0 := hb_ops 0; have hc0 := hc_ops 0; simp only [Fin.val_zero] at hb0 hc0; rw [hb0, hc0]; clear * - hW0; omega))
      (Or.inl hd0) rfl
  rcases hcert n hblen hclen hebl hecl with ⟨m, P, tg, hlen, hd0', hforb, hm, hF0, hF1, hF2, hW⟩
  have hO_eq : ∀ s i, (if s then b_cur[i.val]'(by omega) else c_in[i.val]'(by omega)).ops.map s5OpDF = O s i := fun s i => by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, hc_ops i]
    · simp only [↓reduceIte, hb_ops i]
  exact ⟨m, P, tg, fun s i => by rw [← hO_eq s i]; exact hlen s i, hd0', hforb, hm,
    by simpa only [hO_eq] using hF0, by simpa only [hO_eq] using hF1, by simpa only [hO_eq] using hF2,
    fun k => by simpa only [heb_get, hec_get] using hW k⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2.main_proof
