import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H4.R1.H2.R1.H4 (fam3_46/53 Dm >= 3) Cert Reduction

Reduces the F3-A famII3 / fam3 Dm >= 3 terminal certificate obligation via DMGE3 (H1) and BOX (H2) certificate leaves.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1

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


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum


private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in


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


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


private lemma list_cap_alloc : ∀ (caps : List ℕ) (s : ℕ), s ≤ caps.sum →
    ∃ (d : List ℕ) (hd : d.length = caps.length),
      (∀ i (hi : i < caps.length), d[i]'(hd.symm ▸ hi) ≤ caps[i]'hi) ∧ d.sum = s
  | [], s, hs => ⟨[], rfl, fun _ hi => by simp at hi, by simp at hs; exact hs.symm⟩
  | a :: r, s, hs => by
    let d0 := min a s
    rcases list_cap_alloc r (s - d0) (by simp only [List.sum_cons] at hs; dsimp only [d0]; omega) with
      ⟨dr, hdr, hle, hsum⟩
    refine ⟨d0 :: dr, by simp [hdr], fun i hi => ?_, by simp only [List.sum_cons, hsum]; dsimp only [d0]; omega⟩
    cases i with
    | zero => simp only [List.getElem_cons_zero]; dsimp only [d0]; omega
    | succ k => exact hle k (Nat.lt_of_succ_lt_succ hi)


private def s5ItemO (it : S5Item) : ℕ :=
  ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum


private lemma s5Item_dF_eq_u1_add_O (it : S5Item) (h1 : ∀ op ∈ it.ops, 1 ≤ s5OpDF op) :
    it.dF = it.u1 + s5ItemO it := by
  rcases it with ⟨deg, ops⟩
  dsimp only [S5Item.dF, S5Item.u1, s5ItemU1, s5ItemO] at h1 ⊢
  induction ops with
  | nil => simp [s5OpsDF]
  | cons a r ih =>
    have ha := h1 a (by simp)
    have ihr := ih (fun q hq => h1 q (by simp [hq]))
    simp only [s5OpsDF, List.filter_cons]
    by_cases h2 : 2 ≤ s5OpDF a
    · simp [h2, show ¬ s5OpDF a = 1 by clear * - h2; omega]; clear * - ihr; omega
    · have heq1 : s5OpDF a = 1 := by clear * - ha h2; omega
      simp [heq1]; clear * - ihr; omega


private lemma s5Item_u1_only_O0 (it : S5Item) (h1 : ∀ op ∈ it.ops, s5OpDF op = 1) :
    s5ItemO it = 0 ∧ it.u1 = it.dF := by
  have hO : s5ItemO it = 0 := by
    dsimp only [s5ItemO]
    have hflt : it.ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
      List.filter_eq_nil_iff.mpr (fun q hq => by simp [h1 q hq])
    simp [hflt]
  have hsp := s5Item_dF_eq_u1_add_O it (fun q hq => by rw [h1 q hq])
  exact ⟨hO, by clear * - hO hsp; omega⟩


private lemma s5_F3A_dmge3_close_alloc_bge3_shift {M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF b_cur + s5ItemsDF c_in)
    (hDm_ex : Dm ≤ s5ItemsDF c_in)
    (hub_b : 3 + sr + s5ItemsDF b_cur ≤ M + b₁)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hds_z : d_start = 0) (hde_z : d_end = 0) (js je : Fin (M - 1))
    (hpt0 : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (u0 : Fin (M - 1))
    (hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
      eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0)
    (heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁)
    (hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁)
    (hb_ge3 : ∀ it ∈ b_cur, 3 ≤ it.deg) (hE3 : 3 ≤ b₁ + c₁)
    (hCu3_dom : ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
      (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) :
    ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
      (∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
        (ebi'[w.val]'(hebl'.symm ▸ w.isLt) + eci'[w.val]'(hecl'.symm ▸ w.isLt)) ≤ (t - M) + q - 1) ∧
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt) ∧
        1 ≤ ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt) := by
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons a r ih =>
      intro idx hidx val; cases idx with
      | zero => simp; clear * - ; omega
      | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[v.val + 1]'(s5_lt_succ_len hL v.isLt)).dF ≤ s5ItemsDF L := fun L hL v => by
    cases L with
    | nil => simp at hL; omega
    | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); omega
  have hdi_pos : ∀ v : Fin (M - 1), v ≠ u0 → 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := fun v hv => by
    have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
    have h3 := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
    clear * - h hz h3; omega
  let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
  have hv_ne : v ≠ u0 := fun h => by
    have := congrArg Fin.val h; dsimp only [v] at this
    split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
  have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
  have hv_di1 : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := hdi_pos v hv_ne
  set di' := (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)).set v.val (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
  set ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
  set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
  have hdi'_l : di'.length = M - 1 := by simp [di', hdil]
  have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
  have heci'_l : eci'.length = M - 1 := by simp [eci', hecl]
  have hdi'_s : di'.sum = d_int.sum := by
    have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    have h2 := hsum_set (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)) v.val (by simp [hdil])
      (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
    have hg : (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1))[v.val]'(by simp [hdil]) =
        d_int[v.val]'(hdil.symm ▸ v.isLt) := by rw [List.getElem_set_ne (Ne.symm hne_val)]
    rw [hg] at h2; dsimp only [di']; clear * - h1 h2 hv_di1; omega
  have hebi'_s : eb0 + ebi'.sum = c₁ := by
    have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
    have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) v.val (by simp [hebl]) 1
    have hg : (eb_int.set u0.val (c₁ - 1))[v.val]'(by simp [hebl]) = 0 := by
      rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
    rw [hg] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1; omega
  have heci'_s : ec0 + eci'.sum = b₁ := by
    have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
    have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
    have hg : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
      rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
    rw [hg] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1; omega
  refine ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, by clear * - hd_tot hdi'_s; omega, fun i hi => ?_, hebi'_s, heci'_s, fun w => ?_,
    u0, v, hv_ne.symm, by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hE3 hb1 hc1; omega,
    by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩
  · have h := hpt0 i hi; simp only [hds_z, hde_z, ite_self, add_zero]
    by_cases hiu : i = u0.val
    · subst hiu; simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
      clear * - h heb_u0 hec_u0 hb1 hc1; omega
    · by_cases hiv : i = v.val
      · subst hiv; have hvz := hu0_uniq v hv_ne
        simp only [di', ebi', eci', List.getElem_set_self]; clear * - h hvz hv_di1; omega
      · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h
  · by_cases hwu : w = u0
    · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
      have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hb1 hc1; omega
    · by_cases hwv : w = v
      · subst w; simp only [ebi', eci', List.getElem_set_self]
        have hB0_v := hsum0_v b_cur hblen v
        have hC0_v := hsum0_v c_in hclen v
        have hcv_3 : 3 ≤ (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg := by
          have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
        have hC_le := hCu3_dom v hcv_3
        have hsr_ge : M - 2 ≤ sr := by
          have hdis : M - 2 ≤ d_int.sum := by
            have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, d_int[k.val]'(hdil.symm ▸ k.isLt) := by
              calc M - 2 = ∑ _ ∈ Finset.univ.erase u0, 1 := by
                    clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ u0)]; omega
                _ ≤ _ := Finset.sum_le_sum (fun k hk => hdi_pos k (Finset.ne_of_mem_erase hk))
            clear * - hle; omega
          clear * - hd_tot hdis; omega
        clear * - hM3 hpq hq3 hqt hMt1 hb1 hc1 hE3 hDm3 hsum_f hDm_ex hub_b hsr_ge hB0_v hC0_v hC_le; omega
      · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
        have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
        simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
        exact hcost_leB w


private lemma s5_items_u1_add_Dm_le_dF {L : List S5Item} {Dm : ℕ}
    (h1 : ∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op)
    (hex : ∃ y ∈ L, Dm ≤ s5ItemO y) :
    s5ItemsU1 L + Dm ≤ s5ItemsDF L := by
  have hsum_O : s5ItemsDF L = s5ItemsU1 L + (L.map s5ItemO).sum := by
    dsimp only [s5ItemsDF, s5ItemsU1]; clear hex; induction L with
    | nil => simp
    | cons a tl ih =>
      have ha := s5Item_dF_eq_u1_add_O a (h1 a (by simp))
      dsimp only [S5Item.u1] at ha
      have htl := ih (fun it hit => h1 it (by simp [hit]))
      simp only [List.map_cons, List.sum_cons]; clear * - ha htl; omega
  rcases hex with ⟨y, hy_in, hy_O⟩
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemO) hy_in)
  clear * - hsum_O hle hy_O; omega


private lemma s5h_map_sum_pair_le {α : Type*} (f : α → ℕ) (L : List α) {i : ℕ}
    (h0 : 0 < L.length) (hi : i + 1 < L.length) :
    f (L[0]'h0) + f (L[i + 1]'hi) ≤ (L.map f).sum := by
  cases L with
  | nil => simp at h0
  | cons a tl =>
    simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    have htl := List.le_sum_of_mem (List.mem_map_of_mem (f := f) (List.getElem_mem (l := tl) (n := i) (by simpa using hi)))
    omega

/-! ##### Section 5.5h: Origin A1 `F3-A` Block 3 (`5 ≤ bf[0].deg ∧ 5 ≤ cf[0].deg`) & Master Wiring -/


private lemma s5_alloc_trade_d00_to_dend {M sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (b_cur c_in : List S5Item) (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hdt : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0e : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0e : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (hebt : eb0 + eb_int.sum = c₁) (_hect : ec0 + ec_int.sum = b₁)
    (_hne : 0 < d_start → 0 < d_end → js ≠ je)
    (hxor : 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0)
    (je' : Fin (M - 1)) (hje'_eq : 0 < d_end → je' = je) (hje'_ne : 0 < d_start → js ≠ je') :
    let δ := min d_00 (eb_int[je'.val]'(by clear * - je' hebl; omega))
    let eb_int' := eb_int.set je'.val (eb_int[je'.val]'(by clear * - je' hebl; omega) - δ)
    eb_int'.length = M - 1 ∧
    (d_00 - δ) + d_start + (d_end + δ) + d_int.sum = sr ∧
    3 + (d_00 - δ) + d_start + (eb0 + δ) = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
    3 + (d_00 - δ) + (d_end + δ) + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
    (∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je'.val then d_end + δ else 0) + eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
    (eb0 + δ) + eb_int'.sum = c₁ ∧
    (0 < d_start → 0 < d_end + δ → js ≠ je') ∧
    (0 < (d_00 - δ) + d_start + (d_end + δ) → ∀ i (hi : i < M - 1),
      eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
    (∀ i (hi : i < M - 1), eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) ≤ eb_int[i]'(hebl.symm ▸ hi)) := by
  intro δ eb_int'
  have hδ1 : δ ≤ d_00 := Nat.min_le_left _ _
  have hδ2 : δ ≤ eb_int[je'.val]'(by clear * - je' hebl; omega) := Nat.min_le_right _ _
  have hebl' : eb_int'.length = M - 1 := by simp [eb_int', hebl]
  have hsum_set : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length) (v : ℕ),
      (L.set k v).sum + L[k]'hk = L.sum + v := by
    intro L; induction L with
    | nil => intro k hk; simp at hk
    | cons a r ih =>
      intro k hk v; cases k with
      | zero => simp; omega
      | succ j =>
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
        have h1 := ih j (by simp at hk; clear * - hk; omega) v; clear * - h1; omega
  have hsum_eb' : eb_int'.sum + δ = eb_int.sum := by
    have h1 := hsum_set eb_int je'.val (by clear * - je' hebl; omega) (eb_int[je'.val]'(by clear * - je' hebl; omega) - δ)
    dsimp only [eb_int']; clear * - h1 hδ2; omega
  have hle_i : ∀ i (hi : i < M - 1), eb_int'[i]'(hebl'.symm ▸ hi) ≤ eb_int[i]'(hebl.symm ▸ hi) := by
    intro i hi; dsimp only [eb_int']
    by_cases heq : i = je'.val
    · subst heq; rw [List.getElem_set_self]; clear * - hδ2; omega
    · rw [List.getElem_set_ne (Ne.symm heq)]
  refine ⟨hebl', by clear * - hdt hδ1; omega, by clear * - hb0e hδ1; omega, by clear * - hc0e hδ1; omega,
    fun i hi => ?_, by clear * - hebt hsum_eb'; omega, fun hs _ => hje'_ne hs, fun hpos i hi => ?_, hle_i⟩
  · have hpti := hpt i hi
    refine ⟨?_, hpti.2⟩
    dsimp only [eb_int']
    by_cases h1 : i = je'.val
    · subst h1; rw [List.getElem_set_self, if_pos rfl]
      by_cases hde0 : d_end = 0
      · simp only [hde0, ite_self, Nat.zero_add, add_zero] at hpti ⊢; clear * - hpti hδ2; omega
      · have hje_eq := hje'_eq (by clear * - hde0; omega)
        rw [← hje_eq, if_pos rfl] at hpti; clear * - hpti hδ2; omega
    · rw [List.getElem_set_ne (Ne.symm h1), if_neg h1]
      by_cases hde0 : d_end = 0
      · simp only [hde0, ite_self, add_zero] at hpti ⊢; exact hpti.1
      · have hje_eq := hje'_eq (by clear * - hde0; omega)
        rw [← hje_eq, if_neg h1] at hpti; exact hpti.1
  · have hpos0 : 0 < d_00 + d_start + d_end := by clear * - hpos hδ1; omega
    rcases hxor hpos0 i hi with h1 | h2
    · left; have := hle_i i hi; clear * - this h1; omega
    · exact Or.inr h2


private lemma s5_alloc_trade_ds_to_dint {M sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (b_cur c_in : List S5Item) (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hdt : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0e : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (_hc0e : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (hebt : eb0 + eb_int.sum = c₁) (_hect : ec0 + ec_int.sum = b₁)
    (hne : 0 < d_start → 0 < d_end → js ≠ je)
    (hxor : 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) :
    let δ := min d_start (eb_int[js.val]'(hebl.symm ▸ js.isLt))
    let d_int' := d_int.set js.val (d_int[js.val]'(hdil.symm ▸ js.isLt) + δ)
    let eb_int' := eb_int.set js.val (eb_int[js.val]'(hebl.symm ▸ js.isLt) - δ)
    d_int'.length = M - 1 ∧ eb_int'.length = M - 1 ∧
    d_00 + (d_start - δ) + d_end + d_int'.sum = sr ∧
    3 + d_00 + (d_start - δ) + (eb0 + δ) = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
    (∀ i (hi : i < M - 1),
      2 + d_int'[i]'(by simp [d_int', hdil]; clear * - hi; omega) + (if i = je.val then d_end else 0) + eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int'[i]'(by simp [d_int', hdil]; clear * - hi; omega) + (if i = js.val then d_start - δ else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
    (eb0 + δ) + eb_int'.sum = c₁ ∧
    (0 < d_start - δ → 0 < d_end → js ≠ je) ∧
    (0 < d_00 + (d_start - δ) + d_end → ∀ i (hi : i < M - 1),
      eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
    (∀ i (hi : i < M - 1), eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) ≤ eb_int[i]'(hebl.symm ▸ hi)) := by
  intro δ d_int' eb_int'
  have hδ1 : δ ≤ d_start := Nat.min_le_left _ _
  have hδ2 : δ ≤ eb_int[js.val]'(hebl.symm ▸ js.isLt) := Nat.min_le_right _ _
  have hsum_set : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length) (v : ℕ),
      (L.set k v).sum + L[k]'hk = L.sum + v := by
    intro L; induction L with
    | nil => intro k hk; simp at hk
    | cons a r ih =>
      intro k hk v; cases k with
      | zero => simp; omega
      | succ j =>
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
        have h1 := ih j (by simp at hk; clear * - hk; omega) v; clear * - h1; omega
  have hsd : d_int'.sum = d_int.sum + δ := by
    have h1 := hsum_set d_int js.val (by clear * - js hdil; omega) (d_int[js.val]'(hdil.symm ▸ js.isLt) + δ)
    dsimp only [d_int']; clear * - h1; omega
  have hse : eb_int'.sum + δ = eb_int.sum := by
    have h1 := hsum_set eb_int js.val (by clear * - js hebl; omega) (eb_int[js.val]'(hebl.symm ▸ js.isLt) - δ)
    dsimp only [eb_int']; clear * - h1 hδ2; omega
  have hle_i : ∀ i (hi : i < M - 1), eb_int'[i]'(by simp [eb_int', hebl]; clear * - hi; omega) ≤ eb_int[i]'(hebl.symm ▸ hi) := by
    intro i hi; dsimp only [eb_int']
    by_cases heq : i = js.val
    · subst heq; rw [List.getElem_set_self]; clear * - hδ2; omega
    · rw [List.getElem_set_ne (Ne.symm heq)]
  refine ⟨by simp [d_int', hdil], by simp [eb_int', hebl], by clear * - hdt hsd hδ1; omega,
    by clear * - hb0e hδ1; omega, fun i hi => ?_, by clear * - hebt hse; omega,
    fun hs hd => hne (by clear * - hs hδ1; omega) hd, fun hpos i hi => ?_, hle_i⟩
  · have hpti := hpt i hi; dsimp only [d_int', eb_int']
    by_cases h1 : i = js.val
    · subst h1; rw [List.getElem_set_self, List.getElem_set_self, if_pos rfl]
      rw [if_pos rfl] at hpti; exact ⟨by clear * - hpti hδ2; omega, by clear * - hpti hδ1; omega⟩
    · rw [List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h1), if_neg h1]
      rw [if_neg h1] at hpti; exact hpti
  · have hpos0 : 0 < d_00 + d_start + d_end := by clear * - hpos hδ1; omega
    rcases hxor hpos0 i hi with h1 | h2
    · left; have := hle_i i hi; clear * - this h1; omega
    · exact Or.inr h2


private lemma s5_alloc_balance_u_arith {bu cu du E0 k : ℕ}
    (h1 : du + k ≤ min bu cu)
    (hgt : E0 + 2 < 2 * ((bu - du) + (cu - du)))
    (hk : k = (2 * ((bu - du) + (cu - du)) - (E0 + 2) + 3) / 4) :
    2 * ((bu - (du + k)) + (cu - (du + k))) ≤ E0 + 2 := by
  have hbu : du + k ≤ bu := le_trans h1 (Nat.min_le_left _ _)
  have hcu : du + k ≤ cu := le_trans h1 (Nat.min_le_right _ _)
  clear * - hbu hcu hgt hk; omega


private lemma s5_alloc_balance_i_arith {bi ci di di' Wu E0 k : ℕ}
    (hle_i : di ≤ min bi ci) (hle_oth : di' ≤ di) (hdrop : di - di' ≤ k)
    (hWu_Wi : Wu + ((bi - di) + (ci - di)) ≤ E0) (hgt : E0 + 2 < 2 * Wu)
    (hk : k ≤ (2 * Wu - (E0 + 2) + 3) / 4) :
    2 * ((bi - di') + (ci - di')) ≤ E0 + 2 := by
  have hbi : di ≤ bi := le_trans hle_i (Nat.min_le_left _ _)
  have hci : di ≤ ci := le_trans hle_i (Nat.min_le_right _ _)
  clear * - hbi hci hle_oth hdrop hWu_Wi hgt hk; omega


private lemma s5_alloc_balance_sum_id {M : ℕ} (b_cur c_in : List S5Item) (D : List ℕ)
    (hblen : b_cur.length = M) (hclen : c_in.length = M) (hDl : D.length = M - 1)
    (hDle : ∀ i (hi : i < M - 1), D[i]'(hDl.symm ▸ hi) ≤
      min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2)
          ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2)) :
    (∑ j : Fin (M - 1), (((b_cur[j.val + 1]'(s5_lt_succ_len hblen j.isLt)).deg - 2 - D[j.val]'(hDl.symm ▸ j.isLt)) +
      ((c_in[j.val + 1]'(s5_lt_succ_len hclen j.isLt)).deg - 2 - D[j.val]'(hDl.symm ▸ j.isLt)))) + 2 * D.sum =
    ∑ j : Fin (M - 1), (((b_cur[j.val + 1]'(s5_lt_succ_len hblen j.isLt)).deg - 2) +
      ((c_in[j.val + 1]'(s5_lt_succ_len hclen j.isLt)).deg - 2)) := by
  have hDs : D.sum = ∑ j : Fin (M - 1), D[j.val]'(hDl.symm ▸ j.isLt) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hDl]); intro i hi _; simp
  rw [hDs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := hDle j.val j.isLt
  have hb : D[j.val]'(hDl.symm ▸ j.isLt) ≤ (b_cur[j.val + 1]'(s5_lt_succ_len hblen j.isLt)).deg - 2 :=
    le_trans h1 (Nat.min_le_left _ _)
  have hc : D[j.val]'(hDl.symm ▸ j.isLt) ≤ (c_in[j.val + 1]'(s5_lt_succ_len hclen j.isLt)).deg - 2 :=
    le_trans h1 (Nat.min_le_right _ _)
  clear * - hb hc; omega


private lemma s5_alloc_balance_di_drop {M sr u k : ℕ} (d_int d_oth : List ℕ)
    (hdil : d_int.length = M - 1) (hdoth_l : d_oth.length = M - 1)
    (huM : u < M - 1) (hsum : d_int.sum = sr)
    (hdoth_sum : d_oth.sum = sr - (d_int[u]'(hdil.symm ▸ huM) + k))
    (hdoth_u0 : d_oth[u]'(hdoth_l.symm ▸ huM) = 0)
    (hk_sr : k ≤ sr - d_int[u]'(hdil.symm ▸ huM))
    (hle_oth : ∀ j : Fin (M - 1), j.val ≠ u → d_oth[j.val]'(hdoth_l.symm ▸ j.isLt) ≤ d_int[j.val]'(hdil.symm ▸ j.isLt))
    (i : ℕ) (hi : i < M - 1) (hiu : i ≠ u) :
    d_int[i]'(hdil.symm ▸ hi) - d_oth[i]'(hdoth_l.symm ▸ hi) ≤ k := by
  have hsum_d : d_int.sum = ∑ j : Fin (M - 1), d_int[j.val]'(hdil.symm ▸ j.isLt) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro r hr _; simp
  have hos : d_oth.sum = ∑ j : Fin (M - 1), d_oth[j.val]'(hdoth_l.symm ▸ j.isLt) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdoth_l]); intro r hr _; simp
  have hsub : ∀ j ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)),
      (d_int[j.val]'(hdil.symm ▸ j.isLt) - d_oth[j.val]'(hdoth_l.symm ▸ j.isLt)) +
      d_oth[j.val]'(hdoth_l.symm ▸ j.isLt) = d_int[j.val]'(hdil.symm ▸ j.isLt) := fun j hj => by
    have := hle_oth j (fun h => Finset.ne_of_mem_erase hj (Fin.ext h)); clear * - this; omega
  have hs1 := Finset.sum_congr rfl hsub; rw [Finset.sum_add_distrib] at hs1
  have hd_er : ∑ j ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)), d_int[j.val]'(hdil.symm ▸ j.isLt) =
      sr - d_int[u]'(hdil.symm ▸ huM) := by
    rw [hsum_d, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, huM⟩ : Fin (M - 1)))] at hsum
    dsimp only at hsum; clear * - hsum; omega
  have ho_er : ∑ j ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)), d_oth[j.val]'(hdoth_l.symm ▸ j.isLt) =
      sr - (d_int[u]'(hdil.symm ▸ huM) + k) := by
    rw [hos, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, huM⟩ : Fin (M - 1))), hdoth_u0, Nat.zero_add] at hdoth_sum
    exact hdoth_sum
  rw [hd_er, ho_er] at hs1
  have hsum_diff : ∑ j ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)),
      (d_int[j.val]'(hdil.symm ▸ j.isLt) - d_oth[j.val]'(hdoth_l.symm ▸ j.isLt)) = k := by
    clear * - hs1 hk_sr; omega
  have hmem : (⟨i, hi⟩ : Fin (M - 1)) ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)) :=
    Finset.mem_erase.mpr ⟨fun h => hiu (congrArg Fin.val h), Finset.mem_univ _⟩
  have hle1 := Finset.single_le_sum (f := fun j : Fin (M - 1) =>
      d_int[j.val]'(hdil.symm ▸ j.isLt) - d_oth[j.val]'(hdoth_l.symm ▸ j.isLt))
    (fun _ _ => Nat.zero_le _) hmem
  rw [hsum_diff] at hle1; exact hle1


private lemma s5_alloc_balance_dint :
    ∀ (fuel : ℕ) {M sr : ℕ} (b_cur c_in : List S5Item) (d_int : List ℕ)
      (_ : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
      (_ : ∀ it ∈ b_cur, 2 ≤ it.deg) (_ : ∀ it ∈ c_in, 2 ≤ it.deg)
      (hdil : d_int.length = M - 1) (_ : d_int.sum = sr)
      (_ : ∀ i (hi : i < M - 1), d_int[i]'(hdil.symm ▸ hi) ≤
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2))
      (_ : sr ≤ fuel),
      ∃ (d_int' : List ℕ) (hdil' : d_int'.length = M - 1),
        d_int'.sum = sr ∧
        (∀ i (hi : i < M - 1), d_int'[i]'(hdil'.symm ▸ hi) ≤
          min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2)) ∧
        (∀ i (hi : i < M - 1),
          let ebi := (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2 - d_int'[i]'(hdil'.symm ▸ hi)
          let eci := (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2 - d_int'[i]'(hdil'.symm ▸ hi)
          let E_tot := ∑ j : Fin (M - 1), (((b_cur[j.val + 1]'(s5_lt_succ_len hblen j.isLt)).deg - 2 - d_int'[j.val]'(hdil'.symm ▸ j.isLt)) +
            ((c_in[j.val + 1]'(s5_lt_succ_len hclen j.isLt)).deg - 2 - d_int'[j.val]'(hdil'.symm ▸ j.isLt)))
          2 * (ebi + eci) ≤ E_tot + 2 ∨ ebi = 0 ∨ eci = 0 ∨ d_int'[i]'(hdil'.symm ▸ hi) = sr) := by
  intro _fuel M sr b_cur c_in d_int _hM3 hblen hclen _hb2 _hc2 hdil hsum hle _hfuel
  let W : Fin (M - 1) → ℕ := fun j =>
    ((b_cur[j.val + 1]'(s5_lt_succ_len hblen j.isLt)).deg - 2 - d_int[j.val]'(hdil.symm ▸ j.isLt)) +
    ((c_in[j.val + 1]'(s5_lt_succ_len hclen j.isLt)).deg - 2 - d_int[j.val]'(hdil.symm ▸ j.isLt))
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = ∑ j : Fin (M - 1), W j := ⟨_, rfl⟩
  by_cases hall : ∀ i (hi : i < M - 1),
      let ebi := (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2 - d_int[i]'(hdil.symm ▸ hi)
      let eci := (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2 - d_int[i]'(hdil.symm ▸ hi)
      2 * (ebi + eci) ≤ E0 + 2 ∨ ebi = 0 ∨ eci = 0 ∨ d_int[i]'(hdil.symm ▸ hi) = sr
  · refine ⟨d_int, hdil, hsum, hle, fun i hi => ?_⟩
    simpa only [← hE0, W] using hall i hi
  · rcases not_forall.mp hall with ⟨u, hu⟩
    rcases not_forall.mp hu with ⟨huM, h⟩
    dsimp only at h
    rcases not_or.mp h with ⟨hgt0, _⟩
    have hgt : E0 + 2 < 2 * W ⟨u, huM⟩ := Nat.lt_of_not_le hgt0
    obtain ⟨du, hdu⟩ : ∃ du, du = d_int[u]'(hdil.symm ▸ huM) := ⟨_, rfl⟩
    obtain ⟨cap_u, hcap_u⟩ : ∃ cap_u, cap_u =
        min ((b_cur[u + 1]'(by clear * - huM hblen; omega)).deg - 2)
            ((c_in[u + 1]'(by clear * - huM hclen; omega)).deg - 2) := ⟨_, rfl⟩
    obtain ⟨need, hneed⟩ : ∃ need, need = (2 * W ⟨u, huM⟩ - (E0 + 2) + 3) / 4 := ⟨_, rfl⟩
    obtain ⟨k, hk_def⟩ : ∃ k, k = min (min (sr - du) (cap_u - du)) need := ⟨_, rfl⟩
    have hk_sr : k ≤ sr - du := hk_def ▸ le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hk_cap : k ≤ cap_u - du := hk_def ▸ le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hk_need : k ≤ need := hk_def ▸ Nat.min_le_right _ _
    have hdu_sr : du ≤ sr := by
      have := List.le_sum_of_mem (List.getElem_mem (l := d_int) (n := u) (hdil.symm ▸ huM))
      rw [← hdu] at this; clear * - this hsum; omega
    have hdu_cap : du ≤ cap_u := by rw [hdu, hcap_u]; exact hle u huM
    have hsum_d : d_int.sum = ∑ j : Fin (M - 1), d_int[j.val]'(hdil.symm ▸ j.isLt) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
    have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
        (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
      intro L; induction L with | nil => intro idx hidx; simp at hidx | cons a r ihr =>
        intro idx hidx val; cases idx with | zero => simp; ac_rfl | succ j =>
          simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
          have := ihr j (by simp at hidx; clear * - hidx; omega) val; clear * - this; omega
    let caps_oth := List.ofFn (fun j : Fin (M - 1) => if j.val = u then 0 else d_int[j.val]'(hdil.symm ▸ j.isLt))
    have hcaps_oth_sum : caps_oth.sum = sr - du := by
      dsimp only [caps_oth]; rw [List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, huM⟩ : Fin (M - 1)))]
      simp only [↓reduceIte, Nat.zero_add]
      have hcongr : ∑ x ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)), (if x.val = u then 0 else d_int[x.val]'(hdil.symm ▸ x.isLt)) =
          ∑ x ∈ Finset.univ.erase (⟨u, huM⟩ : Fin (M - 1)), d_int[x.val]'(hdil.symm ▸ x.isLt) :=
        Finset.sum_congr rfl fun x hx => if_neg (fun h => Finset.ne_of_mem_erase hx (Fin.ext h))
      rw [hcongr]
      have htot := hsum_d; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, huM⟩ : Fin (M - 1)))] at htot
      rw [← hdu] at htot; clear * - htot hsum; omega
    have hrem_le : sr - (du + k) ≤ caps_oth.sum := by rw [hcaps_oth_sum]; clear * - hk_sr; omega
    rcases list_cap_alloc caps_oth (sr - (du + k)) hrem_le with ⟨d_oth, hdoth_l, hdoth_le, hdoth_sum⟩
    have hdoth_l' : d_oth.length = M - 1 := by simp [caps_oth] at hdoth_l; exact hdoth_l
    have hdoth_u0 : d_oth[u]'(hdoth_l'.symm ▸ huM) = 0 := by
      have := hdoth_le u (by simp [caps_oth]; exact huM); simp [caps_oth] at this; exact this
    obtain ⟨d_fin, hd_fin_eq⟩ : ∃ d_fin : List ℕ, d_fin = d_oth.set u (du + k) := ⟨_, rfl⟩
    have hdf_l : d_fin.length = M - 1 := by rw [hd_fin_eq]; simp [hdoth_l']
    have hdf_get : ∀ i (hi : i < M - 1), d_fin[i]'(hdf_l.symm ▸ hi) =
        if i = u then du + k else d_oth[i]'(hdoth_l'.symm ▸ hi) := fun i hi => by
      subst hd_fin_eq; by_cases hiu : i = u
      · subst i; rw [List.getElem_set_self, if_pos rfl]
      · rw [List.getElem_set_ne (Ne.symm hiu), if_neg hiu]
    have hdf_sum : d_fin.sum = sr := by
      have h1 := hsum_set d_oth u (hdoth_l'.symm ▸ huM) (du + k)
      rw [← hd_fin_eq, hdoth_u0, add_zero] at h1
      have hdu_le_sr : du + k ≤ sr := by clear * - hk_sr hdu_sr; omega
      clear * - h1 hdoth_sum hdu_le_sr; omega
    have hdf_le : ∀ i (hi : i < M - 1), d_fin[i]'(hdf_l.symm ▸ hi) ≤
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := fun i hi => by
      rw [hdf_get i hi]; by_cases hiu : i = u
      · subst i; rw [if_pos rfl, ← hcap_u]; clear * - hk_cap hdu_cap; omega
      · rw [if_neg hiu]
        have h1 := hdoth_le i (by simp [caps_oth]; exact hi)
        simp only [caps_oth, List.getElem_ofFn, hiu, ↓reduceIte] at h1
        exact le_trans h1 (hle i hi)
    have hEtot_eq : (∑ j : Fin (M - 1), (((b_cur[j.val + 1]'(s5_lt_succ_len hblen j.isLt)).deg - 2 - d_fin[j.val]'(hdf_l.symm ▸ j.isLt)) +
          ((c_in[j.val + 1]'(s5_lt_succ_len hclen j.isLt)).deg - 2 - d_fin[j.val]'(hdf_l.symm ▸ j.isLt)))) = E0 := by
      have h1 := s5_alloc_balance_sum_id b_cur c_in d_fin hblen hclen hdf_l hdf_le
      have h2 := s5_alloc_balance_sum_id b_cur c_in d_int hblen hclen hdil hle
      rw [hdf_sum] at h1; rw [hsum] at h2; rw [hE0]; dsimp only [W]; clear * - h1 h2; omega
    refine ⟨d_fin, hdf_l, hdf_sum, hdf_le, fun i hi => ?_⟩
    dsimp only; rw [hEtot_eq]
    by_cases hiu : i = u
    · subst i; rw [hdf_get u huM, if_pos rfl]
      by_cases hk1 : k = sr - du
      · exact Or.inr (Or.inr (Or.inr (by clear * - hk1 hdu_sr; omega)))
      · by_cases hk2 : k = cap_u - du
        · have hmin : du + k = min ((b_cur[u + 1]'(by clear * - huM hblen; omega)).deg - 2) ((c_in[u + 1]'(by clear * - huM hclen; omega)).deg - 2) := by
            rw [← hcap_u]; clear * - hk2 hdu_cap; omega
          by_cases hbc : (b_cur[u + 1]'(by clear * - huM hblen; omega)).deg ≤ (c_in[u + 1]'(by clear * - huM hclen; omega)).deg
          · exact Or.inr (Or.inl (by clear * - hmin hbc; omega))
          · exact Or.inr (Or.inr (Or.inl (by clear * - hmin hbc; omega)))
        · have hk3 : k = need := by
            rcases min_choice (min (sr - du) (cap_u - du)) need with h1 | h1
            · rcases min_choice (sr - du) (cap_u - du) with h2 | h2
              · exact absurd (hk_def.trans (h1.trans h2)) hk1
              · exact absurd (hk_def.trans (h1.trans h2)) hk2
            · exact hk_def.trans h1
          left
          have h1 : du + k ≤ min ((b_cur[u + 1]'(by clear * - huM hblen; omega)).deg - 2) ((c_in[u + 1]'(by clear * - huM hclen; omega)).deg - 2) := by
            rw [← hcap_u]; clear * - hk_cap hdu_cap; omega
          have hgt' : E0 + 2 < 2 * (((b_cur[u + 1]'(by clear * - huM hblen; omega)).deg - 2 - du) +
              ((c_in[u + 1]'(by clear * - huM hclen; omega)).deg - 2 - du)) := by
            rw [hdu]; exact hgt
          have hk' : k = (2 * (((b_cur[u + 1]'(by clear * - huM hblen; omega)).deg - 2 - du) +
              ((c_in[u + 1]'(by clear * - huM hclen; omega)).deg - 2 - du)) - (E0 + 2) + 3) / 4 := by
            rw [hk3, hneed, hdu]
          exact s5_alloc_balance_u_arith h1 hgt' hk'
    · left; rw [hdf_get i hi, if_neg hiu]
      have hle_oth : ∀ j : Fin (M - 1), j.val ≠ u → d_oth[j.val]'(hdoth_l'.symm ▸ j.isLt) ≤ d_int[j.val]'(hdil.symm ▸ j.isLt) := fun j hju => by
        have := hdoth_le j.val (by simp [caps_oth]); simpa [caps_oth, hju] using this
      have hdi_drop := s5_alloc_balance_di_drop d_int d_oth hdil hdoth_l' huM hsum
        (by rw [← hdu]; exact hdoth_sum) hdoth_u0 (by rw [← hdu]; exact hk_sr) hle_oth i hi hiu
      have hWu_Wi : W ⟨u, huM⟩ + W ⟨i, hi⟩ ≤ E0 := by
        rw [hE0]
        have hne : (⟨u, huM⟩ : Fin (M - 1)) ≠ ⟨i, hi⟩ := fun h => hiu (congrArg Fin.val h).symm
        have hle1 := Finset.sum_le_sum_of_subset (f := W) (Finset.subset_univ ({⟨u, huM⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
        rw [Finset.sum_pair hne] at hle1; exact hle1
      exact s5_alloc_balance_i_arith (hle i hi) (hle_oth ⟨i, hi⟩ hiu) hdi_drop hWu_Wi hgt (hneed ▸ hk_need)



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


/-- Universal F3-A low-regime Dm >= 3 (on_c / bswap) theta-certificate producer. -/
def H1 : Prop :=
 ∀ (n p q t s b c k : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
 let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
 let u i:=(O i).count 1; let v i:=((O i).filter (2≤·)).sum; let U:=b+c+A+∑ i, u i
 let hA:=(∀ i, 3≤B i)∧3≤b+c; let gB x:=x≤a 0∨∃ w, 3≤B w∧x≤a w∧(4≤B w∨hA)
 2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→3≤k→
 (∀ i, 2≤B i∧2≤C i∧∀ x∈O i, 1≤x∧x≤k)→
 (∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
 3≤B 0→3≤C 0→(∀ i, B i=2→a i=0∨∃ j≠i, a i≤a j+1)→
 (∀ i, 3≤B i→a 0<a i→B 0≤B i+C (Fin.last N))→
 (∀ i, 3≤C i→(f 0+k<f i∨¬(k-2≤a 0)∧f 0<f i)→C 0≤C i+B (Fin.last N))→
 (gB (k-2)∨(∃ w, 3≤B w∧(k-1≤a w∨k-2≤a w∧(3≤(univ.filter (1≤a ·)).card∨4≤C 0∧∀ i, C i=3→f i≤f 0)))∨
  (∃ i, k≤v i)∧(∀ i, 0<v i→3≤C i)∧((∀ i, 0<v i→k-2≤a 0+u i)∨∃ x y, k≤2+x+y∧(∀ i, y≤u i)∧gB x))→
 2*(k-1)≤U→(∀ i j, k+a i+u j≤U)→3*k-2≤b+c+A+F→k≤F→
 (∀ i, C i=2→f i≤f 0+k∨(∃ j, 3≤C j∧f i≤f j)∨v i=0∧2*f i+k≤F+1)→
 (∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→p+q+t=2*M+1+A+F+b+c→
 s+3≤M+c→3+s+A≤M+b→¬(s=M-2∧b=1∧c=1∧∀ i, B i=3∧C i=3)→(s≤(∑ i, min (B i-2) (C i-2))-1∨M=3)→
 ∃ (π σ:Perm (Fin M)) (d eb ec gb gc:ℕ) (m:Fin 3→ℕ) (jb jc:Fin N) (r hb hc:Fin N→ℕ) (P:Fin N→Fin 3) (Q:Fin M→Fin 3→ℕ) (T:Fin M→Fin 3→List ℕ),
  let S x:=univ.filter (P ·=x); let K x:=(S x).card+(S (x+2)).card+1+(∑ i, (Q i x+(T i x).sum))+m x
  (∀ i, (∑ x:Fin 3, Q i x)=a (π i)∧(T i 0++T i 1++T i 2).Perm (O (σ i)))∧(d=0∨∃ x, S x=∅)∧
  (0<eb→0<ec→jb≠jc)∧d+eb+ec+∑ x, r x=s∧gb+∑ x, hb x=c∧gc+∑ x, hc x=b∧
  3+d+eb+gb=B (π 0)∧3+d+ec+gc=C (σ 0)∧
  (∀ x, 2+r x+(if x=jc then ec else 0)+hb x=B (π x.succ)∧
   2+r x+(if x=jb then eb else 0)+hc x=C (σ x.succ)∧Q x.succ (P x+2)=0∧T x.succ (P x+2)=[])∧
  (∑ x, m x)=b+c∧K 0=t∧K 1=p∧K 2=q∧∀ x, (∑ y∈S x, (hb y+hc y))≤ m x+m (x+1)

/-- Universal F3-A low-regime Dm >= 3 box theta-certificate producer. -/
def H2 : Prop :=
  ∀ (n p q t sr b₁ c₁ Dm d0 : ℕ) (e0 k0 : Bool → ℕ) (j : Bool → Fin (n + 2))
    (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (O : Bool → Fin (n + 3) → List ℕ),
  let M := n + 3
  let u1 i := (O true i).count 1 + (O false i).count 1
  let w i := Fin.cases (k0 true + k0 false) (fun u => ek true u + ek false u) i + u1 i
  let o2 i := ((O true i ++ O false i).filter (fun x => decide (2 ≤ x))).sum
  let has2 i := 2 ∈ O true i ∨ 2 ∈ O false i
  2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 3 ≤ Dm →
  (∀ s i, ∀ x ∈ O s i, 1 ≤ x ∧ x ≤ Dm) →
  d0 + e0 true + e0 false + (∑ u, di u) = sr →
  k0 true + (∑ u, ek true u) = c₁ → k0 false + (∑ u, ek false u) = b₁ →
  (0 < e0 true → 0 < e0 false → j true ≠ j false) →
  p + q + t = 2 * M + 1 + (∑ s, ∑ i, (O s i).sum) + b₁ + c₁ →
  (∀ u : Fin (n + 2), 1 + (O true u.succ).sum + (O false u.succ).sum + ek true u + ek false u ≤ (t - M) + q - 1) →
  ((Dm - 2 ≤ w 0 ∧ Dm + max (Dm - 2) (u1 0) ≤ ∑ i, w i ∧
    (∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm ∨
      o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm + 2 ∧ has2 u.succ) ∧
    (w 0 ≤ max (Dm - 2) (u1 0) → 2 ≤ (univ.filter (fun u : Fin (n + 2) => 1 ≤ w u.succ)).card)) ∨
   ∃ u0, Dm - 2 ≤ u0 ∧ u0 < w 0 ∧ Dm + u0 ≤ ∑ i, w i ∧
    ∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm ∨
      o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm + 2 ∧ has2 u.succ) →
  ∃ (m : Fin 3 → ℕ) (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin M → List (Fin 3)),
    let U k := univ.filter (P · = k)
    let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
    (∀ s i, (tg s i).length = (O s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
    (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
    ∀ k, (∑ u ∈ U k, (ek true u + ek false u)) ≤ m k + m (k + 1)

section

private lemma s5_nat_tagged_fin3_props (L : List (ℕ × Fin 3)) :
    let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map Prod.fst
    (part 0 ++ part 1 ++ part 2).Perm (L.map Prod.fst) ∧
    (∀ k : Fin 3, (part k).sum = (L.map (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum) ∧
    (∀ k : Fin 3, (∀ z ∈ L, z.2 ≠ k) → part k = []) := by
  induction L with
  | nil => exact ⟨List.Perm.refl _, fun _ => rfl, fun _ _ => rfl⟩
  | cons a tl ih =>
    rcases ih with ⟨hp, hsum, hnil⟩
    refine ⟨?_, fun k => ?_, fun k hne => ?_⟩
    · simp only [List.filter_cons, List.map_cons]
      generalize ha : a.2 = k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      · exact hp.cons a.1
      · exact (List.perm_middle.append_right _).trans (hp.cons a.1)
      · exact List.perm_middle.trans (hp.cons a.1)
    · simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hk : a.2 = k
      · simp only [hk, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hsum k]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, hsum k]
    · simp only [List.filter_cons]
      have hne0 : a.2 ≠ k := hne a (by simp)
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hnil k (fun z hz => hne z (by simp [hz]))

private lemma s5_list_count_fin3_sum (tg : List (Fin 3)) :
    (∑ k : Fin 3, tg.count k) = tg.length := by
  induction tg with
  | nil => simp
  | cons a tl ih =>
    simp only [Fin.sum_univ_three, List.count_cons, List.length_cons] at ih ⊢
    fin_cases a <;> simp <;> omega

private lemma s5_zip_ones_sum_cert (xs : List ℕ) (tg : List (Fin 3))
    (hlen : xs.length = tg.length) (h1 : ∀ x ∈ xs, x = 1) (k : Fin 3) :
    ((xs.zip tg).map (fun z => if z.2 = k then z.1 else 0)).sum = tg.count k := by
  induction xs generalizing tg with
  | nil => cases tg with | nil => rfl | cons _ _ => simp at hlen
  | cons x tl ih =>
    cases tg with
    | nil => simp at hlen
    | cons b ftl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx : x = 1 := h1 x (by simp)
      subst hx
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.count_cons,
        ih ftl hlen (fun y hy => h1 y (by simp [hy]))]
      by_cases hbk : b = k
      · subst hbk; simp [Nat.add_comm]
      · simp [hbk]

private def S5Dmge3Cert (_d p q t sr b₁ c₁ : ℕ) (bm cm : Multiset S5Item) : Prop :=
  ∀ (n : ℕ) (bf cf : List S5Item),
    (hbf : bf.length = n + 3) → (hcf : cf.length = n + 3) →
    (bf : Multiset S5Item) = bm → (cf : Multiset S5Item) = cm →
    (n + 4 ≤ t ∧ n + 3 ≤ p + q - 2) →
    (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) →
    ∃ (π σ : Perm (Fin (n + 3))) (d eb ec gb gc : ℕ) (m : Fin 3 → ℕ) (jb jc : Fin (n + 2))
      (r hb hc : Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3) (Q : Fin (n + 3) → Fin 3 → ℕ)
      (T : Fin (n + 3) → Fin 3 → List ℕ),
      let S x := univ.filter (P · = x)
      let K x := (S x).card + (S (x + 2)).card + 1 + (∑ i : Fin (n + 3), (Q i x + (T i x).sum)) + m x
      (∀ i, (∑ x : Fin 3, Q i x) = (bf[(π i).val]'(by omega)).dF ∧
        (T i 0 ++ T i 1 ++ T i 2).Perm ((cf[(σ i).val]'(by omega)).ops.map s5OpDF)) ∧
      (d = 0 ∨ ∃ x, S x = ∅) ∧ (0 < eb → 0 < ec → jb ≠ jc) ∧
      d + eb + ec + ∑ x, r x = sr ∧ gb + ∑ x, hb x = c₁ ∧ gc + ∑ x, hc x = b₁ ∧
      3 + d + eb + gb = (bf[(π 0).val]'(by omega)).deg ∧ 3 + d + ec + gc = (cf[(σ 0).val]'(by omega)).deg ∧
      (∀ x : Fin (n + 2),
        2 + r x + (if x = jc then ec else 0) + hb x = (bf[(π x.succ).val]'(by omega)).deg ∧
        2 + r x + (if x = jb then eb else 0) + hc x = (cf[(σ x.succ).val]'(by omega)).deg ∧
        Q x.succ (P x + 2) = 0 ∧ T x.succ (P x + 2) = []) ∧
      (∑ x, m x) = b₁ + c₁ ∧ K 0 = t ∧ K 1 = p ∧ K 2 = q ∧
      ∀ x, (∑ y ∈ S x, (hb y + hc y)) ≤ m x + m (x + 1)

private lemma s5_originA_hi_regime_close {d M p q t sr b₁ c₁ : ℕ}
    (_hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (_hpq : p ≤ q) (_hq3 : 3 ≤ q) (_hqt : q ≤ t)
    (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (_hcfl : cf.length = M)
    (_hbflex : List.Pairwise s5LexItems bf) (_hcflex : List.Pairwise s5LexItems cf)
    (_hbf_all : ∀ it ∈ bf, it.valid true) (_hbf0 : 3 ≤ (bf[0]'(by clear * - hbfl _hM3; omega)).deg)
    (_hcf_all : ∀ it ∈ cf, it.valid false) (_hcf0 : 3 ≤ (cf[0]'(by clear * - _hcfl _hM3; omega)).deg)
    (_hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(by clear * - hbfl _hM3; omega)).deg = 3 ∧ (cf[0]'(by clear * - _hcfl _hM3; omega)).deg = 3))
    (_hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (_hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (_hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (_hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (_hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  intro n bf' _ hbf' _ hbm _ hlow _
  have hM : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf', hbfl] at h1; exact h1.symm
  subst hM; exact (hhi hlow).elim

private lemma s5_box_u1_eq (ops1 ops2 : List S5Op) :
    ((ops1 ++ ops2).filter (fun op => decide (s5OpDF op = 1))).length =
    (ops1.map s5OpDF).count 1 + (ops2.map s5OpDF).count 1 := by
  have aux : ∀ (ops : List S5Op), (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
    induction ops with
    | nil => rfl
    | cons a r ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      by_cases h1 : s5OpDF a = 1 <;> simp [h1, ih]
  rw [List.filter_append, List.length_append, aux ops1, aux ops2]

private lemma s5_box_o2_eq (ops1 ops2 : List S5Op) :
    (((ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
    ((ops1.map s5OpDF ++ ops2.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum := by
  rw [← List.map_append, List.filter_map]; simp [Function.comp_def]

private def dummyOpF (x : ℕ) : S5Op := mkDummyOp false x

private lemma s5OpDF_dummyOpF (x : ℕ) (hx : 1 ≤ x) : s5OpDF (dummyOpF x) = x :=
  (mkDummyOp_props false x hx).2.2.1

private lemma s5OpsValid_replicate_attachC2 (m : ℕ) : s5OpsValid true (List.replicate m (S5Op.attachC 2 [])) := by
  induction m with | zero => trivial | succ m ih => exact ⟨rfl, ⟨le_rfl, trivial⟩, ih⟩

private lemma s5OpsDF_replicate_attachC2 (m : ℕ) : s5OpsDF (List.replicate m (S5Op.attachC 2 [])) = m := by
  induction m with | zero => rfl | succ m ih => simp only [List.replicate_succ, s5OpsDF, s5OpDF, add_zero, ih]; omega

private lemma s5OpsValid_map_dummyOpF (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) : s5OpsValid false (xs.map dummyOpF) :=
  (mkDummyOps_props false xs hxs).1

private lemma s5OpsDF_map_dummyOpF (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) : s5OpsDF (xs.map dummyOpF) = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, s5OpsDF, List.sum_cons, s5OpDF_dummyOpF x (hxs x (by simp)), ih (fun y hy => hxs y (by simp [hy]))]

private lemma s5ItemU1_map_dummyOpF (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) :
    ((xs.map dummyOpF).filter (fun op => decide (s5OpDF op = 1))).length = xs.count 1 := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.filter_cons, List.count_cons, s5OpDF_dummyOpF x (hxs x (by simp))]
    by_cases h1 : x = 1 <;> simp [h1, ih (fun y hy => hxs y (by simp [hy]))]

private lemma s5ItemO_map_dummyOpF (xs : List ℕ) (hxs : ∀ x ∈ xs, 1 ≤ x) :
    (((xs.map dummyOpF).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum = (xs.filter (2 ≤ ·)).sum := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.filter_cons, s5OpDF_dummyOpF x (hxs x (by simp))]
    by_cases h2 : 2 ≤ x <;> simp [h2, ih (fun y hy => hxs y (by simp [hy])), s5OpDF_dummyOpF x (hxs x (by simp))]

private lemma s5_box_has2_iff (ops1 ops2 : List S5Op) :
    (∃ op ∈ (ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2) ↔
    (2 ∈ ops1.map s5OpDF ∨ 2 ∈ ops2.map s5OpDF) := by
  constructor
  · rintro ⟨op, hop, h2⟩
    rcases List.mem_append.mp (List.mem_filter.mp hop).1 with h | h
    · exact Or.inl (List.mem_map.mpr ⟨op, h, h2⟩)
    · exact Or.inr (List.mem_map.mpr ⟨op, h, h2⟩)
  · rintro (h | h) <;> rcases List.mem_map.mp h with ⟨op, hop, h2⟩
    · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [h2]⟩, h2⟩
    · exact ⟨op, List.mem_filter.mpr ⟨List.mem_append_right _ hop, by simp [h2]⟩, h2⟩


private lemma s5_box_bridge_cert [Fact H2] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hb_all : ∀ it ∈ b_cur, it.valid true) (_hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hcond :
      let n := M - 3
      let O (s : Bool) (i : Fin (n + 3)) :=
        ((if s then b_cur[i.val]'(by clear * - hblen hM3 i; omega) else c_in[i.val]'(by clear * - hclen hM3 i; omega)).ops).map s5OpDF
      let u1 i := (O true i).count 1 + (O false i).count 1
      let ek (s : Bool) (u : Fin (n + 2)) :=
        if s then eb_int[u.val]'(by clear * - hebl hM3 u; omega) else ec_int[u.val]'(by clear * - hecl hM3 u; omega)
      let w i := Fin.cases (eb0 + ec0) (fun u => ek true u + ek false u) i + u1 i
      let o2 i := ((O true i ++ O false i).filter (fun x => decide (2 ≤ x))).sum
      let has2 i := 2 ∈ O true i ∨ 2 ∈ O false i
      (Dm - 2 ≤ w 0 ∧ Dm + max (Dm - 2) (u1 0) ≤ ∑ i, w i ∧
        (∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm ∨
          o2 u.succ ≤ o2 0 + (max (Dm - 2) (u1 0) - (Dm - 2)) + Dm + 2 ∧ has2 u.succ) ∧
        (w 0 ≤ max (Dm - 2) (u1 0) → 2 ≤ (univ.filter (fun u : Fin (n + 2) => 1 ≤ w u.succ)).card)) ∨
      ∃ u0, Dm - 2 ≤ u0 ∧ u0 < w 0 ∧ Dm + u0 ≤ ∑ i, w i ∧
        ∀ u : Fin (n + 2), o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm ∨
          o2 u.succ ≤ o2 0 + (u0 - (Dm - 2)) + Dm + 2 ∧ has2 u.succ)
    (_hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  intro n bf cf hbf hcf hbm hcm _ hbf_op1
  have hMn : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf, hblen] at h1; exact h1.symm
  subst hMn
  have hHbox : H2 := Fact.out
  dsimp only [H2] at hHbox
  have hn2 : n + 2 = (n + 3) - 1 := rfl
  let B : Fin (n + 3) → S5Item := fun i => b_cur[i.val]'(hblen.symm ▸ i.isLt)
  let C : Fin (n + 3) → S5Item := fun i => c_in[i.val]'(hclen.symm ▸ i.isLt)
  let O (s : Bool) (i : Fin (n + 3)) : List ℕ := ((if s then B i else C i).ops).map s5OpDF
  let e0 : Bool → ℕ := fun s => if s then d_start else d_end
  let k0 : Bool → ℕ := fun s => if s then eb0 else ec0
  let j : Bool → Fin (n + 2) := fun s => if s then js else je
  let di : Fin (n + 2) → ℕ := fun u => d_int[u.val]'(hdil.symm ▸ u.isLt)
  let ek : Bool → Fin (n + 2) → ℕ := fun s u =>
    if s then eb_int[u.val]'(hebl.symm ▸ u.isLt) else ec_int[u.val]'(hecl.symm ▸ u.isLt)
  have hO_sum : ∀ s i, (O s i).sum = (if s then B i else C i).dF := fun s i => by
    have aux : ∀ ops, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
      induction ops with | nil => rfl | cons a r ih => simp [s5OpsDF, ih]
    exact aux _
  have hdf_tot : (∑ s : Bool, ∑ i : Fin (n + 3), (O s i).sum) = s5ItemsDF b_cur + s5ItemsDF c_in := by
    rw [Fintype.sum_bool]; simp_rw [hO_sum]
    have hL : ∀ (L : List S5Item) (hL : L.length = n + 3), (∑ i : Fin (n + 3), (L[i.val]'(hL.symm ▸ i.isLt)).dF) = s5ItemsDF L := by
      intro L hL; dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_ofFn, List.getElem_map]
    exact congrArg₂ (· + ·) (hL b_cur hblen) (hL c_in hclen)
  have hsum_d : (∑ u : Fin (n + 2), di u) = d_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp only [List.getElem_ofFn, di]
  have hsum_eb : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp only [List.getElem_ofFn, ek, ite_true]
  have hsum_ec : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp only [List.getElem_ofFn, ek, Bool.false_eq_true, ite_false]
  rcases hHbox n p q t sr b₁ c₁ Dm d_00 e0 k0 j di ek O hp2 hpq hq3 hqt hMt1 hMpq hDm3
      (fun s i x hx => by
        rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
        cases s
        · exact hbd_c _ (List.getElem_mem _) op hop
        · exact hbd_b _ (List.getElem_mem _) op hop)
      (by simpa [e0, hsum_d] using hd_tot)
      (by simpa [k0, hsum_eb] using heb_tot)
      (by simpa [k0, hsum_ec] using hec_tot)
      hjs_ne (by rw [hdf_tot]; clear * - hsum_f; omega)
      (fun u => by
        rw [hO_sum true u.succ, hO_sum false u.succ]
        have hu := hcost_leB u; simp only [B, C, ek, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]; clear * - hu; omega)
      hcond with
    ⟨m, P, tg, htg_len, hd0, hforb, hm, hF0, hF1, hF2, hW⟩
  have hpb : b_cur.Perm bf := Multiset.coe_eq_coe.mp hbm.symm
  have hpc : c_in.Perm cf := Multiset.coe_eq_coe.mp hcm.symm
  rcases list_perm_to_equiv hpb with ⟨σb, hσb⟩
  rcases list_perm_to_equiv hpc with ⟨σc, hσc⟩
  let π : Perm (Fin (n + 3)) := (finCongr hblen.symm).trans (σb.trans (finCongr hblen))
  let σ : Perm (Fin (n + 3)) := (finCongr hclen.symm).trans (σc.trans (finCongr hclen))
  have hπb : ∀ i : Fin (n + 3), bf[(π i).val]'(by omega) = B i := fun i => by
    have h := hσb ((finCongr hblen.symm) i); simpa [π, B] using h.symm
  have hσc' : ∀ i : Fin (n + 3), cf[(σ i).val]'(by omega) = C i := fun i => by
    have h := hσc ((finCongr hclen.symm) i); simpa [σ, C] using h.symm
  have hbcur_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit => hbf_op1 it (hpb.mem_iff.mp hit)
  have hO_true_1 : ∀ i, ∀ x ∈ O true i, x = 1 := fun i x hx => by
    rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hbcur_op1 _ (List.getElem_mem _) op hop
  have hO_true_len : ∀ i, (O true i).length = (B i).dF := fun i => by
    have h1 : ∀ ops : List S5Op, (∀ op ∈ ops, s5OpDF op = 1) → (ops.map s5OpDF).length = s5OpsDF ops := fun ops h => by
      induction ops with | nil => rfl | cons a tl ih =>
        simp only [List.map_cons, List.length_cons, s5OpsDF, h a (by simp), ih (fun q hq => h q (by simp [hq]))]; omega
    exact h1 (B i).ops (hbcur_op1 _ (List.getElem_mem _))
  let Q (i : Fin (n + 3)) (k : Fin 3) : ℕ := (tg true i).count k
  let T (i : Fin (n + 3)) (k : Fin 3) : List ℕ :=
    (((O false i).zip (tg false i)).filter (fun z => decide (z.2 = k))).map Prod.fst
  have hQ_sum : ∀ i k, (((O true i).zip (tg true i)).map (fun z => if z.2 = k then z.1 else 0)).sum = Q i k := fun i k =>
    s5_zip_ones_sum_cert (O true i) (tg true i) (htg_len true i).symm (hO_true_1 i) k
  have hT_sum : ∀ i k, (((O false i).zip (tg false i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k =>
    ((s5_nat_tagged_fin3_props ((O false i).zip (tg false i))).2.1 k).symm
  have hface_eq : ∀ k : Fin 3,
      (∑ i : Fin (n + 3), (Q i k + (T i k).sum)) =
      ∑ s : Bool, ∑ i : Fin (n + 3), (((O s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum := fun k => by
    rw [Fintype.sum_bool, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun i _ => (hQ_sum i k).symm))
      (Finset.sum_congr rfl (fun i _ => (hT_sum i k).symm))
  refine ⟨π, σ, d_00, d_start, d_end, eb0, ec0, m, js, je, di, ek true, ek false, P, Q, T,
    ?_, ?_, hjs_ne, by rw [hsum_d]; exact hd_tot, by rw [hsum_eb]; exact heb_tot, by rw [hsum_ec]; exact hec_tot,
    by rw [hπb 0]; exact hb0_eq, by rw [hσc' 0]; exact hc0_eq, ?_, hm,
    by dsimp only; rw [hface_eq 0]; exact hF0, by dsimp only; rw [hface_eq 1]; exact hF1, by dsimp only; rw [hface_eq 2]; exact hF2, hW⟩
  · intro i; refine ⟨?_, ?_⟩
    · rw [hπb i, s5_list_count_fin3_sum (tg true i), htg_len true i, hO_true_len i]
    · rw [hσc' i]
      have hp := (s5_nat_tagged_fin3_props ((O false i).zip (tg false i))).1
      rwa [List.map_fst_zip (le_of_eq (htg_len false i).symm)] at hp
  · rcases hd0 with h0 | h1 | h2 | h3
    · exact Or.inr ⟨0, Finset.card_eq_zero.mp h0⟩
    · exact Or.inr ⟨1, Finset.card_eq_zero.mp h1⟩
    · exact Or.inr ⟨2, Finset.card_eq_zero.mp h2⟩
    · exact Or.inl h3
  · intro x
    have hpx := hpt x.val x.isLt
    refine ⟨by simpa [di, ek, hπb x.succ, B, Fin.ext_iff] using hpx.1,
      by simpa [di, ek, hσc' x.succ, C, Fin.ext_iff] using hpx.2, ?_, ?_⟩
    · dsimp only [Q]; exact List.count_eq_zero.mpr (fun hm => hforb true x (P x + 2) hm rfl)
    · exact (s5_nat_tagged_fin3_props ((O false x.succ).zip (tg false x.succ))).2.2 (P x + 2)
        (fun z hz => hforb false x z.2 (List.of_mem_zip hz).2)

private lemma s5_originA1_F3_box_core [Fact H2] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hW0u0_ge : Dm - 2 ≤ (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hCap0_ge : Dm + max (Dm - 2)
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
      (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum)
    (hO_ub : ∀ u : Fin (M - 1),
      let ops0 := ((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let u0_raw := (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
      let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
      let opsu := ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨
      ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2))
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2wu_if_tight : (eb0 + ec0) +
        (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
      2 ≤ ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
        decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length))).length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
  have heNs : ∀ v : Fin (M - 1), (eN.symm v).val = v.val := fun _ => rfl
  refine s5_box_bridge_cert hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
    hb_all hc_all hbd_b hbd_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne hsum_f hcost_leB (Or.inl ?_) hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false]
    rw [s5_box_u1_eq] at hW0u0_ge; exact hW0u0_ge
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
    have hsum_tail : (∑ u : Fin ((M - 3) + 2),
        (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega) +
          (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map s5OpDF).count 1 +
           ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map s5OpDF).count 1))) =
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      have h1 : ∀ (f : Fin (M - 1) → ℕ), ((List.finRange (M - 1)).map f).sum = ∑ u : Fin (M - 1), f u := fun f => by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
      rw [h1, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [s5_box_u1_eq, heN]
    rw [s5_box_u1_eq, ← hsum_tail] at hCap0_ge; exact hCap0_ge
  · intro u
    have hu := hO_ub (eN u)
    dsimp only at hu ⊢
    rw [s5_box_o2_eq, s5_box_o2_eq, s5_box_u1_eq, s5_box_has2_iff] at hu
    simpa only [Fin.val_zero, Fin.val_succ, heN, ite_true, Bool.false_eq_true, ite_false] using hu
  · intro htight
    simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false] at htight
    have h2 := h2wu_if_tight (by rw [s5_box_u1_eq]; exact htight)
    have hcard : (univ.filter (fun u : Fin ((M - 3) + 2) =>
        1 ≤ (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega)) +
          (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map s5OpDF).count 1 +
           ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map s5OpDF).count 1))).card =
        ((List.finRange (M - 1)).filter (fun u : Fin (M - 1) =>
          decide (1 ≤ (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
            (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
              (fun op => decide (s5OpDF op = 1))).length))).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (M - 1)).filter _)]
      refine Finset.card_bij (fun u _ => eN u) (fun u hu => ?_) (fun _ _ _ _ h => eN.injective h) (fun v hv => ?_)
      · rw [List.mem_toFinset, List.mem_filter]; refine ⟨List.mem_finRange _, ?_⟩
        have hf := (Finset.mem_filter.mp hu).2
        simp only [decide_eq_true_eq, s5_box_u1_eq, heN]; exact hf
      · rw [List.mem_toFinset, List.mem_filter] at hv
        refine ⟨eN.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        have hv2 := of_decide_eq_true hv.2
        rw [s5_box_u1_eq] at hv2; simp only [heNs]; exact hv2
    simp only [Fin.cases_succ, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
    rw [hcard]; exact h2

private lemma s5_F3A_box_core_W0pos [Fact H2] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 u0_box W0_box : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbd_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hu0_ge : Dm - 2 ≤ u0_box) (hW0_pos : 1 ≤ W0_box)
    (hW0u0_eq : W0_box + u0_box = (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hCap0_ge : Dm + u0_box ≤ (eb0 + ec0) +
      (((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum)
    (hO_ub : ∀ u : Fin (M - 1),
      let ops0 := ((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let O0_eff := (ops0.map s5OpDF).sum + (u0_box - (Dm - 2))
      let opsu := ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨
      ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2))
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
  refine s5_box_bridge_cert hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
    hb_all hc_all hbd_b hbd_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne hsum_f hcost_leB (Or.inr ⟨u0_box, hu0_ge, ?_, ?_, ?_⟩) hd
  · simp only [Fin.cases_zero, Fin.val_zero, ite_true, Bool.false_eq_true, ite_false]
    rw [s5_box_u1_eq] at hW0u0_eq; clear * - hW0_pos hW0u0_eq; omega
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
    have hsum_tail : (∑ u : Fin ((M - 3) + 2),
        (eb_int[u.val]'(by clear * - hebl hM3 u; omega) + ec_int[u.val]'(by clear * - hecl hM3 u; omega) +
          (((b_cur[u.val + 1]'(by clear * - hblen hM3 u; omega)).ops.map s5OpDF).count 1 +
           ((c_in[u.val + 1]'(by clear * - hclen hM3 u; omega)).ops.map s5OpDF).count 1))) =
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
          (((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      have h1 : ∀ (f : Fin (M - 1) → ℕ), ((List.finRange (M - 1)).map f).sum = ∑ u : Fin (M - 1), f u := fun f => by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
      rw [h1, ← Equiv.sum_comp eN]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      simp only [s5_box_u1_eq, heN]
    rw [s5_box_u1_eq, ← hsum_tail] at hCap0_ge; exact hCap0_ge
  · intro u
    have hu := hO_ub (eN u)
    dsimp only at hu ⊢
    rw [s5_box_o2_eq, s5_box_o2_eq, s5_box_has2_iff] at hu
    simpa only [Fin.val_zero, Fin.val_succ, heN, ite_true, Bool.false_eq_true, ite_false] using hu


private lemma s5_dmge3_bridge_cert [Fact H1] {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (_hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF →
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hhub_all :
      let n := M - 3
      let B (i : Fin (n + 3)) := (bf[i.val]'(by clear * - hbfl hM3 i; omega)).deg
      let C (i : Fin (n + 3)) := (cf[i.val]'(by clear * - hcfl hM3 i; omega)).deg
      let a (i : Fin (n + 3)) := (bf[i.val]'(by clear * - hbfl hM3 i; omega)).dF
      let O (i : Fin (n + 3)) := (cf[i.val]'(by clear * - hcfl hM3 i; omega)).ops.map s5OpDF
      let f i := (O i).sum; let u i := (O i).count 1; let v i := ((O i).filter (2 ≤ ·)).sum
      let hA := (∀ i, 3 ≤ B i) ∧ 3 ≤ b₁ + c₁
      let gB x := x ≤ a 0 ∨ ∃ w, 3 ≤ B w ∧ x ≤ a w ∧ (4 ≤ B w ∨ hA)
      gB (Dm - 2) ∨
      (∃ w, 3 ≤ B w ∧ (Dm - 1 ≤ a w ∨ Dm - 2 ≤ a w ∧ (3 ≤ (univ.filter (1 ≤ a ·)).card ∨ 4 ≤ C 0 ∧ ∀ i, C i = 3 → f i ≤ f 0))) ∨
      (∃ i, Dm ≤ v i) ∧ (∀ i, 0 < v i → 3 ≤ C i) ∧ ((∀ i, 0 < v i → Dm - 2 ≤ a 0 + u i) ∨ ∃ x y, Dm ≤ 2 + x + y ∧ (∀ i, y ≤ u i) ∧ gB x))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (_hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  intro n bf0 cf0 hbf0_l hcf0_l hbm hcm hlow _
  have hMn : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf0_l, hbfl] at h1; exact h1.symm
  subst hMn
  have hH3 : H1 := Fact.out
  dsimp only [H1] at hH3
  let bi (i : Fin (n + 3)) : S5Item := bf[i.val]'(hbfl.symm ▸ i.isLt)
  let ci (i : Fin (n + 3)) : S5Item := cf[i.val]'(hcfl.symm ▸ i.isLt)
  let B (i : Fin (n + 3)) : ℕ := (bi i).deg
  let C (i : Fin (n + 3)) : ℕ := (ci i).deg
  let a (i : Fin (n + 3)) : ℕ := (bi i).dF
  let O (i : Fin (n + 3)) : List ℕ := (ci i).ops.map s5OpDF
  have hO_sum : ∀ i, (O i).sum = (ci i).dF := fun i => by
    have aux : ∀ ops : List S5Op, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
      induction ops with | nil => rfl | cons x r ih => simp [s5OpsDF, ih]
    exact aux (ci i).ops
  have hO_u1 : ∀ i, (O i).count 1 = (ci i).u1 := fun i => by
    have aux : ∀ ops : List S5Op, (ops.map s5OpDF).count 1 = (ops.filter (fun op => decide (s5OpDF op = 1))).length := fun ops => by
      induction ops with | nil => rfl | cons x r ih =>
        simp only [List.map_cons, List.count_cons, List.filter_cons]
        by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
    exact aux (ci i).ops
  have hO_o2 : ∀ i, ((O i).filter (2 ≤ ·)).sum = s5ItemO (ci i) := fun i => by
    dsimp only [O, s5ItemO]; rw [List.filter_map]; rfl
  have hLsum : ∀ (L : List S5Item) (hL : L.length = n + 3) (g : S5Item → ℕ),
      (∑ i : Fin (n + 3), g (L[i.val]'(hL.symm ▸ i.isLt))) = (L.map g).sum := by
    intro L hL g; rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map, hL]); intro i hi _
    simp only [List.getElem_ofFn, List.getElem_map]
  have hA_eq : (∑ i : Fin (n + 3), a i) = s5ItemsDF bf := by dsimp only [a, bi, s5ItemsDF]; exact hLsum bf hbfl S5Item.dF
  have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = s5ItemsDF cf := by simp_rw [hO_sum]; dsimp only [ci, s5ItemsDF]; exact hLsum cf hcfl S5Item.dF
  have hU1_eq : (∑ i : Fin (n + 3), (O i).count 1) = s5ItemsU1 cf := by simp_rw [hO_u1]; dsimp only [ci, s5ItemsU1]; exact hLsum cf hcfl s5ItemU1
  have hSB_eq : (∑ i : Fin (n + 3), B i) = (bf.map S5Item.deg).sum := by dsimp only [B, bi]; exact hLsum bf hbfl S5Item.deg
  have hSC_eq : (∑ i : Fin (n + 3), C i) = (cf.map S5Item.deg).sum := by dsimp only [C, ci]; exact hLsum cf hcfl S5Item.deg
  have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = s5DcapAll bf cf := by
    have h1 := s5DcapAll_add_one_eq bf cf (by omega) hbfl hcfl hbf0 hcf0
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
    rw [h2] at h1; clear * - h1; omega
  have hbf_d2' : ∀ i, B i = 2 → a i = 0 ∨ ∃ j ≠ i, a i ≤ a j + 1 := fun i h2 => by
    rcases hbf_d2 (bi i) (List.getElem_mem _) h2 with h0 | ⟨w, hw, hle⟩
    · exact Or.inl h0
    · have hmem_b : w ∈ bf := List.mem_of_mem_erase hw
      by_cases hweq : w = bi i
      · subst hweq
        have hcnt2 : 2 ≤ bf.count (bi i) := by
          have h1 := List.count_pos_iff.mpr hw; rw [List.count_erase_self] at h1; clear * - h1; omega
        have h2idx : ∃ j : Fin (n + 3), j ≠ i ∧ bi j = bi i := by
          by_contra hall; push Not at hall
          have hsub : (univ.filter (fun j : Fin (n + 3) => bf[j.val]'(hbfl.symm ▸ j.isLt) = bi i)) ⊆ {i} := fun j hj => by
            rw [Finset.mem_singleton]; by_contra hji; exact hall j hji (Finset.mem_filter.mp hj).2
          have hcnt1 : bf.count (bi i) ≤ 1 := by
            rw [list_count_eq_card_fin_filter bf hbfl (bi i)]; exact (Finset.card_le_card hsub).trans (by simp)
          clear * - hcnt1 hcnt2; omega
        rcases h2idx with ⟨j, hji, hjeq⟩
        exact Or.inr ⟨j, hji, by dsimp only [a]; rw [hjeq]; omega⟩
      · rcases List.getElem_of_mem hmem_b with ⟨j, hj, rfl⟩
        exact Or.inr ⟨⟨j, hbfl ▸ hj⟩, fun h => hweq (by cases h; rfl), hle⟩
  rcases hH3 n p q t sr b₁ c₁ Dm B C a O hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hDm3
      (fun i => ⟨(hbf_all _ (List.getElem_mem _)).1, (hcf_all _ (List.getElem_mem _)).1, fun x hx => by
        rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hcf_ops _ (List.getElem_mem _) op hop⟩)
      (fun i j hij => ⟨List.pairwise_iff_getElem.mp hbflex i.val j.val (hbfl.symm ▸ i.isLt) (hbfl.symm ▸ j.isLt) hij,
        by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hcflex i.val j.val (hcfl.symm ▸ i.isLt) (hcfl.symm ▸ j.isLt) hij⟩)
      hbf0 hcf0 hbf_d2'
      (fun i h3 hlt => by simpa [B, C, bi, ci, Fin.last] using hbf_gap (bi i) (List.getElem_mem _) h3 hlt)
      (fun i h3 hor => by simp_rw [hO_sum] at hor; simpa [B, C, bi, ci, Fin.last] using hcf_gap (ci i) (List.getElem_mem _) h3 hor)
      hhub_all (by rw [hA_eq, hU1_eq]; exact hCap0.1)
      (fun i j => by dsimp only [a]; rw [hA_eq, hU1_eq, hO_u1 j]; have := hCap0.2 (bi i) (List.getElem_mem _) (ci j) (List.getElem_mem _); clear * - this; omega)
      (by rw [hA_eq, hF_eq]; exact hCap_df) (by rw [hF_eq]; exact hDm_ex)
      (fun i h2 => by
        rw [hO_sum i, hO_sum 0, hO_o2 i, hF_eq]
        rcases hcf_d2_top (ci i) (List.getElem_mem _) h2 with h1 | ⟨w, hw, hw3, hwle⟩ | h3
        · exact Or.inl h1
        · rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
          exact Or.inr (Or.inl ⟨⟨j, hcfl ▸ hj⟩, hw3, by rw [hO_sum]; exact hwle⟩)
        · exact Or.inr (Or.inr h3))
      (by rw [hSB_eq]; exact hs1) (by rw [hSB_eq, hSC_eq]; exact hs2)
      (by rw [hA_eq, hF_eq]; exact hsum_f) hsrc (by rw [hA_eq]; exact hub_b)
      (fun ⟨hsr', hb1', hc1', hall⟩ => hna3 ⟨fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, hbfl ▸ hi⟩).1,
        fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, hcfl ▸ hi⟩).2, hsr', hb1', hc1'⟩)
      (by rw [hdc_eq]; exact hsr) with
    ⟨π', σ', d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T, hQT, hd0, hj, hsr_e, hkb, hkc, hB0', hC0', hI, hm, hK0, hK1, hK2, hW⟩
  have hpb : bf.Perm bf0 := Multiset.coe_eq_coe.mp hbm.symm
  have hpc : cf.Perm cf0 := Multiset.coe_eq_coe.mp hcm.symm
  rcases list_perm_to_equiv hpb with ⟨σb, hσb⟩
  rcases list_perm_to_equiv hpc with ⟨σc, hσc⟩
  let τb : Perm (Fin (n + 3)) := (finCongr hbfl.symm).trans (σb.trans (finCongr hbfl))
  let τc : Perm (Fin (n + 3)) := (finCongr hcfl.symm).trans (σc.trans (finCongr hcfl))
  let π : Perm (Fin (n + 3)) := π'.trans τb
  let σ : Perm (Fin (n + 3)) := σ'.trans τc
  have hπb : ∀ i : Fin (n + 3), bf0[(π i).val]'(by omega) = bi (π' i) := fun i => by
    have h := hσb ((finCongr hbfl.symm) (π' i)); simpa [π, τb, bi] using h.symm
  have hσc' : ∀ i : Fin (n + 3), cf0[(σ i).val]'(by omega) = ci (σ' i) := fun i => by
    have h := hσc ((finCongr hcfl.symm) (σ' i)); simpa [σ, τc, ci] using h.symm
  refine ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T,
    fun i => by rw [hπb i, hσc' i]; exact hQT i,
    hd0, hj, hsr_e, hkb, hkc, by rw [hπb 0]; exact hB0', by rw [hσc' 0]; exact hC0',
    fun x => by rw [hπb x.succ, hσc' x.succ]; exact hI x, hm, hK0, hK1, hK2, hW⟩

private lemma s5_F3A_terminal_Dmge3_on_c [Fact H1] {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (_hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF →
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hDm_hub : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      ((∃ y ∈ cf, Dm ≤ s5ItemO y) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + y.u1)))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (_hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
      (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1))
    (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hn3 : (M - 3) + 3 = M := by clear * - hM3; omega
  have hO_o2 : ∀ it : S5Item, ((it.ops.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum = s5ItemO it := fun it => by
    rw [List.filter_map]; rfl
  have hO_u1 : ∀ it : S5Item, (it.ops.map s5OpDF).count 1 = it.u1 := fun it => by
    have aux : ∀ ops : List S5Op, (ops.map s5OpDF).count 1 = (ops.filter (fun op => decide (s5OpDF op = 1))).length := fun ops => by
      induction ops with | nil => rfl | cons x r ih =>
        simp only [List.map_cons, List.count_cons, List.filter_cons]
        by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
    exact aux it.ops
  refine s5_dmge3_bridge_cert hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex
    hbf_all hcf_all hbf0 hcf0 _hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap ?_
    hCap0 hCap_df hDm_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
  rcases hDm_hub with h0 | ⟨⟨y, hy, hyDm⟩, hall⟩
  · exact Or.inl (Or.inl h0)
  · rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
    refine Or.inr (Or.inr ⟨⟨⟨j, by clear * - hj hcfl hn3; omega⟩, by dsimp only; simpa only [hO_o2] using hyDm⟩,
      fun i hpos => by dsimp only at hpos; rw [hO_o2] at hpos; exact (hall _ (List.getElem_mem _) hpos).1,
      Or.inl (fun i hpos => by dsimp only at hpos ⊢; rw [hO_o2] at hpos; rw [hO_u1]; exact (hall _ (List.getElem_mem _) hpos).2)⟩)

private lemma s5_F3A_terminal_Dmge3_bswap [Fact H1] {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (_hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF →
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hDm_ex_b : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      (∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
        (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
          (3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
            (4 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg ∧
              ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∨
            ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) ∨
      (∃ B_hi C_hi : ℕ, Dm ≤ 2 + B_hi + C_hi ∧
        (∀ y ∈ cf, C_hi ≤ y.u1) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg) ∧
        (∃ y ∈ cf, Dm ≤ s5ItemO y) ∧
        (B_hi ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
          ∃ w ∈ bf, 3 ≤ w.deg ∧ B_hi ≤ w.dF ∧
            (4 ≤ w.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (_hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
      (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1))
    (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hn3 : (M - 3) + 3 = M := by clear * - hM3; omega
  have hO_sum : ∀ it : S5Item, (it.ops.map s5OpDF).sum = it.dF := fun it => by
    have aux : ∀ ops, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
      induction ops with | nil => rfl | cons x r ih => simp [s5OpsDF, ih]
    exact aux it.ops
  have hO_o2 : ∀ it : S5Item, ((it.ops.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum = s5ItemO it := fun it => by
    rw [List.filter_map]; rfl
  have hO_u1 : ∀ it : S5Item, (it.ops.map s5OpDF).count 1 = it.u1 := fun it => by
    have aux : ∀ ops : List S5Op, (ops.map s5OpDF).count 1 = (ops.filter (fun op => decide (s5OpDF op = 1))).length := fun ops => by
      induction ops with | nil => rfl | cons x r ih =>
        simp only [List.map_cons, List.count_cons, List.filter_cons]
        by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
    exact aux it.ops
  refine s5_dmge3_bridge_cert hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex
    hbf_all hcf_all hbf0 hcf0 _hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap ?_
    hCap0 hCap_df hDm_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
  rcases hDm_ex_b with h0 | ⟨w, hw, hbr⟩ | ⟨B_hi, C_hi, hDmle, hChi, hO3, ⟨y, hy, hyDm⟩, hBhi⟩
  · exact Or.inl (Or.inl h0)
  · rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
    let jf : Fin ((M - 3) + 3) := ⟨j, by clear * - hj hbfl hn3; omega⟩
    rcases hbr with ⟨h3, hd1⟩ | ⟨h4, hd2⟩ | ⟨h3, hd2, hcnt | ⟨hc4, hc3⟩ | ⟨hall3, hbc3⟩⟩
    · exact Or.inr (Or.inl ⟨jf, h3, Or.inl hd1⟩)
    · exact Or.inl (Or.inr ⟨jf, by dsimp only [jf]; clear * - h4; omega, hd2, Or.inl h4⟩)
    · refine Or.inr (Or.inl ⟨jf, h3, Or.inr ⟨hd2, Or.inl ?_⟩⟩)
      have hcard_eq : (univ.filter (fun i : Fin ((M - 3) + 3) => 1 ≤ (bf[i.val]'(by clear * - hbfl hM3 i; omega)).dF)).card =
          (bf.filter (fun z => decide (1 ≤ z.dF))).length := by
        simpa [decide_eq_true_eq] using card_fin_filter_eq_list_filter_length bf (hbfl.trans hn3.symm) (fun z => decide (1 ≤ z.dF))
      rw [hcard_eq]; exact hcnt
    · exact Or.inr (Or.inl ⟨jf, h3, Or.inr ⟨hd2, Or.inr ⟨hc4, fun i hi3 => by
        dsimp only; rw [hO_sum, hO_sum]; exact hc3 _ (List.getElem_mem _) hi3⟩⟩⟩)
    · exact Or.inl (Or.inr ⟨jf, h3, hd2, Or.inr ⟨fun i => hall3 _ (List.getElem_mem _), hbc3⟩⟩)
  · rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
    refine Or.inr (Or.inr ⟨⟨⟨j, by clear * - hj hcfl hn3; omega⟩, by dsimp only; simpa only [hO_o2] using hyDm⟩,
      fun i hpos => by dsimp only at hpos; rw [hO_o2] at hpos; exact hO3 _ (List.getElem_mem _) hpos,
      Or.inr ⟨B_hi, C_hi, hDmle, fun i => by dsimp only; rw [hO_u1]; exact hChi _ (List.getElem_mem _), ?_⟩⟩)
    rcases hBhi with h0 | ⟨w, hw, h3, hBle, h4 | ⟨hall3, hbc3⟩⟩
    · exact Or.inl h0
    · rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
      exact Or.inr ⟨⟨k, by clear * - hk hbfl hn3; omega⟩, h3, hBle, Or.inl h4⟩
    · rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
      exact Or.inr ⟨⟨k, by clear * - hk hbfl hn3; omega⟩, h3, hBle, Or.inr ⟨fun i => hall3 _ (List.getElem_mem _), hbc3⟩⟩


variable [Fact H2] [Fact H1]


omit [Fact H1] in
private lemma s5_F3A_dmge3_close_alloc {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hb_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_d2 : ∀ z ∈ b_cur, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b_cur.erase z, z.dF ≤ w.dF + 1)
    (hCap0 : Dm + max (Dm - 2) ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1) ≤
      b₁ + c₁ + s5ItemsDF b_cur + s5ItemsU1 c_in)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF b_cur + s5ItemsDF c_in)
    (hDm_ex : Dm ≤ s5ItemsDF c_in)
    (hO_dom : ∀ u : Fin (M - 1),
      ((c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF + Dm ∨
        ((c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg = 2 ∧
          s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) = 0 ∧
          2 * (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF + Dm ≤ s5ItemsDF c_in + 1)) ∧
      (Dm - 2 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
        s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
          s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
          (max (Dm - 2) ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1) - (Dm - 2)) + Dm))
    (hC_tight :
      ((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
          (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∧
        Dm + 1 ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF ∧
        ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg + 2)) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg) ∨
      ((b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
        (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
        c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF b_cur - (b_cur[0]'(s5_lt0 hblen hM3)).dF) + (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
      ((Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
        4 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∨
        4 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∨
        (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
            (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF ∧
          1 ≤ (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF))))
    (hdom_or_strict : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∨
      ((Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
        4 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∨
        4 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∨
        (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
            (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF ∧
          1 ≤ (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF))))
    (hub_b : 3 + sr + s5ItemsDF b_cur ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hDm_hub : Dm - 2 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∨
      (Dm - 2 ≤ (eb0 + ec0) + (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
        (Dm - 1 ≤ (eb0 + ec0) + (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∨
          ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
            1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
              (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF + (c_in[u1.val + 1]'(s5_succ_lt hclen u1.isLt)).u1 ∧
            1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
              (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF + (c_in[u2.val + 1]'(s5_succ_lt hclen u2.isLt)).u1)))
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hxor_all : 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hb_u1_eq : ∀ it ∈ b_cur, (it.ops.filter (fun op => decide (s5OpDF op = 1))).length = it.dF :=
    fun it hit => (s5Item_u1_only_O0 it (hb_op1 it hit)).2
  have hb_gt1_0 : ∀ it ∈ b_cur, ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum = 0 :=
    fun it hit => (s5Item_u1_only_O0 it (hb_op1 it hit)).1
  have hc_split : ∀ it ∈ c_in,
      ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
        (it.ops.filter (fun op => decide (s5OpDF op = 1))).length = it.dF := fun it hit => by
    have h := s5Item_dF_eq_u1_add_O it (fun op hop => (hc_ops it hit op hop).1)
    dsimp only [S5Item.u1, s5ItemU1, s5ItemO] at h; clear * - h; omega
  have hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    have h := hb_op1 it hit op hop; clear * - h hDm3; omega
  have hmap_fr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
    intro n f; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  have hcap_sum : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (ebi' eci' : List ℕ) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum =
      b₁ + c₁ + s5ItemsDF b_cur + s5ItemsU1 c_in := by
    intro b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect'
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hLsum : ∀ (L : List ℕ) (hL : L.length = M - 1), L.sum = ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => L[u.val]'(by clear * - u hL; omega))).sum := by
      intro L hL; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    have hsp_b : ((b'[0]'(by clear * - hM3 hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsDF b' := by
      rw [hb_u1_eq _ (hb'_sub _ (List.getElem_mem _))]
      have hmap : (List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length) =
          (List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b'[u.val + 1]'(by clear * - u hb'l; omega)).dF) :=
        List.map_congr_left (fun u _ => hb_u1_eq _ (hb'_sub _ (List.getElem_mem _)))
      rw [hmap]; cases b' with | nil => simp at hb'l; clear * - hb'l hM3; omega | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hb'l ⊢; clear * - hb'l; omega)
        intro i hi _; simp [List.getElem_cons_succ]
    have hsp_c : ((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsU1 c_in := by
      cases c_in with | nil => simp at hclen; clear * - hclen hM3; omega | cons a tl =>
        simp only [s5ItemsU1, s5ItemU1, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hclen ⊢; clear * - hclen; omega)
        intro i hi _; simp [List.getElem_cons_succ, s5ItemU1]
    have htot : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
        (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum =
        ebi'.sum + eci'.sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hLsum ebi' hebl', hLsum eci' hecl', hmap_fr, hmap_fr, hmap_fr, hmap_fr, hmap_fr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append]; clear * - ; omega)
    rw [List.filter_append, List.length_append, htot]
    clear * - hms_df hsp_b hsp_c hebt' hect'; omega
  have hrun_core : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (hb'0 : b'[0]'(by clear * - hM3 hb'l; omega) = b_cur[0]'(s5_lt0_len hblen hM3))
      (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr →
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b'[i + 1]'(by clear * - hi hb'l; omega)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) →
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (∀ u : Fin (M - 1), 1 + ((b'[u.val + 1]'(by clear * - u hb'l; omega)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1) →
      ((eb0 + ec0) + (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt)) +
            (((b'[u1.val + 1]'(by clear * - u1 hb'l; omega)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt)) +
            (((b'[u2.val + 1]'(by clear * - u2 hb'l; omega)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length) →
      S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
    intro b' hb'l hb'ms hb'0 di' ebi' eci' hdil' hebl' hecl' hdt' hpt' hebt' hect' hcost' h2wu_ex
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_w : s5ItemsWMs b' = s5ItemsWMs b_cur := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hb'ms
    have hms_be : s5ItemsBExt b' = s5ItemsBExt b_cur := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hb'ms
    have hms_ce : s5ItemsCExt b' = s5ItemsCExt b_cur := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hb'ms
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hms_ds : s5ItemsDS b' = s5ItemsDS b_cur := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hb'ms
    have hu0_raw_eq : (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hW0u0 : Dm - 2 ≤ (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
      rw [hu0_raw_eq]; rcases hDm_hub with h | ⟨h, _⟩ <;> (clear * - h; omega)
    have hCap0' : Dm + max (Dm - 2)
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hcap_sum b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect', hu0_raw_eq]; exact hCap0
    have hO_ub : ∀ u : Fin (M - 1),
        let ops0 := ((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        let u0_raw := (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
        let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
        let opsu := ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨ ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2) := by
      intro u ops0 u0_raw O0_eff opsu; left
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
      have hO0_eq : (ops0.map s5OpDF).sum = (((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [ops0]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hOu_eq : (opsu.map s5OpDF).sum = (((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [opsu]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hu0_eq : u0_raw = (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
          ((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length := by
        dsimp only [u0_raw]; rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]
      rcases (hO_dom u).2 with hDm_b0 | hO_ok
      · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
        · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; clear * - h0_sp hu_sp hDm_b0 hdom; omega
        · dsimp only [O0_eff]; rw [hOu_eq]; dsimp only [s5ItemO] at hO0; clear * - hO0; omega
      · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; simpa only [s5ItemO, S5Item.u1, s5ItemU1] using hO_ok
    rw [← hb'ms]
    exact s5_originA1_F3_box_core (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b' c_in hb'l hclen
        (fun it hit => hb_all it (hb'_sub it hit)) hc_all (fun it hit => hbd_b it (hb'_sub it hit)) hc_ops
        js je di' ebi' eci' hdil' hebl' hecl' hdt' (by rw [hb'0]; exact hb0_eq) hc0_eq hpt' hebt' hect' hjs_ne
        (by rw [hms_df]; exact hsum_f) hW0u0 hCap0' hO_ub hcost' (fun htight => by
          rcases h2wu_ex htight with ⟨u1, u2, hne, h1, h2⟩
          let pred : Fin (M - 1) → Bool := fun u =>
            decide (1 ≤ (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
              (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
                (fun op => decide (s5OpDF op = 1))).length)
          have hnd : ((List.finRange (M - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hsub : ({u1, u2} : Finset (Fin (M - 1))) ⊆ ((List.finRange (M - 1)).filter pred).toFinset := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred, decide_eq_true_eq]
            rcases hx with rfl | rfl; exact h1; exact h2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this)
        (by rw [hms_ds]; exact hd)
  by_cases hnot_tight : ¬ ((eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length) ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
          (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
          (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · exact hrun_core b_cur hblen rfl rfl d_int eb_int ec_int hdil hebl hecl hd_tot hpt heb_tot hec_tot hcost_leB
      (fun htight => hnot_tight.resolve_left (fun h => h htight))
  · push Not at hnot_tight
    rcases hnot_tight with ⟨htight, hno2⟩
    have hu0_cur_eq : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hDm_hub0 : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rcases hDm_hub with h | ⟨hge, hstr | ⟨u1, u2, hne, h1, h2⟩⟩
      · exact h
      · rw [hu0_cur_eq] at htight; clear * - htight hstr hDm3; omega
      · exfalso
        have h1' : 1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
            (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h1; clear * - h1; omega
        have h2' : 1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
            (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h2; clear * - h2; omega
        have := hno2 u1 u2 hne h1'; clear * - this h2'; omega
    have hW0z : eb0 + ec0 = 0 := by
      rw [hu0_cur_eq] at htight; clear * - htight hDm_hub0; omega
    have hclose_strict :
        (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) →
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
      rintro ⟨hge1, hO_str⟩
      let u0_b := (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 - 1
      exact s5_F3A_box_core_W0pos (u0_box := u0_b) (W0_box := 1) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3
        b_cur c_in hblen hclen hb_all hc_all hbd_b hc_ops js je d_int eb_int ec_int hdil hebl hecl
        hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
        (by dsimp only [u0_b]; clear * - hge1 hDm3; omega) le_rfl
        (by rw [hu0_cur_eq]; dsimp only [u0_b]; clear * - hW0z hge1 hDm3; omega)
        (by rw [hcap_sum b_cur hblen rfl eb_int ec_int hebl hecl heb_tot hec_tot]
            dsimp only [u0_b]; clear * - hCap0 hge1 hDm3; omega)
        (fun u => by
          left; dsimp only [u0_b]
          have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
          have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
          have hO0_eq : ((((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) := by
            rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
          have hOu_eq : ((((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
              s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) := by
            rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
          rw [hO0_eq, hOu_eq]
          rcases hO_str with hbdm | hO_u
          · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
            · dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h0_sp hu_sp ⊢; clear * - h0_sp hu_sp hbdm hdom hDm3; omega
            · clear * - hO0; omega
          · exact hO_u u)
        hcost_leB hd
    have hDm_sum0 : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      dsimp only [S5Item.u1, s5ItemU1] at hDm_hub0; clear * - hDm_hub0 h0_sp; omega
    have hex_b : ∃ ub : Fin (M - 1), 1 ≤ eb_int[ub.val]'(hebl.symm ▸ ub.isLt) := by
      by_contra h0; push Not at h0
      have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz heb_tot hW0z hc1; omega
    have hex_c : ∃ uc : Fin (M - 1), 1 ≤ ec_int[uc.val]'(hecl.symm ▸ uc.isLt) := by
      by_contra h0; push Not at h0
      have hz : ec_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hecl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz hec_tot hW0z hb1; omega
    rcases hex_b with ⟨u0, hu0_b⟩; rcases hex_c with ⟨uc, huc_c⟩
    have hu0_eq : uc = u0 := by
      by_contra hne; have := hno2 u0 uc (Ne.symm hne) (by clear * - hu0_b; omega); clear * - this huc_c; omega
    subst uc
    have hd_hub0 : d_00 + d_start + d_end = 0 := by
      by_contra hpos; rcases hxor_all (by clear * - hpos; omega) u0.val u0.isLt with h | h <;>
        (clear * - h hu0_b huc_c; omega)
    have hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
        eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
      have := hno2 u0 v hv.symm (by clear * - hu0_b; omega); clear * - this; omega
    have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
        (∀ v : Fin (M - 1), v ≠ u0 → L[v.val]'(by clear * - v hL; omega) = 0) →
        L.sum = L[u0.val]'(by clear * - u0 hL; omega) := fun L hL hz => by
      have hof : L = List.ofFn (fun k : Fin (M - 1) => L[k.val]'(by clear * - k hL; omega)) := by
        apply List.ext_getElem (by simp [hL]); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
      simp [Finset.sum_eq_zero (fun v hv => hz v (Finset.ne_of_mem_erase hv))]
    have heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁ := by
      have h1 := hsum_only eb_int hebl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 heb_tot hW0z; omega
    have hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁ := by
      have h1 := hsum_only ec_int hecl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 hec_tot hW0z; omega
    have hb0_3 : (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 := by clear * - hb0_eq hd_hub0 hW0z; omega
    have hc0_3 : (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 := by clear * - hc0_eq hd_hub0 hW0z; omega
    have hds_z : d_start = 0 := by clear * - hd_hub0; omega
    have hde_z : d_end = 0 := by clear * - hd_hub0; omega
    have hpt0 : ∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_succ_lt hclen hi)).deg := fun i hi => by
      have := hpt i hi; simp only [hds_z, hde_z, ite_self, add_zero] at this; exact this
    have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
        (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
      intro L; induction L with
      | nil => intro _ h; simp at h
      | cons a r ih =>
        intro idx hidx val; cases idx with
        | zero => simp; clear * - ; omega
        | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
    have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
        (L[0]'(s5_lt0_len hL hM3)).dF + (L[v.val + 1]'(s5_lt_succ_len hL v.isLt)).dF ≤ s5ItemsDF L := fun L hL v => by
      cases L with
      | nil => simp at hL; clear * - hL hM3; omega
      | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); clear * - this; omega
    rcases hdom_or_strict with hb_dom | (hstr | h4b | h4c | ⟨hb_ge3, hE3, hCu3_dom⟩ | ⟨u1, u2, hne12, hu1d, hu2d⟩)
    · have hc1_eq1 : c₁ = 1 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1 hd_hub0; omega
      have hdi_u0_0 : d_int[u0.val]'(hdil.symm ▸ u0.isLt) = 0 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1_eq1 hd_hub0; omega
      have hC_clean_or :
          (((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
              (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∧
            Dm + 1 ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF ∧
            ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg + 2)) ∨
          (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg) ∨
          ((b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
            (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
            c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF b_cur - (b_cur[0]'(s5_lt0 hblen hM3)).dF) + (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
          ((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
            ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
              (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF)) ∨
          S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
        rcases hC_tight with h | h | h | (hstr | h4b | h4c | h | ⟨u1, u2, hne12, hu1d, hu2d⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (hclose_strict hstr)
        · exfalso; clear * - h4b hb0_3; omega
        · exfalso; clear * - h4c hc0_3; omega
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · exfalso
          have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega
      rcases hC_clean_or with hC_clean | hsol
      swap
      · exact hsol
      by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(hdil.symm ▸ v.isLt) = 0
      · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
        have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
        set b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
        have hbsw_l : b_sw.length = M := by simp [b_sw, hblen]
        have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
        have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[0]'(s5_lt0_len hblen hM3) :=
          List.getElem_swap_of_ne (by clear * - ; omega) (by clear * - ; omega) _
        have hbsw_u0 : b_sw[u0.val + 1]'(by clear * - u0 hbsw_l; omega) = b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt) := by
          dsimp only [b_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - v hblen; omega)]
        have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt) := by
          dsimp only [b_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - u0 hblen; omega)]
        have hbsw_o : ∀ i (hi : i < M), i ≠ u0.val + 1 → i ≠ v.val + 1 →
            b_sw[i]'(by clear * - hi hbsw_l; omega) = b_cur[i]'(by clear * - hi hblen; omega) := fun i hi h1 h2 =>
          List.getElem_swap_of_ne h1 h2 _
        set ebi' := (eb_int.set u0.val 0).set v.val 1
        have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
        have hebi'_s : eb0 + ebi'.sum = c₁ := by
          have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
          have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) 1
          have hget : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
            rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
          rw [hget] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1_eq1; omega
        have hbv2 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 := by
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
        have hbv_d2 : 2 * (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF ≤ s5ItemsDF b_cur + 1 := by
          rcases hb_d2 _ (List.getElem_mem _) hbv2 with h0 | ⟨w, hw_er, hzw⟩
          · clear * - h0; omega
          · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := b_cur) (n := v.val + 1) (by clear * - v hblen; omega)))
            have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
        have hB0_u0_v : (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
            (b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)).dF +
            (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF ≤ s5ItemsDF b_cur := by
          have h1 : (b_cur.map S5Item.dF).sum = ∑ k : Fin M, (b_cur[k.val]'(by clear * - k hblen; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen]); intro k hk _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
          let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
          let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
          have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
          have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
          have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (b_cur[k.val]'(by clear * - k hblen; omega)).dF)
            (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
        have hC0_u0_v : (c_in[0]'(s5_lt0_len hclen hM3)).dF +
            (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF +
            (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤ s5ItemsDF c_in := by
          have h1 : (c_in.map S5Item.dF).sum = ∑ k : Fin M, (c_in[k.val]'(by clear * - k hclen; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hclen]); intro k hk _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
          let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
          let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
          have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
          have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
          have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (c_in[k.val]'(by clear * - k hclen; omega)).dF)
            (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
        have hcu10 : (c_in[0]'(s5_lt0_len hclen hM3)).u1 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
          have haux : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op) → (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
            intro L; induction L with | nil => intro _; simp [s5OpsDF] | cons a tl ih =>
              intro h; have h1 := h a (by simp); have h2 := ih (fun x hx => h x (by simp [hx]))
              simp only [s5OpsDF]; by_cases ha : s5OpDF a = 1
              · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]; clear * - h1 h2; omega
              · rw [List.filter_cons_of_neg (by simpa using ha)]; clear * - h1 h2; omega
          exact haux _ (fun op hop => (hc_ops _ (List.getElem_mem _) op hop).1)
        have hno2_v := hno2 u0 v hv_ne.symm (by clear * - hu0_b; omega)
        rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at hno2_v
        have hbv_dF0 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF = 0 := by clear * - hno2_v; omega
        have hcv_u1_0 : ((c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
          clear * - hno2_v; omega
        have hCv_O : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF ∨
            (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤
              (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF + 2 := by
          rcases (hO_dom v).2 with h | h
          · exact Or.inl h
          · right
            have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
            have hv_sp := hc_split _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - v hclen; omega))
            dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h hDm_hub0; clear * - h h0_sp hv_sp hcv_u1_0 hDm_hub0 hDm3; omega
        have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
        have hcost_sw : ∀ w : Fin (M - 1), 1 + ((b_sw[w.val + 1]'(by clear * - w hbsw_l; omega)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
            (ebi'[w.val]'(by clear * - w hebi'_l; omega) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) ≤ (t - M) + q - 1 := fun w => by
          by_cases hwu : w = u0
          · subst w; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
            have h := hcost_leB u0; clear * - h hbv_dF0; omega
          · by_cases hwv : w = v
            · subst w; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
              have hvz := hu0_uniq v hv_ne
              rcases (hO_dom v).1 with hCv | ⟨_, _, hCv2⟩
              · rcases hC_clean with ⟨_, hC0_lb, _⟩ | hc_dom | hlim_f | ⟨hb_ge3, _, _⟩
                · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hB0_u0_v hC0_u0_v hCv hC0_lb hvz; omega
                · have hb1_eq1 : b₁ = 1 := by
                    have h := hpt0 u0.val u0.isLt; have h2 := hc_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hclen; omega))
                    clear * - h h2 hc0_3 hec_u0 hb1; omega
                  rcases hCv_O with hB0_dm | hCv_le
                  · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_eq1 hc1_eq1 hDm3 hsum_f hCap_df hDm_sum0 hcu10 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hB0_dm; omega
                  · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_eq1 hc1_eq1 hDm3 hsum_f hCap_df hDm_sum0 hcu10 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hCv_le; omega
                · have hlim_lt := hlim_f hb0_3 hc0_3 hc1_eq1
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hlim_lt; omega
                · exfalso; have := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega)); clear * - this hbv2; omega
              · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv2 hvz; omega
            · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
              have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
              rw [hbsw_o (w.val + 1) (by clear * - w; omega) (by clear * - hne1; omega) (by clear * - hne2; omega)]
              simp only [ebi', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
              exact hcost_leB w
        exact hrun_core b_sw hbsw_l hbsw_ms hbsw_0 d_int ebi' ec_int hdil hebi'_l hecl hd_tot (fun i hi => by
            have h := hpt0 i hi; refine ⟨?_, (hpt i hi).2⟩
            simp only [hde_z, ite_self, add_zero]
            by_cases hiu : i = u0.val
            · subst hiu; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
              clear * - hdi_u0_0 hbv2; omega
            · by_cases hiv : i = v.val
              · subst hiv; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
                have hu := hpt0 u0.val u0.isLt; clear * - hu hdi_u0_0 hv_di0 heb_u0 hc1_eq1; omega
              · rw [hbsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]
                simp only [ebi', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h.1)
          hebi'_s hec_tot hcost_sw (fun _ => ⟨u0, v, hv_ne.symm, by clear * - hec_u0 hb1; omega,
            by simp only [ebi', List.getElem_set_self]; clear * - ; omega⟩)
      · push Not at hv_z
        have hdi_all1 : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := fun v hv => by
          have hpos : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv)
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
          have hle := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
          clear * - hpos h hz hle hb0_3; omega
        by_cases hb1_ge2 : 2 ≤ b₁
        · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
          have hv_ne : v ≠ u0 := fun h => by
            have := congrArg Fin.val h; dsimp only [v] at this
            split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
          have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
          have hv_di1 : d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := hdi_all1 v hv_ne
          set di' := (d_int.set u0.val 1).set v.val 0
          set ebi' := (eb_int.set u0.val 0).set v.val 1
          set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
          have hdi'_s : di'.sum = d_int.sum := by
            have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) 1
            have h2 := hsum_set (d_int.set u0.val 1) v.val (by simp [hdil]) 0
            have hg : (d_int.set u0.val 1)[v.val]'(by simp [hdil]) = 1 := by rw [List.getElem_set_ne (Ne.symm hne_val)]; exact hv_di1
            rw [hg] at h2; dsimp only [di']; clear * - h1 h2 hdi_u0_0; omega
          have hebi'_s : eb0 + ebi'.sum = c₁ := by
            have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
            have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) 1
            have hg : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
            rw [hg] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1_eq1; omega
          have heci'_s : ec0 + eci'.sum = b₁ := by
            have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
            have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
            have hg : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
            rw [hg] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1_ge2; omega
          have hcost_sh : ∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
              (ebi'[w.val]'(by simp [ebi', hebl]) + eci'[w.val]'(by simp [eci', hecl])) ≤ (t - M) + q - 1 := fun w => by
            by_cases hwu : w = u0
            · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
              have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
            · by_cases hwv : w = v
              · subst w; simp only [ebi', eci', List.getElem_set_self]
                have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
                have hB0_v := hsum0_v b_cur hblen v
                have hC0_v := hsum0_v c_in hclen v
                have hcv_3 : 3 ≤ (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg := by
                  have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
                have hsr_m2 : sr = M - 2 := by
                  have hdis : d_int.sum = M - 2 := by
                    have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
                      apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                    rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
                    rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
                  clear * - hd_tot hd_hub0 hdis; omega
                rcases hC_clean with ⟨hCu3, _, _⟩ | hc_dom | hlim_f | ⟨_, _, hCu3⟩
                · have hC_le := hCu3 v hcv_3
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hsr_m2 hB0_v hC0_v hC_le; omega
                · exfalso; have h := hpt0 u0.val u0.isLt; have hle := hc_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hclen; omega))
                  clear * - h hle hc0_3 hec_u0 hb1_ge2; omega
                · have hlim_lt := hlim_f hb0_3 hc0_3 hc1_eq1
                  have hCv : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF + Dm := by
                    rcases (hO_dom v).1 with h | ⟨hd2, _, _⟩
                    · exact h
                    · exfalso; clear * - hcv_3 hd2; omega
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hsr_m2 hB0_v hC0_v hCv hlim_lt; omega
                · have hC_le := hCu3 v hcv_3
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hsr_m2 hB0_v hC0_v hC_le; omega
              · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
                have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
                simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
                exact hcost_leB w
          exact hrun_core b_cur hblen rfl rfl di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
            (by clear * - hd_tot hdi'_s; omega) (fun i hi => by
              have h := hpt0 i hi; simp only [hds_z, hde_z, ite_self, add_zero]
              by_cases hiu : i = u0.val
              · subst hiu; simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                clear * - h hdi_u0_0 heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
              · by_cases hiv : i = v.val
                · subst hiv; have hvz := hu0_uniq v hv_ne
                  simp only [di', ebi', eci', List.getElem_set_self]; clear * - h hvz hv_di1; omega
                · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h)
            hebi'_s heci'_s hcost_sh (fun _ => ⟨u0, v, hv_ne.symm,
              by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hb1_ge2; omega,
              by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩)
        · exfalso
          have hb1_eq1 : b₁ = 1 := by clear * - hb1 hb1_ge2; omega
          exact hna3 ⟨fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with | zero => exact hb0_3 | succ j =>
                have hj := hpt0 j (by clear * - hi hblen; omega)
                by_cases hju : j = u0.val
                · subst hju; clear * - hj hdi_u0_0 heb_u0 hc1_eq1; omega
                · have h1 := hdi_all1 ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - hj h1 hz; omega,
            fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with | zero => exact hc0_3 | succ j =>
                have hj := hpt0 j (by clear * - hi hclen; omega)
                by_cases hju : j = u0.val
                · subst hju; clear * - hj hdi_u0_0 hec_u0 hb1_eq1; omega
                · have h1 := hdi_all1 ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - hj h1 hz; omega,
            by
              have hdis : d_int.sum = M - 2 := by
                have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
                rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
              clear * - hd_tot hd_hub0 hdis; omega, hb1_eq1, hc1_eq1⟩
    · exact hclose_strict hstr
    · exfalso; clear * - h4b hb0_3; omega
    · exfalso; clear * - h4c hc0_3; omega
    · rcases s5_F3A_dmge3_close_alloc_bge3_shift hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 b_cur c_in hblen hclen
          hCap_df hDm_ex hub_b d_int eb_int ec_int hdil hebl hecl hd_tot hds_z hde_z js je hpt0 heb_tot hec_tot
          hsum_f hcost_leB u0 hu0_uniq heb_u0 hec_u0 hb_ge3 hE3 hCu3_dom with
        ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, hdt', hpt', hebt', hect', hcost', u1, u2, hne12, h1, h2⟩
      exact hrun_core b_cur hblen rfl rfl di' ebi' eci' hdi'_l hebi'_l heci'_l hdt' hpt' hebt' hect' hcost'
        (fun _ => ⟨u1, u2, hne12, by clear * - h1; omega, by clear * - h2; omega⟩)
    · exfalso
      have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega


set_option maxHeartbeats 400000 in
omit [Fact H1] in
private lemma s5_fam3_dm3_cleanB_close_alloc_hub0 {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hbf_cl : ∀ it ∈ bf, it.dF = 0)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 3)
    (hcf_O_ex : ∃ y ∈ cf, 3 ≤ s5ItemO y)
    (_hcf_O_ge4 : ∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg)
    (hbox_bc : ((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 6 ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 6) ∨
      (((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 9 ∧
        12 ≤ b₁ + c₁ ∧
        (13 ≤ b₁ + c₁ ∨
          ((∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 8) ∧
            (∀ u : Fin (M - 1), (cf[0]'(s5_lt0_len hcfl hM3)).deg = 9 →
              (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)))))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (_hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (hbf_df0 : s5ItemsDF bf = 0)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_Dc_ge : s5ItemsU1 cf + 3 ≤ s5ItemsDF cf)
    (hbf_le : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hcf_le : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (c_use : List S5Item) (hcul : c_use.length = M)
    (hcums : (c_use : Multiset S5Item) = (cf : Multiset S5Item))
    (hcu_bd : ∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg ≤ 8 ∨
      ((c_use[u.val + 1]'(by clear * - u hcul; omega)).deg ≤ 9 ∧ 13 ≤ b₁ + c₁))
    (hcu_dom : ∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF + 2)
    (hcu_tight : (∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∧
      3 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF ∨ (∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg))
    (d00 ds de eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hd_tot : d00 + ds + de + di.sum = sr)
    (hb0_eq : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0_eq : 3 + d00 + de + ec0 = (c_use[0]'(by clear * - hM3 hcul; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (c_use[i + 1]'(by clear * - hi hcul; omega)).deg)
    (heb_tot : eb0 + ebi.sum = c₁) (hec_tot : ec0 + eci.sum = b₁)
    (hjs_ne : 0 < ds → 0 < de → js ≠ je)
    (_hde0 : de = 0)
    (hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0)
    (hhub0 : d00 + ds + de = 0) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hcu_mem : ∀ it ∈ c_use, it ∈ cf := fun it hit => Multiset.mem_coe.mp (by rw [← hcums]; exact Multiset.mem_coe.mpr hit)
  have hcu_df_eq : s5ItemsDF c_use = s5ItemsDF cf := by
    dsimp only [s5ItemsDF]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcums
  have hcu_ds_eq : s5ItemsDS c_use = s5ItemsDS cf := by
    dsimp only [s5ItemsDS]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcums
  have hcu_u1_eq : s5ItemsU1 c_use = s5ItemsU1 cf := by
    dsimp only [s5ItemsU1]; simpa using congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcums
  have hcu_bext : s5ItemsBExt c_use = s5ItemsBExt cf := by
    dsimp only [s5ItemsBExt]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcums
  have hcu_cext : s5ItemsCExt c_use = s5ItemsCExt cf := by
    dsimp only [s5ItemsCExt]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcums
  have hcu_cms : s5ItemsCMs c_use = s5ItemsCMs cf := by
    simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it : S5Item => it.deg + it.dbc)) hcums
  have hbu_ge5_bd : (∀ it ∈ bf, 5 ≤ it.deg) → ∀ u : Fin (M - 1),
      2 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2) + 2 * M ≤ b₁ + c₁ + 4 := fun h5 u => by
    have hof : (bf.map S5Item.deg).sum = ∑ k : Fin M, (bf[k.val]'(by clear * - k hbfl; omega)).deg := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
    have hpt5 : ∀ k : Fin M, (if k.val = 0 ∨ k.val = u.val + 1 then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg else 5) ≤
        (bf[k.val]'(by clear * - k hbfl; omega)).deg := fun k => by
      by_cases hk : k.val = 0 ∨ k.val = u.val + 1
      · rw [if_pos hk]; rcases hk with h0 | hu
        · simp only [h0]; exact hbf_le _ (List.getElem_mem _)
        · simp only [hu]; exact le_rfl
      · rw [if_neg hk]; exact h5 _ (List.getElem_mem _)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpt5 k)
    have hsum_l : (∑ k : Fin M, if k.val = 0 ∨ k.val = u.val + 1 then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg else 5) =
        2 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg + 5 * (M - 2) := by
      have hsp : ∀ k : Fin M, (if k.val = 0 ∨ k.val = u.val + 1 then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg else 5) =
          5 + (if k = ⟨0, by clear * - hM3; omega⟩ then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 5 else 0) +
          (if k = ⟨u.val + 1, by clear * - u; omega⟩ then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 5 else 0) := fun k => by
        have hge5 := h5 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
        by_cases h0 : k.val = 0
        · have hk0 : k = ⟨0, by clear * - hM3; omega⟩ := Fin.ext h0
          have hku : k ≠ ⟨u.val + 1, by clear * - u; omega⟩ := fun h => by have := congrArg Fin.val h; simp [h0] at this
          rw [if_pos (Or.inl h0), if_pos hk0, if_neg hku]; clear * - hge5; omega
        · by_cases hu : k.val = u.val + 1
          · have hk0 : k ≠ ⟨0, by clear * - hM3; omega⟩ := fun h => h0 (congrArg Fin.val h)
            have hku : k = ⟨u.val + 1, by clear * - u; omega⟩ := Fin.ext hu
            rw [if_pos (Or.inr hu), if_neg hk0, if_pos hku]; clear * - hge5; omega
          · have hk0 : k ≠ ⟨0, by clear * - hM3; omega⟩ := fun h => h0 (congrArg Fin.val h)
            have hku : k ≠ ⟨u.val + 1, by clear * - u; omega⟩ := fun h => hu (congrArg Fin.val h)
            rw [if_neg (by tauto), if_neg hk0, if_neg hku]
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hge5 := h5 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      clear * - hge5 hM3; omega
    have hge5 := h5 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    rw [← hof, hsum_l] at hs; clear * - hs hs1 hsrb hM3 hge5; omega
  have h2pq : 2 * ((t - M) + q - 1) ≥ M + s5ItemsDF c_use + b₁ + c₁ := by
    rw [hcu_df_eq]; clear * - hpq hqt hMt1 hq3 hsum_f hbf_df0; omega
  have hcu_pair_sum : ∀ u : Fin (M - 1),
      (c_use[0]'(by clear * - hM3 hcul; omega)).dF + (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ s5ItemsDF c_use := fun u =>
    s5h_map_sum_pair_le S5Item.dF c_use (by clear * - hM3 hcul; omega) (by clear * - u hcul; omega)
  have hO_dom : ∀ u : Fin (M - 1),
      ((c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF + 3 ∨
        ((c_use[u.val + 1]'(by clear * - u hcul; omega)).deg = 2 ∧
          s5ItemO (c_use[u.val + 1]'(by clear * - u hcul; omega)) = 0 ∧
          2 * (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF + 3 ≤ s5ItemsDF c_use + 1)) ∧
      (3 - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
        s5ItemO (c_use[u.val + 1]'(by clear * - u hcul; omega)) ≤
          s5ItemO (c_use[0]'(by clear * - hM3 hcul; omega)) +
          (max (3 - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1) - (3 - 2)) + 3) := fun u => by
    have hdu := hcu_dom u
    have hsp0 := s5Item_dF_eq_u1_add_O (c_use[0]'(by clear * - hM3 hcul; omega))
      (fun op hop => (hcf_ops _ (hcu_mem _ (List.getElem_mem _)) op hop).1)
    have hspu := s5Item_dF_eq_u1_add_O (c_use[u.val + 1]'(by clear * - u hcul; omega))
      (fun op hop => (hcf_ops _ (hcu_mem _ (List.getElem_mem _)) op hop).1)
    refine ⟨Or.inl (by clear * - hdu; omega), Or.inr ?_⟩
    clear * - hdu hsp0 hspu; omega
  have hC_tight :
      ((∀ u : Fin (M - 1), 3 ≤ (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg →
          (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∧
        3 + 1 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF ∧
        ((∃ z ∈ bf, z.deg = 2) → ∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg + 2)) ∨
      (∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg) ∨
      ((bf[0]'(s5_lt0_len hbfl hM3)).deg = 3 → (c_use[0]'(by clear * - hM3 hcul; omega)).deg = 3 →
        c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF bf - (bf[0]'(s5_lt0_len hbfl hM3)).dF) + (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∨
      ((3 - 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∧
          (3 - 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_use[u.val + 1]'(by clear * - u hcul; omega)) ≤
              s5ItemO (c_use[0]'(by clear * - hM3 hcul; omega)) +
              ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 - 1 - (3 - 2)) + 3)) ∨
        4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨
        4 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg ∨
        (((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg →
            (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF ∧
          1 ≤ (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF))) := by
    rcases hcu_tight with _ | hdeg
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - hbf0_5; omega)))))
    · exact Or.inr (Or.inl hdeg)
  have hd00_0 : d00 = 0 := by clear * - hhub0; omega
  have hds_0 : ds = 0 := by clear * - hhub0; omega
  have hde_0 : de = 0 := by clear * - hhub0; omega
  have heb0_2 : 2 ≤ eb0 := by clear * - hb0_eq hd00_0 hds_0 hbf0_5; omega
  have hdi_sum : di.sum = sr := by clear * - hd_tot hhub0; omega
  have hdi_le : ∀ i (hi : i < M - 1), di[i]'(hdil.symm ▸ hi) ≤
      min ((bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg - 2) ((c_use[i + 1]'(by clear * - hi hcul; omega)).deg - 2) := fun i hi => by
    have hp := hpt i hi; simp only [hds_0, hde_0, ite_self, add_zero] at hp; clear * - hp; omega
  rcases s5_alloc_balance_dint sr bf c_use di hM3 hbfl hcul (fun it hit => by have h := hbf3 it hit; clear * - h; omega)
      (fun it hit => by have h := hcf3 it (hcu_mem it hit); clear * - h; omega) hdil hdi_sum hdi_le le_rfl with
    ⟨di', hdi'l, hdi'_sum, hdi'_le, hdi'_bal⟩
  let ebi' : List ℕ := List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2 - di'[i.val]'(by clear * - i hdi'l; omega))
  let eci' : List ℕ := List.ofFn (fun i : Fin (M - 1) => (c_use[i.val + 1]'(by clear * - i hcul; omega)).deg - 2 - di'[i.val]'(by clear * - i hdi'l; omega))
  have hebi'l : ebi'.length = M - 1 := by simp [ebi']
  have heci'l : eci'.length = M - 1 := by simp [eci']
  have hpt' : ∀ i (hi : i < M - 1),
      2 + di'[i]'(by clear * - hi hdi'l; omega) + (if i = je.val then 0 else 0) + ebi'[i]'(by clear * - hi hebi'l; omega) =
        (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di'[i]'(by clear * - hi hdi'l; omega) + (if i = js.val then 0 else 0) + eci'[i]'(by clear * - hi heci'l; omega) =
        (c_use[i + 1]'(by clear * - hi hcul; omega)).deg := fun i hi => by
    have hl := hdi'_le i hi; simp only [ebi', eci', List.getElem_ofFn, ite_self, add_zero]
    have h1 := hbf3 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
    have h2 := hcf3 _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := i + 1) (by clear * - hi hcul; omega)))
    clear * - hl h1 h2; omega
  have heb_tot' : eb0 + ebi'.sum = c₁ := by
    have h1 : ebi'.sum + di'.sum = ebi.sum + di.sum := by
      have hs_b : ∀ (D E : List ℕ) (hDl : D.length = M - 1) (hEl : E.length = M - 1),
          (∀ i (hi : i < M - 1), 2 + D[i]'(by clear * - hi hDl; omega) + E[i]'(by clear * - hi hEl; omega) =
            (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg) →
          E.sum + D.sum + 2 * (M - 1) = ∑ i : Fin (M - 1), (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg := fun D E hDl hEl h => by
        have hE : E.sum = ∑ i : Fin (M - 1), E[i.val]'(by clear * - i hEl; omega) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hEl]); intro i hi _; simp
        have hD : D.sum = ∑ i : Fin (M - 1), D[i.val]'(by clear * - i hDl; omega) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hDl]); intro i hi _; simp
        rw [hE, hD, ← Finset.sum_add_distrib]
        have h2 : ∑ i : Fin (M - 1), (E[i.val]'(by clear * - i hEl; omega) + D[i.val]'(by clear * - i hDl; omega)) + 2 * (M - 1) =
            ∑ i : Fin (M - 1), (2 + D[i.val]'(by clear * - i hDl; omega) + E[i.val]'(by clear * - i hEl; omega)) := by
          rw [show 2 * (M - 1) = ∑ _ : Fin (M - 1), 2 by simp [mul_comm], ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ac_rfl
        rw [h2]; apply Finset.sum_congr rfl; intro i _; exact h i.val i.isLt
      have ha := hs_b di' ebi' hdi'l hebi'l (fun i hi => by have := (hpt' i hi).1; simp at this; exact this)
      have hb := hs_b di ebi hdil hebl (fun i hi => by have := (hpt i hi).1; simp [hde_0] at this; exact this)
      clear * - ha hb; omega
    rw [hdi'_sum, hdi_sum] at h1; clear * - h1 heb_tot; omega
  have hec_tot' : ec0 + eci'.sum = b₁ := by
    have h1 : eci'.sum + di'.sum = eci.sum + di.sum := by
      have hs_c : ∀ (D E : List ℕ) (hDl : D.length = M - 1) (hEl : E.length = M - 1),
          (∀ i (hi : i < M - 1), 2 + D[i]'(by clear * - hi hDl; omega) + E[i]'(by clear * - hi hEl; omega) =
            (c_use[i + 1]'(by clear * - hi hcul; omega)).deg) →
          E.sum + D.sum + 2 * (M - 1) = ∑ i : Fin (M - 1), (c_use[i.val + 1]'(by clear * - i hcul; omega)).deg := fun D E hDl hEl h => by
        have hE : E.sum = ∑ i : Fin (M - 1), E[i.val]'(by clear * - i hEl; omega) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hEl]); intro i hi _; simp
        have hD : D.sum = ∑ i : Fin (M - 1), D[i.val]'(by clear * - i hDl; omega) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hDl]); intro i hi _; simp
        rw [hE, hD, ← Finset.sum_add_distrib]
        have h2 : ∑ i : Fin (M - 1), (E[i.val]'(by clear * - i hEl; omega) + D[i.val]'(by clear * - i hDl; omega)) + 2 * (M - 1) =
            ∑ i : Fin (M - 1), (2 + D[i.val]'(by clear * - i hDl; omega) + E[i.val]'(by clear * - i hEl; omega)) := by
          rw [show 2 * (M - 1) = ∑ _ : Fin (M - 1), 2 by simp [mul_comm], ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ac_rfl
        rw [h2]; apply Finset.sum_congr rfl; intro i _; exact h i.val i.isLt
      have ha := hs_c di' eci' hdi'l heci'l (fun i hi => by have := (hpt' i hi).2; simp at this; exact this)
      have hb := hs_c di eci hdil hecl (fun i hi => by have := (hpt i hi).2; simp [hds_0] at this; exact this)
      clear * - ha hb; omega
    rw [hdi'_sum, hdi_sum] at h1; clear * - h1 hec_tot; omega
  have hEtot_eq : (∑ j : Fin (M - 1), (((bf[j.val + 1]'(s5_lt_succ_len hbfl j.isLt)).deg - 2 - di'[j.val]'(by clear * - j hdi'l; omega)) +
      ((c_use[j.val + 1]'(by clear * - j hcul; omega)).deg - 2 - di'[j.val]'(by clear * - j hdi'l; omega)))) = ebi'.sum + eci'.sum := by
    rw [Finset.sum_add_distrib]; simp only [ebi', eci', List.sum_ofFn]
  have hcost : ∀ u : Fin (M - 1), 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF) +
      (ebi'[u.val]'(by clear * - u hebi'l; omega) + eci'[u.val]'(by clear * - u heci'l; omega)) ≤ (t - M) + q - 1 := fun u => by
    have hbfu0 := hbf_cl _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    have hdu := hcu_dom u; have hpu := hcu_pair_sum u
    have hbal := hdi'_bal u.val u.isLt; rw [hEtot_eq] at hbal
    have hebi_eq : ebi'[u.val]'(by clear * - u hebi'l; omega) = (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2 - di'[u.val]'(by clear * - u hdi'l; omega) := by
      simp [ebi']
    have heci_eq : eci'[u.val]'(by clear * - u heci'l; omega) = (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg - 2 - di'[u.val]'(by clear * - u hdi'l; omega) := by
      simp [eci']
    rw [← hebi_eq, ← heci_eq] at hbal
    have hbu_le := hbf_le _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    have hcu_le := hcf_le _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := u.val + 1) (by clear * - u hcul; omega)))
    have hbu3 := hbf3 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    have hcu3 := hcf3 _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := u.val + 1) (by clear * - u hcul; omega)))
    rcases hbal with h2e | he0 | hc0 | hdsr
    · clear * - hbfu0 hdu hpu h2e heb_tot' hec_tot' heb0_2 h2pq hM3; omega
    · have hdi1 : 1 ≤ di'[u.val]'(by clear * - u hdi'l; omega) := by clear * - hebi_eq he0 hbu3; omega
      rcases hbox_bc with ⟨_, hc6⟩ | ⟨_, _, h12, _⟩
      · clear * - hbfu0 hdu hpu he0 heci_eq hdi1 hcu_le hc6 h2pq hM3 hb1 hc1; omega
      · rcases hcu_bd u with hcu8 | ⟨hcu9, h13⟩
        · clear * - hbfu0 hdu hpu he0 heci_eq hdi1 hcu8 h12 h2pq hM3; omega
        · clear * - hbfu0 hdu hpu he0 heci_eq hdi1 hcu9 h13 h2pq hM3; omega
    · have hdi1 : 1 ≤ di'[u.val]'(by clear * - u hdi'l; omega) := by clear * - heci_eq hc0 hcu3; omega
      rcases hbox_bc with ⟨hb6, _⟩ | ⟨hb8 | hb5, _, h12, _⟩
      · clear * - hbfu0 hdu hpu hc0 hebi_eq hdi1 hbu_le hb6 h2pq hM3 hb1 hc1; omega
      · clear * - hbfu0 hdu hpu hc0 hebi_eq hdi1 hbu_le hb8 h12 h2pq hM3; omega
      · have h5u := hbu_ge5_bd hb5 u; clear * - hbfu0 hdu hpu hc0 hebi_eq hdi1 h5u h12 h2pq hM3; omega
    · -- d_int'[u] = sr => for all j != u, d_int'[j] = 0, so ebi'[u] <= c1 - eb0, eci'[u] <= b1 - ec0,
      -- and at any j != u (exists since M >= 3): 1 <= b[j+1] - 2 = ebi'[j], 1 <= c[j+1] - 2 = eci'[j],
      -- while ebi'[u] <= b[u+1]-2-sr <= 6 and eci'[u] <= c[u+1]-2-sr <= 6!
      have hebi_le : ebi'[u.val]'(by clear * - u hebi'l; omega) ≤ ebi'.sum := List.le_sum_of_mem (List.getElem_mem _)
      have heci_le : eci'[u.val]'(by clear * - u heci'l; omega) ≤ eci'.sum := List.le_sum_of_mem (List.getElem_mem _)
      have hdi_j0 : ∃ j : Fin (M - 1), j ≠ u := by
        by_cases hu0 : u.val = 0
        · exact ⟨⟨1, by clear * - hM3; omega⟩, fun h => by have := congrArg Fin.val h; simp [hu0] at this⟩
        · exact ⟨⟨0, by clear * - hM3; omega⟩, fun h => by have := congrArg Fin.val h; simp at this; exact hu0 this.symm⟩
      rcases hdi_j0 with ⟨j, hju⟩
      have hdj0 : di'[j.val]'(by clear * - j hdi'l; omega) = 0 := by
        have h2s : di'[u.val]'(by clear * - u hdi'l; omega) + di'[j.val]'(by clear * - j hdi'l; omega) ≤ di'.sum := by
          have hfn : di'.sum = ∑ k : Fin (M - 1), di'[k.val]'(by clear * - k hdi'l; omega) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdi'l]); intro i hi _; simp
          rw [hfn]
          have hsub := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => di'[k.val]'(by clear * - k hdi'l; omega))
            (Finset.subset_univ ({u, j} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair hju.symm] at hsub; exact hsub
        clear * - h2s hdsr hdi'_sum; omega
      -- If sr >= 1 then di'[u] >= 1 so ebi'[u] <= B0-3, eci'[u] <= C0-3; if sr = 0 then eb0+ec0 >= 3 and B0<=8, C0<=8...
      have hpair_e : ebi'[u.val]'(by clear * - u hebi'l; omega) + ebi'[j.val]'(by clear * - j hebi'l; omega) ≤ ebi'.sum ∧
          eci'[u.val]'(by clear * - u heci'l; omega) + eci'[j.val]'(by clear * - j heci'l; omega) ≤ eci'.sum := by
        constructor
        · have hfn : ebi'.sum = ∑ k : Fin (M - 1), ebi'[k.val]'(by clear * - k hebi'l; omega) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebi'l]); intro i hi _; simp
          rw [hfn]
          have hsub := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => ebi'[k.val]'(by clear * - k hebi'l; omega))
            (Finset.subset_univ ({u, j} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair hju.symm] at hsub; exact hsub
        · have hfn : eci'.sum = ∑ k : Fin (M - 1), eci'[k.val]'(by clear * - k heci'l; omega) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [heci'l]); intro i hi _; simp
          rw [hfn]
          have hsub := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci'[k.val]'(by clear * - k heci'l; omega))
            (Finset.subset_univ ({u, j} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair hju.symm] at hsub; exact hsub
      have hbj3 := hbf3 _ (List.getElem_mem (l := bf) (n := j.val + 1) (by clear * - j hbfl; omega))
      have hcj3 := hcf3 _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := j.val + 1) (by clear * - j hcul; omega)))
      have hej_ge1 : 1 ≤ ebi'[j.val]'(by clear * - j hebi'l; omega) ∧ 1 ≤ eci'[j.val]'(by clear * - j heci'l; omega) := by
        simp only [ebi', eci', List.getElem_ofFn, hdj0]; clear * - hbj3 hcj3; omega
      have h2ebi : 2 * ebi'[u.val]'(by clear * - u hebi'l; omega) ≤ c₁ := by
        clear * - hb0_eq hd00_0 hds_0 hbu_le hebi_eq hpair_e hej_ge1 heb_tot'; omega
      rcases hcu_tight with ⟨hdom0, h40⟩ | hdeg0
      · have h3tq : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * s5ItemsDF c_use + 2 * b₁ + 2 * c₁ := by
          rw [hcu_df_eq]; clear * - hpq hqt hM3 hsum_f hbf_df0; omega
        have hdom_u := hdom0 u
        rcases hcu_bd u with hcu8 | ⟨hcu9, h13⟩
        · clear * - hbfu0 hdom_u hpu h40 h2ebi hpair_e hej_ge1 heb_tot' hec_tot' heb0_2 heci_eq hcu8 h3tq hM3; omega
        · clear * - hbfu0 hdom_u hpu h40 h2ebi hpair_e hej_ge1 heb_tot' hec_tot' heb0_2 heci_eq hcu9 h13 h3tq hM3 hb1 hc1; omega
      · have h2eci : 2 * eci'[u.val]'(by clear * - u heci'l; omega) ≤ b₁ := by
          have hle_u := hdeg0 _ (List.getElem_mem (l := c_use) (n := u.val + 1) (by clear * - u hcul; omega))
          clear * - hc0_eq hd00_0 hde_0 hle_u heci_eq hpair_e hej_ge1 hec_tot'; omega
        have h3tq : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * s5ItemsDF c_use + 2 * b₁ + 2 * c₁ := by
          rw [hcu_df_eq]; clear * - hpq hqt hM3 hsum_f hbf_df0; omega
        have hDc3 : 3 ≤ s5ItemsDF c_use := by rw [hcu_df_eq]; clear * - hcf_Dc_ge; omega
        clear * - hbfu0 hdu hpu hDc3 h2ebi h2eci hpair_e hej_ge1 heb_tot' hec_tot' heb0_2 h3tq hM3 hb1 hc1; omega
  rw [← hcums]; exact s5_F3A_dmge3_close_alloc (d := d) (sr := sr) (Dm := 3) (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := eb0) (ec0 := ec0)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq (by clear * - hb1; omega) (by clear * - hc1; omega) le_rfl
      bf c_use hbfl hcul hbf_all (fun it hit => hcf_all it (hcu_mem it hit)) hbf_op1
      (fun it hit => hcf_ops it (hcu_mem it hit))
      (fun z hz h2 => by exfalso; have := hbf3 z hz; clear * - this h2; omega)
      (by have hb0_0 := hbf_cl _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega))
          have hcu0 := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem (l := c_use) (n := 0) (by clear * - hM3 hcul; omega)))
          dsimp only [s5ItemsU1, S5Item.u1] at hcu0 ⊢; clear * - hb1 hc1 hb0_0 hcu0; omega)
      (by rw [hcu_df_eq]; clear * - hb1 hc1 hcf_Dc_ge; omega)
      (by rw [hcu_df_eq]; clear * - hcf_Dc_ge; omega)
      hO_dom hC_tight (Or.inl hbf_le)
      (by rw [hbf_df0]; clear * - hsrb; omega)
      (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0_5; omega)
      js je di' ebi' eci' hdi'l hebi'l heci'l
      (Or.inr ⟨by clear * - heb0_2; omega, Or.inl (by clear * - heb0_2; omega)⟩)
      (by clear * - hdi'_sum; omega) (by clear * - hb0_eq hd00_0 hds_0; omega) (by clear * - hc0_eq hd00_0 hde_0; omega)
      hpt' heb_tot' hec_tot' (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
      (by rw [hcu_df_eq]; exact hsum_f) hcost (by rw [hcu_ds_eq]; exact hd)


set_option maxHeartbeats 400000 in
omit [Fact H1] in
private lemma s5_fam3_dm3_cleanB_close_alloc_pos {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hbf_cl : ∀ it ∈ bf, it.dF = 0)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 3)
    (hcf_O_ex : ∃ y ∈ cf, 3 ≤ s5ItemO y)
    (hcf_O_ge4 : ∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg)
    (hbox_bc : ((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 6 ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 6) ∨
      (((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 9 ∧
        12 ≤ b₁ + c₁ ∧
        (13 ≤ b₁ + c₁ ∨
          ((∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 8) ∧
            (∀ u : Fin (M - 1), (cf[0]'(s5_lt0_len hcfl hM3)).deg = 9 →
              (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)))))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (_hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (hbf_df0 : s5ItemsDF bf = 0)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_Dc_ge : s5ItemsU1 cf + 3 ≤ s5ItemsDF cf)
    (hbf_le : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hcf_le : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (c_use : List S5Item) (hcul : c_use.length = M)
    (hcums : (c_use : Multiset S5Item) = (cf : Multiset S5Item))
    (hcu_bd : ∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg ≤ 8 ∨
      ((c_use[u.val + 1]'(by clear * - u hcul; omega)).deg ≤ 9 ∧ 13 ≤ b₁ + c₁))
    (hcu_dom : ∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF + 2)
    (hcu_tight : (∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∧
      3 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF ∨ (∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg))
    (d00 ds de eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hd_tot : d00 + ds + de + di.sum = sr)
    (hb0_eq : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0_eq : 3 + d00 + de + ec0 = (c_use[0]'(by clear * - hM3 hcul; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (c_use[i + 1]'(by clear * - hi hcul; omega)).deg)
    (heb_tot : eb0 + ebi.sum = c₁) (hec_tot : ec0 + eci.sum = b₁)
    (hjs_ne : 0 < ds → 0 < de → js ≠ je)
    (hde0 : de = 0)
    (hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0)
    (hhub0 : ¬ d00 + ds + de = 0) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hcu_mem : ∀ it ∈ c_use, it ∈ cf := fun it hit => Multiset.mem_coe.mp (by rw [← hcums]; exact Multiset.mem_coe.mpr hit)
  have hcu_df_eq : s5ItemsDF c_use = s5ItemsDF cf := by
    dsimp only [s5ItemsDF]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcums
  have hcu_ds_eq : s5ItemsDS c_use = s5ItemsDS cf := by
    dsimp only [s5ItemsDS]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcums
  have hcu_u1_eq : s5ItemsU1 c_use = s5ItemsU1 cf := by
    dsimp only [s5ItemsU1]; simpa using congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcums
  have hcu_bext : s5ItemsBExt c_use = s5ItemsBExt cf := by
    dsimp only [s5ItemsBExt]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcums
  have hcu_cext : s5ItemsCExt c_use = s5ItemsCExt cf := by
    dsimp only [s5ItemsCExt]; simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcums
  have hcu_cms : s5ItemsCMs c_use = s5ItemsCMs cf := by
    simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it : S5Item => it.deg + it.dbc)) hcums
  have hbu_ge5_bd : (∀ it ∈ bf, 5 ≤ it.deg) → ∀ u : Fin (M - 1),
      2 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2) + 2 * M ≤ b₁ + c₁ + 4 := fun h5 u => by
    have hof : (bf.map S5Item.deg).sum = ∑ k : Fin M, (bf[k.val]'(by clear * - k hbfl; omega)).deg := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
    have hpt5 : ∀ k : Fin M, (if k.val = 0 ∨ k.val = u.val + 1 then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg else 5) ≤
        (bf[k.val]'(by clear * - k hbfl; omega)).deg := fun k => by
      by_cases hk : k.val = 0 ∨ k.val = u.val + 1
      · rw [if_pos hk]; rcases hk with h0 | hu
        · simp only [h0]; exact hbf_le _ (List.getElem_mem _)
        · simp only [hu]; exact le_rfl
      · rw [if_neg hk]; exact h5 _ (List.getElem_mem _)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hpt5 k)
    have hsum_l : (∑ k : Fin M, if k.val = 0 ∨ k.val = u.val + 1 then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg else 5) =
        2 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg + 5 * (M - 2) := by
      have hsp : ∀ k : Fin M, (if k.val = 0 ∨ k.val = u.val + 1 then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg else 5) =
          5 + (if k = ⟨0, by clear * - hM3; omega⟩ then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 5 else 0) +
          (if k = ⟨u.val + 1, by clear * - u; omega⟩ then (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 5 else 0) := fun k => by
        have hge5 := h5 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
        by_cases h0 : k.val = 0
        · have hk0 : k = ⟨0, by clear * - hM3; omega⟩ := Fin.ext h0
          have hku : k ≠ ⟨u.val + 1, by clear * - u; omega⟩ := fun h => by have := congrArg Fin.val h; simp [h0] at this
          rw [if_pos (Or.inl h0), if_pos hk0, if_neg hku]; clear * - hge5; omega
        · by_cases hu : k.val = u.val + 1
          · have hk0 : k ≠ ⟨0, by clear * - hM3; omega⟩ := fun h => h0 (congrArg Fin.val h)
            have hku : k = ⟨u.val + 1, by clear * - u; omega⟩ := Fin.ext hu
            rw [if_pos (Or.inr hu), if_neg hk0, if_pos hku]; clear * - hge5; omega
          · have hk0 : k ≠ ⟨0, by clear * - hM3; omega⟩ := fun h => h0 (congrArg Fin.val h)
            have hku : k ≠ ⟨u.val + 1, by clear * - u; omega⟩ := fun h => hu (congrArg Fin.val h)
            rw [if_neg (by tauto), if_neg hk0, if_neg hku]
      simp_rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hge5 := h5 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      clear * - hge5 hM3; omega
    have hge5 := h5 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    rw [← hof, hsum_l] at hs; clear * - hs hs1 hsrb hM3 hge5; omega
  have h2pq : 2 * ((t - M) + q - 1) ≥ M + s5ItemsDF c_use + b₁ + c₁ := by
    rw [hcu_df_eq]; clear * - hpq hqt hMt1 hq3 hsum_f hbf_df0; omega
  have hcu_pair_sum : ∀ u : Fin (M - 1),
      (c_use[0]'(by clear * - hM3 hcul; omega)).dF + (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ s5ItemsDF c_use := fun u =>
    s5h_map_sum_pair_le S5Item.dF c_use (by clear * - hM3 hcul; omega) (by clear * - u hcul; omega)
  have hO_dom : ∀ u : Fin (M - 1),
      ((c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF + 3 ∨
        ((c_use[u.val + 1]'(by clear * - u hcul; omega)).deg = 2 ∧
          s5ItemO (c_use[u.val + 1]'(by clear * - u hcul; omega)) = 0 ∧
          2 * (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF + 3 ≤ s5ItemsDF c_use + 1)) ∧
      (3 - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
        s5ItemO (c_use[u.val + 1]'(by clear * - u hcul; omega)) ≤
          s5ItemO (c_use[0]'(by clear * - hM3 hcul; omega)) +
          (max (3 - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1) - (3 - 2)) + 3) := fun u => by
    have hdu := hcu_dom u
    have hsp0 := s5Item_dF_eq_u1_add_O (c_use[0]'(by clear * - hM3 hcul; omega))
      (fun op hop => (hcf_ops _ (hcu_mem _ (List.getElem_mem _)) op hop).1)
    have hspu := s5Item_dF_eq_u1_add_O (c_use[u.val + 1]'(by clear * - u hcul; omega))
      (fun op hop => (hcf_ops _ (hcu_mem _ (List.getElem_mem _)) op hop).1)
    refine ⟨Or.inl (by clear * - hdu; omega), Or.inr ?_⟩
    clear * - hdu hsp0 hspu; omega
  have hC_tight :
      ((∀ u : Fin (M - 1), 3 ≤ (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg →
          (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∧
        3 + 1 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF ∧
        ((∃ z ∈ bf, z.deg = 2) → ∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg + 2)) ∨
      (∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg) ∨
      ((bf[0]'(s5_lt0_len hbfl hM3)).deg = 3 → (c_use[0]'(by clear * - hM3 hcul; omega)).deg = 3 →
        c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF bf - (bf[0]'(s5_lt0_len hbfl hM3)).dF) + (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∨
      ((3 - 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∧
          (3 - 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_use[u.val + 1]'(by clear * - u hcul; omega)) ≤
              s5ItemO (c_use[0]'(by clear * - hM3 hcul; omega)) +
              ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 - 1 - (3 - 2)) + 3)) ∨
        4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨
        4 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg ∨
        (((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg →
            (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF ∧
          1 ≤ (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF))) := by
    rcases hcu_tight with _ | hdeg
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by clear * - hbf0_5; omega)))))
    · exact Or.inr (Or.inl hdeg)
  -- d00 + ds + de > 0: hxor holds! Also trade 1..2 units from d00 to d_end/d_start if needed for hDm_hub.
  have hhub_pos : 0 < d00 + ds + de := by clear * - hhub0; omega
  have hclose_pos : ∀ (d00' ds' de' eb0' ec0' : ℕ) (js' je' : Fin (M - 1)) (di' ebi' eci' : List ℕ)
      (hdi'l : di'.length = M - 1) (hebi'l : ebi'.length = M - 1) (heci'l : eci'.length = M - 1),
      d00' + ds' + de' + di'.sum = sr →
      3 + d00' + ds' + eb0' = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
      3 + d00' + de' + ec0' = (c_use[0]'(by clear * - hM3 hcul; omega)).deg →
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(by clear * - hi hdi'l; omega) + (if i = je'.val then de' else 0) + ebi'[i]'(by clear * - hi hebi'l; omega) =
          (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di'[i]'(by clear * - hi hdi'l; omega) + (if i = js'.val then ds' else 0) + eci'[i]'(by clear * - hi heci'l; omega) =
          (c_use[i + 1]'(by clear * - hi hcul; omega)).deg) →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < ds' → 0 < de' → js' ≠ je') →
      (∀ i (hi : i < M - 1), ebi'[i]'(by clear * - hi hebi'l; omega) = 0 ∨ eci'[i]'(by clear * - hi heci'l; omega) = 0) →
      (1 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∨ 2 ≤ eb0' + ec0') →
      S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
    intro d00' ds' de' eb0' ec0' js' je' di' ebi' eci' hdi'l hebi'l heci'l
      hd_tot' hb0_eq' hc0_eq' hpt' heb_tot' hec_tot' hjs_ne' hxor' hhub_ok
    have hcost : ∀ u : Fin (M - 1), 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF) +
        (ebi'[u.val]'(by clear * - u hebi'l; omega) + eci'[u.val]'(by clear * - u heci'l; omega)) ≤ (t - M) + q - 1 := fun u => by
      have hbfu0 := hbf_cl _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hdu := hcu_dom u; have hpu := hcu_pair_sum u
      have hbu_le := hbf_le _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hcu_le := hcf_le _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := u.val + 1) (by clear * - u hcul; omega)))
      have hbu3 := hbf3 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hcu3 := hcf3 _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := u.val + 1) (by clear * - u hcul; omega)))
      have hpu_eq := hpt' u.val u.isLt
      rcases hxor' u.val u.isLt with he0 | hc0
      · have h3tq : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * s5ItemsDF c_use + 2 * b₁ + 2 * c₁ := by
          rw [hcu_df_eq]; clear * - hpq hqt hM3 hsum_f hbf_df0; omega
        have h3Cu : 3 * (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ 2 * s5ItemsDF c_use + 3 := by
          clear * - hdu hpu; omega
        rcases hbox_bc with ⟨_, hc6⟩ | ⟨_, _, h12, _⟩
        · clear * - hbfu0 h3Cu he0 hpu_eq hcu_le hc6 h3tq hM3 hb1 hc1; omega
        · rcases hcu_bd u with hcu8 | ⟨hcu9, h13⟩
          · clear * - hbfu0 h3Cu he0 hpu_eq hcu8 h12 h3tq hM3; omega
          · clear * - hbfu0 h3Cu he0 hpu_eq hcu9 h13 h3tq hM3; omega
      · have h3tq : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * s5ItemsDF c_use + 2 * b₁ + 2 * c₁ := by
          rw [hcu_df_eq]; clear * - hpq hqt hM3 hsum_f hbf_df0; omega
        have h3Cu : 3 * (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ 2 * s5ItemsDF c_use + 3 := by
          clear * - hdu hpu; omega
        rcases hbox_bc with ⟨hb6, _⟩ | ⟨hb8 | hb5, _, h12, _⟩
        · clear * - hbfu0 h3Cu hc0 hpu_eq hbu_le hb6 h3tq hM3 hb1 hc1; omega
        · clear * - hbfu0 h3Cu hc0 hpu_eq hbu_le hb8 h12 h3tq hM3; omega
        · have h5u := hbu_ge5_bd hb5 u; clear * - hbfu0 h3Cu hc0 hpu_eq h5u h12 h3tq hM3; omega
    have hDm_hub : 3 - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∨
        (3 - 2 ≤ (eb0' + ec0') + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∧
          (3 - 1 ≤ (eb0' + ec0') + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∨
            ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
              1 ≤ (ebi'[u1.val]'(by clear * - u1 hebi'l; omega) + eci'[u1.val]'(by clear * - u1 heci'l; omega)) +
                (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF + (c_use[u1.val + 1]'(by clear * - u1 hcul; omega)).u1 ∧
              1 ≤ (ebi'[u2.val]'(by clear * - u2 hebi'l; omega) + eci'[u2.val]'(by clear * - u2 heci'l; omega)) +
                (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF + (c_use[u2.val + 1]'(by clear * - u2 hcul; omega)).u1)) := by
      rcases hhub_ok with hu1 | h2e
      · exact Or.inl (by clear * - hu1; omega)
      · exact Or.inr ⟨by clear * - h2e; omega, Or.inl (by clear * - h2e; omega)⟩
    rw [← hcums]; exact s5_F3A_dmge3_close_alloc (d := d) (Dm := 3) (d_00 := d00') (d_start := ds') (d_end := de') (eb0 := eb0') (ec0 := ec0')
        hM3 hp2 hpq hq3 hqt hMt1 hMpq (by clear * - hb1; omega) (by clear * - hc1; omega) le_rfl
        bf c_use hbfl hcul hbf_all (fun it hit => hcf_all it (hcu_mem it hit)) hbf_op1
        (fun it hit => hcf_ops it (hcu_mem it hit))
        (fun z hz h2 => by exfalso; have := hbf3 z hz; clear * - this h2; omega)
        (by have hb0_0 := hbf_cl _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega))
            have hcu0 := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem (l := c_use) (n := 0) (by clear * - hM3 hcul; omega)))
            dsimp only [s5ItemsU1, S5Item.u1] at hcu0 ⊢; clear * - hb1 hc1 hb0_0 hcu0; omega)
        (by rw [hcu_df_eq]; clear * - hb1 hc1 hcf_Dc_ge; omega)
        (by rw [hcu_df_eq]; clear * - hcf_Dc_ge; omega)
        hO_dom hC_tight (Or.inl hbf_le)
        (by rw [hbf_df0]; clear * - hsrb; omega)
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0_5; omega)
        js' je' di' ebi' eci' hdi'l hebi'l heci'l hDm_hub
        hd_tot' hb0_eq' hc0_eq' hpt' heb_tot' hec_tot' hjs_ne' (fun _ => hxor')
        (by rw [hcu_df_eq]; exact hsum_f) hcost (by rw [hcu_ds_eq]; exact hd)
  by_cases hok0 : 1 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).u1 ∨ 2 ≤ eb0 + ec0
  · exact hclose_pos d00 ds de eb0 ec0 js je di ebi eci hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne (hxor hhub_pos) hok0
  · have hu1_0 : (c_use[0]'(by clear * - hM3 hcul; omega)).u1 = 0 := by clear * - hok0; omega
    have he_le1 : eb0 + ec0 ≤ 1 := by clear * - hok0; omega
    have hc0_4 : 4 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg := by
      rcases hcu_tight with ⟨_, h4⟩ | hdeg
      · have hsp := s5Item_dF_eq_u1_add_O (c_use[0]'(by clear * - hM3 hcul; omega))
          (fun op hop => (hcf_ops _ (hcu_mem _ (List.getElem_mem _)) op hop).1)
        exact hcf_O_ge4 _ (hcu_mem _ (List.getElem_mem _)) (by clear * - h4 hu1_0 hsp; omega)
      · rcases hcf_O_ex with ⟨y, hyin, hy3⟩
        have hy4 := hcf_O_ge4 y hyin (by clear * - hy3; omega)
        have hy_cu : y ∈ c_use := Multiset.mem_coe.mp (by rw [hcums]; exact Multiset.mem_coe.mpr hyin)
        exact le_trans hy4 (hdeg y hy_cu)
    have hclose_eb1 : ∀ (d00' ds' de' eb0' ec0' : ℕ) (js' je' : Fin (M - 1)) (di' ebi' eci' : List ℕ)
        (hdi'l : di'.length = M - 1) (hebi'l : ebi'.length = M - 1) (heci'l : eci'.length = M - 1),
        d00' + ds' + de' + di'.sum = sr →
        3 + d00' + ds' + eb0' = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
        3 + d00' + de' + ec0' = (c_use[0]'(by clear * - hM3 hcul; omega)).deg →
        (∀ i (hi : i < M - 1),
          2 + di'[i]'(by clear * - hi hdi'l; omega) + (if i = je'.val then de' else 0) + ebi'[i]'(by clear * - hi hebi'l; omega) =
            (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
          2 + di'[i]'(by clear * - hi hdi'l; omega) + (if i = js'.val then ds' else 0) + eci'[i]'(by clear * - hi heci'l; omega) =
            (c_use[i + 1]'(by clear * - hi hcul; omega)).deg) →
        eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
        (0 < ds' → 0 < de' → js' ≠ je') →
        (∀ i (hi : i < M - 1), ebi'[i]'(by clear * - hi hebi'l; omega) = 0 ∨ eci'[i]'(by clear * - hi heci'l; omega) = 0) →
        1 ≤ eb0' + ec0' →
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
      intro d00' ds' de' eb0' ec0' js' je' di' ebi' eci' hdi'l hebi'l heci'l
        hd_tot' hb0_eq' hc0_eq' hpt' heb_tot' hec_tot' hjs_ne' hxor' h1e
      by_cases h2e : 2 ≤ eb0' + ec0'
      · exact hclose_pos d00' ds' de' eb0' ec0' js' je' di' ebi' eci' hdi'l hebi'l heci'l
          hd_tot' hb0_eq' hc0_eq' hpt' heb_tot' hec_tot' hjs_ne' hxor' (Or.inr h2e)
      · have hebi_pos : 0 < ebi'.sum := by clear * - heb_tot' hc1 h2e; omega
        have heci_pos : 0 < eci'.sum := by clear * - hec_tot' hb1 h2e; omega
        have hex1 : ∃ u1 : Fin (M - 1), 1 ≤ ebi'[u1.val]'(by clear * - u1 hebi'l; omega) := by
          by_contra hno; push Not at hno
          have h0 : ebi'.sum = 0 := List.sum_eq_zero_iff.mpr (fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩; have := hno ⟨i, by clear * - hi hebi'l; omega⟩; dsimp only at this; clear * - this; omega)
          clear * - h0 hebi_pos; omega
        have hex2 : ∃ u2 : Fin (M - 1), 1 ≤ eci'[u2.val]'(by clear * - u2 heci'l; omega) := by
          by_contra hno; push Not at hno
          have h0 : eci'.sum = 0 := List.sum_eq_zero_iff.mpr (fun x hx => by
            rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩; have := hno ⟨i, by clear * - hi heci'l; omega⟩; dsimp only at this; clear * - this; omega)
          clear * - h0 heci_pos; omega
        rcases hex1 with ⟨u1, hu1⟩; rcases hex2 with ⟨u2, hu2⟩
        have hne12 : u1 ≠ u2 := fun heq => by
          subst heq; rcases hxor' u1.val u1.isLt with h0 | h0 <;> (clear * - h0 hu1 hu2; omega)
        have hcost : ∀ u : Fin (M - 1), 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF) +
            (ebi'[u.val]'(by clear * - u hebi'l; omega) + eci'[u.val]'(by clear * - u heci'l; omega)) ≤ (t - M) + q - 1 := fun u => by
          have hbfu0 := hbf_cl _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
          have hdu := hcu_dom u; have hpu := hcu_pair_sum u
          have hbu_le := hbf_le _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
          have hcu_le := hcf_le _ (hcu_mem _ (List.getElem_mem (l := c_use) (n := u.val + 1) (by clear * - u hcul; omega)))
          have hpu_eq := hpt' u.val u.isLt
          have h3tq : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * s5ItemsDF c_use + 2 * b₁ + 2 * c₁ := by
            rw [hcu_df_eq]; clear * - hpq hqt hM3 hsum_f hbf_df0; omega
          have h3Cu : 3 * (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ 2 * s5ItemsDF c_use + 3 := by
            clear * - hdu hpu; omega
          rcases hxor' u.val u.isLt with he0 | hc0
          · rcases hbox_bc with ⟨_, hc6⟩ | ⟨_, _, h12, _⟩
            · clear * - hbfu0 h3Cu he0 hpu_eq hcu_le hc6 h3tq hM3 hb1 hc1; omega
            · rcases hcu_bd u with hcu8 | ⟨hcu9, h13⟩
              · clear * - hbfu0 h3Cu he0 hpu_eq hcu8 h12 h3tq hM3; omega
              · clear * - hbfu0 h3Cu he0 hpu_eq hcu9 h13 h3tq hM3; omega
          · rcases hbox_bc with ⟨hb6, _⟩ | ⟨hb8 | hb5, _, h12, _⟩
            · clear * - hbfu0 h3Cu hc0 hpu_eq hbu_le hb6 h3tq hM3 hb1 hc1; omega
            · clear * - hbfu0 h3Cu hc0 hpu_eq hbu_le hb8 h12 h3tq hM3; omega
            · have h5u := hbu_ge5_bd hb5 u; clear * - hbfu0 h3Cu hc0 hpu_eq h5u h12 h3tq hM3; omega
        rw [← hcums]; exact s5_F3A_dmge3_close_alloc (d := d) (Dm := 3) (d_00 := d00') (d_start := ds') (d_end := de') (eb0 := eb0') (ec0 := ec0')
            hM3 hp2 hpq hq3 hqt hMt1 hMpq (by clear * - hb1; omega) (by clear * - hc1; omega) le_rfl
            bf c_use hbfl hcul hbf_all (fun it hit => hcf_all it (hcu_mem it hit)) hbf_op1
            (fun it hit => hcf_ops it (hcu_mem it hit))
            (fun z hz h2 => by exfalso; have := hbf3 z hz; clear * - this h2; omega)
            (by have hb0_0 := hbf_cl _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega))
                have hcu0 := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem (l := c_use) (n := 0) (by clear * - hM3 hcul; omega)))
                dsimp only [s5ItemsU1, S5Item.u1] at hcu0 ⊢; clear * - hb1 hc1 hb0_0 hcu0; omega)
            (by rw [hcu_df_eq]; clear * - hb1 hc1 hcf_Dc_ge; omega)
            (by rw [hcu_df_eq]; clear * - hcf_Dc_ge; omega)
            hO_dom hC_tight (Or.inl hbf_le)
            (by rw [hbf_df0]; clear * - hsrb; omega)
            (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0_5; omega)
            js' je' di' ebi' eci' hdi'l hebi'l heci'l
            (Or.inr ⟨by clear * - h1e; omega, Or.inr ⟨u1, u2, hne12, by clear * - hu1; omega, by clear * - hu2; omega⟩⟩)
            hd_tot' hb0_eq' hc0_eq' hpt' heb_tot' hec_tot' hjs_ne' (fun _ => hxor')
            (by rw [hcu_df_eq]; exact hsum_f) hcost (by rw [hcu_ds_eq]; exact hd)
    by_cases he_eq1 : 1 ≤ eb0 + ec0
    · exact hclose_eb1 d00 ds de eb0 ec0 js je di ebi eci hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne (hxor hhub_pos) he_eq1
    · have heb0_0 : eb0 = 0 := by clear * - he_eq1; omega
      have hec0_0 : ec0 = 0 := by clear * - he_eq1; omega
      have hd00_pos : 1 ≤ d00 := by clear * - hc0_eq hc0_4 hde0 hec0_0; omega
      have hebi_pos : 0 < ebi.sum := by clear * - heb_tot hc1 heb0_0; omega
      have hex_eb : ∃ je' : Fin (M - 1), 1 ≤ ebi[je'.val]'(by clear * - je' hebl; omega) := by
        by_contra hno; push Not at hno
        have h0 : ebi.sum = 0 := List.sum_eq_zero_iff.mpr (fun x hx => by
          rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩; have := hno ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
        clear * - h0 hebi_pos; omega
      rcases hex_eb with ⟨je', hje'_pos⟩
      by_cases hhit_js : 0 < ds ∧ je' = js
      · -- Trade from d_start to d_int[js] via s5_alloc_trade_ds_to_dint!
        have hjs_pos : 1 ≤ ebi[js.val]'(hebl.symm ▸ js.isLt) := by simpa [hhit_js.2] using hje'_pos
        have htr := s5_alloc_trade_ds_to_dint bf c_use hM3 hbfl hcul js je di ebi eci hdil hebl hecl
          hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hxor
        rcases htr with ⟨hdi'l, hebi'l, hdt', hb0', hpt', hebt', hne', hxor', _⟩
        have hδ_pos : 1 ≤ min ds (ebi[js.val]'(hebl.symm ▸ js.isLt)) := by clear * - hhit_js hjs_pos; omega
        exact hclose_eb1 d00 (ds - min ds (ebi[js.val]'(hebl.symm ▸ js.isLt))) de
          (eb0 + min ds (ebi[js.val]'(hebl.symm ▸ js.isLt))) ec0 js je _ _ eci hdi'l hebi'l hecl
          hdt' hb0' hc0_eq hpt' hebt' hec_tot hne' (hxor' (by clear * - hd00_pos; omega)) (by clear * - hδ_pos; omega)
      · -- Trade from d00 to d_end at je' via s5_alloc_trade_d00_to_dend!
        have htr := s5_alloc_trade_d00_to_dend bf c_use hM3 hbfl hcul js je di ebi eci hdil hebl hecl
          hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hxor je'
          (fun h => by exfalso; clear * - h hde0; omega)
          (fun hds heq => hhit_js ⟨hds, heq.symm⟩)
        rcases htr with ⟨hebi'l, hdt', hb0', hc0', hpt', hebt', hne', hxor', _⟩
        have hδ_pos : 1 ≤ min d00 (ebi[je'.val]'(by clear * - je' hebl; omega)) := by clear * - hd00_pos hje'_pos; omega
        exact hclose_eb1 (d00 - min d00 (ebi[je'.val]'(by clear * - je' hebl; omega))) ds
          (de + min d00 (ebi[je'.val]'(by clear * - je' hebl; omega)))
          (eb0 + min d00 (ebi[je'.val]'(by clear * - je' hebl; omega))) ec0 js je' di _ eci hdil hebi'l hecl
          hdt' hb0' hc0' hpt' hebt' hec_tot hne' (hxor' (by clear * - hδ_pos; omega)) (by clear * - hδ_pos; omega)



omit [Fact H1] in
private lemma s5_fam3_dm3_cleanB_close_alloc {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hbf_cl : ∀ it ∈ bf, it.dF = 0)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 3)
    (hcf_O_ex : ∃ y ∈ cf, 3 ≤ s5ItemO y)
    (hcf_O_ge4 : ∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg)
    (hbox_bc : ((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 6 ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 6) ∨
      (((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 9 ∧
        12 ≤ b₁ + c₁ ∧
        (13 ≤ b₁ + c₁ ∨
          ((∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 8) ∧
            (∀ u : Fin (M - 1), (cf[0]'(s5_lt0_len hcfl hM3)).deg = 9 →
              (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)))))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (hbf_df0 : s5ItemsDF bf = 0)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_Dc_ge : s5ItemsU1 cf + 3 ≤ s5ItemsDF cf)
    (hbf_le : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hcf_le : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (c_use : List S5Item) (hcul : c_use.length = M)
    (hcums : (c_use : Multiset S5Item) = (cf : Multiset S5Item))
    (hcu_bd : ∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).deg ≤ 8 ∨
      ((c_use[u.val + 1]'(by clear * - u hcul; omega)).deg ≤ 9 ∧ 13 ≤ b₁ + c₁))
    (hcu_dom : ∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF + 2)
    (hcu_tight : (∀ u : Fin (M - 1), (c_use[u.val + 1]'(by clear * - u hcul; omega)).dF ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF) ∧
      3 ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).dF ∨ (∀ it ∈ c_use, it.deg ≤ (c_use[0]'(by clear * - hM3 hcul; omega)).deg))
    (d00 ds de eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hd_tot : d00 + ds + de + di.sum = sr)
    (hb0_eq : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0_eq : 3 + d00 + de + ec0 = (c_use[0]'(by clear * - hM3 hcul; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (c_use[i + 1]'(by clear * - hi hcul; omega)).deg)
    (heb_tot : eb0 + ebi.sum = c₁) (hec_tot : ec0 + eci.sum = b₁)
    (hjs_ne : 0 < ds → 0 < de → js ≠ je)
    (hde0 : de = 0)
    (hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  by_cases hhub0 : d00 + ds + de = 0
  · exact s5_fam3_dm3_cleanB_close_alloc_hub0 hM3 hp2 hpq hq3 hqt hb1 hc1 hMt1 hMpq bf cf hbfl hcfl
      hbf_all hcf_all hbf3 hcf3 hbf0_5 hbf_cl hcf_ops hcf_O_ex hcf_O_ge4 hbox_bc hs1 hs2 hsum_f hsrc hsrb hd
      hbf_df0 hbf_op1 hcf_Dc_ge hbf_le hcf_le c_use hcul hcums hcu_bd hcu_dom hcu_tight
      d00 ds de eb0 ec0 js je di ebi eci hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hde0 hxor hhub0
  · exact s5_fam3_dm3_cleanB_close_alloc_pos hM3 hp2 hpq hq3 hqt hb1 hc1 hMt1 hMpq bf cf hbfl hcfl
      hbf_all hcf_all hbf3 hcf3 hbf0_5 hbf_cl hcf_ops hcf_O_ex hcf_O_ge4 hbox_bc hs1 hs2 hsum_f hsrc hsrb hd
      hbf_df0 hbf_op1 hcf_Dc_ge hbf_le hcf_le c_use hcul hcums hcu_bd hcu_dom hcu_tight
      d00 ds de eb0 ec0 js je di ebi eci hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hde0 hxor hhub0



set_option maxHeartbeats 400000 in
omit [Fact H1] in
private lemma s5_fam3_dm3_cleanB_close {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hbf_cl : ∀ it ∈ bf, it.dF = 0)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 3)
    (hcf_O_ex : ∃ y ∈ cf, 3 ≤ s5ItemO y)
    (hcf_O_ge4 : ∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg)
    (hbox_bc : ((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 6 ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 6) ∨
      (((bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧ (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 9 ∧
        12 ≤ b₁ + c₁ ∧
        (13 ≤ b₁ + c₁ ∨
          ((∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 8) ∧
            (∀ u : Fin (M - 1), (cf[0]'(s5_lt0_len hcfl hM3)).deg = 9 →
              (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)))))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hsr : sr ≤ s5DcapAll bf cf)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  swap
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow (by clear * - hb1; omega)
      (by clear * - hc1; omega) bf cf hbfl hcfl hbflex hcflex hbf_all (by clear * - hbf0_5; omega)
      hcf_all (hcf3 _ (List.getElem_mem _)) (fun _ ⟨hb3, _⟩ => by clear * - hb3 hbf0_5; omega)
      hs1 hs2 hsum_f hsrc hsrb (Or.inl hsr) hd
  rcases hlow with ⟨hMt1, hMpq⟩
  have hbpw := hbflex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hcflex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hbf_df0 : s5ItemsDF bf = 0 := by
    dsimp only [s5ItemsDF]; rw [List.sum_eq_zero_iff]; intro x hx
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact hbf_cl it hit
  have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    have h0 := hbf_cl it hit
    have hv_aux : ∀ ops, s5OpsValid true ops → ∀ q ∈ ops, 1 ≤ s5OpDF q := by
      intro ops hv; induction ops with
      | nil => intro q hq; simp at hq
      | cons a rest ih =>
        intro q hq; rcases List.mem_cons.mp hq with rfl | hr
        · cases q with
          | partC y k => dsimp only [s5OpsValid, s5OpValid, s5OpDF] at hv ⊢; clear * - hv; omega
          | loop12 ws => dsimp only [s5OpDF]; clear * -; omega
          | pairW x y ws cs => dsimp only [s5OpDF]; clear * -; omega
          | attachW x ws => dsimp only [s5OpDF]; clear * -; omega
          | attachC y cs => dsimp only [s5OpDF]; clear * -; omega
          | pairC x y ws cs => dsimp only [s5OpDF]; clear * -; omega
          | b2c1 ws => dsimp only [s5OpDF]; clear * -; omega
        · exact ih hv.2.2 q hr
    have h1 := hv_aux it.ops (hbf_all it hit).2 op hop
    have hle_aux : ∀ ops, ∀ q ∈ ops, s5OpDF q ≤ s5OpsDF ops := by
      intro ops; induction ops with
      | nil => intro q hq; simp at hq
      | cons a rest ih =>
        intro q hq; rcases List.mem_cons.mp hq with rfl | hr
        · dsimp only [s5OpsDF]; clear * -; omega
        · have := ih q hr; dsimp only [s5OpsDF]; clear * - this; omega
    have hle : s5OpDF op ≤ it.dF := hle_aux it.ops op hop
    clear * - h0 h1 hle; omega
  have hcf_Dc_ge : s5ItemsU1 cf + 3 ≤ s5ItemsDF cf :=
    s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hcf_ops it hit op hop).1) hcf_O_ex
  have hcf0_ge4 : 4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := by
    rcases hcf_O_ex with ⟨y, hyin, hy3⟩
    have hy4 := hcf_O_ge4 y hyin (by clear * - hy3; omega)
    rcases List.getElem_of_mem hyin with ⟨i, hi, rfl⟩
    have hle : (cf[i]'hi).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := by
      cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
    clear * - hle hy4; omega
  have hbf_le : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  have hcf_le : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  -- Dispatch: if ∀ u, cf[u+1].dF ≤ cf[0].dF + 2 use straight-diagonal on `(bf, cf)`;
  -- otherwise pick `u_max` maximizing `cf[u+1].dF` and build the `c_sw` allocation with `de = 0`.
  by_cases hdom2 : ∀ u : Fin (M - 1), (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + 2
  · let caps := List.ofFn (fun i : Fin (M - 1) =>
      min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2))
    have hcaps_sum : s5DcapAll bf cf = min ((bf[0]'(s5_lt0_len hbfl hM3)).deg - 3) ((cf[0]'(s5_lt0_len hcfl hM3)).deg - 3) + caps.sum := by
      have hhd_b : bf.headD ⟨3, []⟩ = bf[0]'(s5_lt0_len hbfl hM3) := by clear * - hbfl hM3; cases bf with | nil => simp at hbfl; omega | cons _ _ => rfl
      have hhd_c : cf.headD ⟨3, []⟩ = cf[0]'(s5_lt0_len hcfl hM3) := by clear * - hcfl hM3; cases cf with | nil => simp at hcfl; omega | cons _ _ => rfl
      simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt, caps]; congr 2
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [List.getElem_tail]
    let sr_int := min sr caps.sum
    rcases list_cap_alloc caps sr_int (Nat.min_le_right _ _) with ⟨di, hdil, hd_le, hd_sum⟩
    have hdil' : di.length = M - 1 := by simp [caps] at hdil; exact hdil
    let d00 := sr - sr_int
    let eb0 := (bf[0]'(s5_lt0_len hbfl hM3)).deg - 3 - d00
    let ec0 := (cf[0]'(s5_lt0_len hcfl hM3)).deg - 3 - d00
    let ebi := List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2 - di[i.val]'(hdil'.symm ▸ i.isLt))
    let eci := List.ofFn (fun i : Fin (M - 1) => (cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2 - di[i.val]'(hdil'.symm ▸ i.isLt))
    have hpt : ∀ i (hi : i < M - 1),
        2 + di[i]'(hdil'.symm ▸ hi) + (if i = 0 then 0 else 0) + ebi[i]'(by simp [ebi]; exact hi) =
          (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di[i]'(hdil'.symm ▸ hi) + (if i = 0 then 0 else 0) + eci[i]'(by simp [eci]; exact hi) =
          (cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg := fun i hi => by
      have hdi := hd_le i (by simp [caps]; exact hi); simp only [caps, List.getElem_ofFn] at hdi
      have hb_i := hbf3 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
      have hc_i := hcf3 _ (List.getElem_mem (l := cf) (n := i + 1) (by clear * - hi hcfl; omega))
      simp only [ebi, eci, List.getElem_ofFn, ite_self, add_zero]; constructor <;> (clear * - hdi hb_i hc_i; omega)
    have hb0e : 3 + d00 + 0 + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
      dsimp only [eb0, d00, sr_int]; clear * - hsr hcaps_sum hbf0_5; omega
    have hc0e : 3 + d00 + 0 + ec0 = (cf[0]'(s5_lt0_len hcfl hM3)).deg := by
      dsimp only [ec0, d00, sr_int]; clear * - hsr hcaps_sum hcf0_ge4; omega
    have hebt : eb0 + ebi.sum = c₁ := by
      have ht := s5_sum_tail_deg_eq (M - 1) bf.tail di ebi 0 0 (by simp [hbfl]) hdil' (by simp [ebi]) (by clear * - hM3; omega)
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
      have hsp : (bf.map S5Item.deg).sum = (bf[0]'(s5_lt0_len hbfl hM3)).deg + (bf.tail.map S5Item.deg).sum := by
        clear * - hbfl hM3; cases bf with | nil => simp at hbfl; omega | cons _ _ => simp
      dsimp only [d00, sr_int] at hb0e ⊢; clear * - ht hsp hb0e hd_sum hs1 hM3; omega
    have hect : ec0 + eci.sum = b₁ := by
      have ht := s5_sum_tail_deg_eq (M - 1) cf.tail di eci 0 0 (by simp [hcfl]) hdil' (by simp [eci]) (by clear * - hM3; omega)
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
      have hsp : (cf.map S5Item.deg).sum = (cf[0]'(s5_lt0_len hcfl hM3)).deg + (cf.tail.map S5Item.deg).sum := by
        clear * - hcfl hM3; cases cf with | nil => simp at hcfl; omega | cons _ _ => simp
      dsimp only [d00, sr_int] at hc0e ⊢; clear * - ht hsp hc0e hd_sum hs1 hs2 hM3; omega
    exact s5_fam3_dm3_cleanB_close_alloc hM3 hp2 hpq hq3 hqt hb1 hc1 hMt1 hMpq bf cf hbfl hcfl hbf_all hcf_all hbf3 hcf3 hbf0_5 hbf_cl hcf_ops hcf_O_ex hcf_O_ge4 hbox_bc hs1 hs2 hsum_f hsrc hsrb hd hbf_df0 hbf_op1 hcf_Dc_ge hbf_le hcf_le cf hcfl rfl
      (fun u => by rcases hbox_bc with ⟨_, hc6⟩ | ⟨_, hc9, _, h13 | ⟨hc18, _⟩⟩
                   · left; have := hcf_le _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hc6; omega
                   · right; have := hcf_le _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); exact ⟨by clear * - this hc9; omega, h13⟩
                   · left; exact hc18 (u.val + 1) (by clear * - u; omega) (by omega))
      hdom2 (Or.inr hcf_le) d00 0 0 eb0 ec0
      ⟨0, by clear * - hM3; omega⟩ ⟨0, by clear * - hM3; omega⟩ di ebi eci hdil' (by simp [ebi]) (by simp [eci])
      (by dsimp only [d00, sr_int]; clear * - hd_sum; omega) hb0e hc0e hpt hebt hect (fun h => by omega) rfl
      (fun hpos i hi => by
        have hfull : di.sum = caps.sum := by dsimp only [d00, sr_int] at hpos; clear * - hpos hd_sum; omega
        have hdi_eq : di[i]'(hdil'.symm ▸ hi) = caps[i]'(by simp [caps]; exact hi) := by
          by_contra hne
          have hlt := Nat.lt_of_le_of_ne (hd_le i (by simp [caps]; exact hi)) hne
          have hsum_lt : di.sum < caps.sum := by
            have h1 : di = List.ofFn (fun k : Fin (M - 1) => di[k.val]'(hdil'.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hdil']); intro j hj _; simp
            have h2 : caps = List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(by simp [caps])) := by
              apply List.ext_getElem (by simp [caps]); intro j hj _; simp
            rw [h1, h2, List.sum_ofFn, List.sum_ofFn]
            exact Finset.sum_lt_sum (fun k _ => hd_le k.val (by simp [caps])) ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
          clear * - hfull hsum_lt; omega
        simp only [caps, List.getElem_ofFn] at hdi_eq; simp only [ebi, eci, List.getElem_ofFn]; clear * - hdi_eq; omega)
  · push Not at hdom2
    rcases Finset.exists_max_image (Finset.univ : Finset (Fin (M - 1)))
        (fun u : Fin (M - 1) => (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF)
        ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_univ _⟩ with ⟨u, _, hu_max⟩
    rcases hdom2 with ⟨u0, hu0_gt⟩
    have hu_gt : (cf[0]'(s5_lt0_len hcfl hM3)).dF + 2 < (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF := by
      have := hu_max u0 (Finset.mem_univ _); clear * - this hu0_gt; omega
    obtain ⟨c_sw, hcsw_def⟩ : ∃ l, l = cf.swap 0 (u.val + 1) := ⟨_, rfl⟩
    have hcsw_l : c_sw.length = M := by rw [hcsw_def, List.length_swap, hcfl]
    have hcsw_ms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) := by rw [hcsw_def]; exact Multiset.coe_eq_coe.mpr (List.swap_perm cf 0 (u.val + 1))
    have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt) := by
      subst hcsw_def; rw [List.getElem_swap_left (by rw [List.length_swap]; clear * - hM3 hcfl; omega), dif_pos (by clear * - u hcfl; omega)]
    have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = cf[0]'(s5_lt0_len hcfl hM3) := by
      subst hcsw_def; rw [List.getElem_swap_right (by rw [List.length_swap]; clear * - u hcfl; omega), dif_pos (by clear * - hM3 hcfl; omega)]
    have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 →
        c_sw[i]'(by clear * - hi hcsw_l; omega) = cf[i]'(by clear * - hi hcfl; omega) := fun i hi h0 hu => by
      subst hcsw_def; exact List.getElem_swap_of_ne h0 hu (by rw [List.length_swap, hcfl]; clear * - hi; omega)
    have hcsw_sum : (c_sw.map S5Item.deg).sum = (cf.map S5Item.deg).sum := by
      simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw_ms
    have hcsw_dom : ∀ k : Fin (M - 1), (c_sw[k.val + 1]'(by clear * - k hcsw_l; omega)).dF ≤
        (c_sw[0]'(by clear * - hM3 hcsw_l; omega)).dF := fun k => by
      rw [hcsw_0]
      by_cases hku : k.val = u.val
      · simp only [hku, hcsw_u]; clear * - hu_gt; omega
      · rw [hcsw_o (k.val + 1) (by clear * - k; omega) (by omega) (by clear * - hku; omega)]
        exact hu_max k (Finset.mem_univ _)
    -- Build the sr ≤ s5DcapAll flow allocation on `(bf, c_sw)` with explicit `de = 0`.
    let A := (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg - 3
    let B := (bf[0]'(s5_lt0_len hbfl hM3)).deg - 3
    let C := (cf[0]'(s5_lt0_len hcfl hM3)).deg - 2
    let D := (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2
    let x1 := min A B; let x3 := min C D; let x2 := min (B - x1) (C - x3)
    have hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := hcf3 _ (List.getElem_mem _)
    have hbu3 : 3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg := hbf3 _ (List.getElem_mem _)
    have hbu_le : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg :=
      hbf_le _ (List.getElem_mem _)
    have hcu_le : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg :=
      hcf_le _ (List.getElem_mem _)
    have hflow : min ((bf[0]'(s5_lt0_len hbfl hM3)).deg - 3) ((cf[0]'(s5_lt0_len hcfl hM3)).deg - 3) +
        min ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2) ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg - 2) ≤ x1 + x2 + x3 := by
      dsimp only [x1, x2, x3, A, B, C, D]; clear * - hbf0_5 hcf0_ge4 hcu3 hbu3 hbu_le hcu_le; omega
    let caps := List.ofFn (fun i : Fin (M - 1) =>
      min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
    have hcaps_sum : sr ≤ caps.sum + x1 + x2 := by
      have hold : s5DcapAll bf cf = min ((bf[0]'(s5_lt0_len hbfl hM3)).deg - 3) ((cf[0]'(s5_lt0_len hcfl hM3)).deg - 3) +
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2))).sum := by
        have hhd_b : bf.headD ⟨3, []⟩ = bf[0]'(s5_lt0_len hbfl hM3) := by clear * - hbfl hM3; cases bf with | nil => simp at hbfl; omega | cons _ _ => rfl
        have hhd_c : cf.headD ⟨3, []⟩ = cf[0]'(s5_lt0_len hcfl hM3) := by clear * - hcfl hM3; cases cf with | nil => simp at hcfl; omega | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt]; congr 2
        apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [List.getElem_tail]
      have hdiff : caps.sum + min ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2) ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg - 2) =
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2))).sum + x3 := by
        dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hcongr : ∑ i ∈ Finset.univ.erase u, min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
            ∑ i ∈ Finset.univ.erase u, min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2) :=
          Finset.sum_congr rfl (fun i hi => by
            have hne : i.val ≠ u.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            rw [hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega)])
        rw [hcongr, hcsw_u]; dsimp only [x3, C, D]; clear * -; omega
      rw [hold] at hsr; clear * - hsr hflow hdiff; omega
    obtain ⟨sr_int, hsr_int_def⟩ : ∃ x, x = min sr caps.sum := ⟨_, rfl⟩
    rcases list_cap_alloc caps sr_int (by rw [hsr_int_def]; exact Nat.min_le_right _ _) with ⟨di, hdil, hd_le, hd_sum⟩
    have hdil' : di.length = M - 1 := by simp [caps] at hdil; exact hdil
    obtain ⟨rem, hrem_def⟩ : ∃ x, x = sr - sr_int := ⟨_, rfl⟩
    obtain ⟨ds, hds_def⟩ : ∃ x, x = min rem x2 := ⟨_, rfl⟩
    obtain ⟨d00, hd00_def⟩ : ∃ x, x = rem - ds := ⟨_, rfl⟩
    obtain ⟨eb0, heb0_def⟩ : ∃ x, x = B - d00 - ds := ⟨_, rfl⟩
    obtain ⟨ec0, hec0_def⟩ : ∃ x, x = A - d00 := ⟨_, rfl⟩
    let ebi := List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2 - di[i.val]'(hdil'.symm ▸ i.isLt))
    let eci := List.ofFn (fun i : Fin (M - 1) => (c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2 - di[i.val]'(hdil'.symm ▸ i.isLt) -
      (if i.val = u.val then ds else 0))
    have hpt : ∀ i (hi : i < M - 1),
        2 + di[i]'(hdil'.symm ▸ hi) + (if i = u.val then 0 else 0) + ebi[i]'(by simp [ebi]; exact hi) =
          (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di[i]'(hdil'.symm ▸ hi) + (if i = u.val then ds else 0) + eci[i]'(by simp [eci]; exact hi) =
          (c_sw[i + 1]'(by clear * - hi hcsw_l; omega)).deg := fun i hi => by
      have hdi := hd_le i (by simp [caps]; exact hi); simp only [caps, List.getElem_ofFn] at hdi
      have hb_i := hbf3 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
      have hc_i := hcf3 _ (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := c_sw) (n := i + 1) (by clear * - hi hcsw_l; omega))))
      simp only [ebi, eci, List.getElem_ofFn, ite_self, add_zero]; constructor
      · clear * - hdi hb_i; omega
      · by_cases hiu : i = u.val
        · subst hiu; simp only [↓reduceIte]; rw [hcsw_u] at hdi ⊢
          have hds_le : ds ≤ x2 := by rw [hds_def]; exact Nat.min_le_right _ _
          dsimp only [x2, x3, C, D] at hdi hds_le ⊢; clear * - hdi hds_le hcf0_ge4; omega
        · simp only [hiu, ↓reduceIte]; clear * - hdi hc_i; omega
    have hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
      have h1 : d00 + ds ≤ x1 + x2 := by rw [hd00_def, hds_def, hrem_def, hsr_int_def]; clear * - hcaps_sum; omega
      have h2 : x1 + x2 ≤ B := by dsimp only [x1, x2, B]; clear * -; omega
      rw [heb0_def]; dsimp only [B]; clear * - h1 h2 hbf0_5; omega
    have hc0e : 3 + d00 + 0 + ec0 = (c_sw[0]'(by clear * - hM3 hcsw_l; omega)).deg := by
      rw [hcsw_0]
      have h1 : d00 ≤ x1 := by rw [hd00_def, hds_def, hrem_def, hsr_int_def]; clear * - hcaps_sum; omega
      have h2 : x1 ≤ A := by dsimp only [x1, A]; clear * -; omega
      rw [hec0_def]; dsimp only [A]; clear * - h1 h2 hcu3; omega
    have hd_tot : d00 + ds + 0 + di.sum = sr := by
      rw [hsr_int_def] at hd_sum; rw [hd00_def, hds_def, hrem_def, hsr_int_def]; clear * - hd_sum; omega
    have hsp_list : ∀ (L : List S5Item) (hL : 0 < L.length), (L.map S5Item.deg).sum = (L[0]'hL).deg + (L.tail.map S5Item.deg).sum := by
      intro L hL; cases L with | nil => simp at hL | cons _ _ => simp
    have hebt : eb0 + ebi.sum = c₁ := by
      have ht := s5_sum_tail_deg_eq (M - 1) bf.tail di ebi 0 0 (by simp [hbfl]) hdil' (by simp [ebi]) (by clear * - hM3; omega)
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
      have hsp := hsp_list bf (by clear * - hbfl hM3; omega)
      clear * - ht hsp hb0e hd_tot hs1 hM3; omega
    have hect : ec0 + eci.sum = b₁ := by
      have ht := s5_sum_tail_deg_eq (M - 1) c_sw.tail di eci u.val ds (by simp [hcsw_l]) hdil' (by simp [eci]) u.isLt
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
      have hsp := hsp_list c_sw (by clear * - hcsw_l hM3; omega)
      clear * - ht hsp hc0e hd_tot hs1 hs2 hcsw_sum hM3; omega
    have h30 : 3 ≤ (c_sw[0]'(by clear * - hM3 hcsw_l; omega)).dF := by
      rw [hcsw_0]; clear * - hu_gt; omega
    have hcf0_bd : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 8 ∨
        ((cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 9 ∧ 13 ≤ b₁ + c₁) := by
      rcases hbox_bc with ⟨_, hc6⟩ | ⟨_, hc9, _, h13 | ⟨_, h9dom⟩⟩
      · exact Or.inl (by clear * - hc6; omega)
      · exact Or.inr ⟨hc9, h13⟩
      · left; by_contra hgt
        have h9 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = 9 := by clear * - hc9 hgt; omega
        have := h9dom u h9; clear * - this hu_gt; omega
    exact s5_fam3_dm3_cleanB_close_alloc hM3 hp2 hpq hq3 hqt hb1 hc1 hMt1 hMpq bf cf hbfl hcfl hbf_all hcf_all hbf3 hcf3 hbf0_5 hbf_cl hcf_ops hcf_O_ex hcf_O_ge4 hbox_bc hs1 hs2 hsum_f hsrc hsrb hd hbf_df0 hbf_op1 hcf_Dc_ge hbf_le hcf_le c_sw hcsw_l hcsw_ms
      (fun k => by
        have hle := hcf_le _ (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := c_sw) (n := k.val + 1) (by clear * - k hcsw_l; omega))))
        rcases hcf0_bd with h8 | ⟨h9, h13⟩
        · exact Or.inl (by clear * - hle h8; omega)
        · exact Or.inr ⟨by clear * - hle h9; omega, h13⟩)
      (fun k => by have h := hcsw_dom k; clear * - h; omega)
      (Or.inl ⟨hcsw_dom, h30⟩) d00 ds 0 eb0 ec0 u u di ebi eci hdil' (by simp [ebi]) (by simp [eci])
      hd_tot hb0e hc0e hpt hebt hect (fun _ h => by omega) rfl
      (fun hpos i hi => by
        have hfull : di.sum = caps.sum := by rw [hd00_def, hds_def, hrem_def, hsr_int_def] at hpos; rw [hsr_int_def] at hd_sum; clear * - hpos hd_sum; omega
        have hdi_eq : di[i]'(hdil'.symm ▸ hi) = caps[i]'(by simp [caps]; exact hi) := by
          by_contra hne
          have hlt := Nat.lt_of_le_of_ne (hd_le i (by simp [caps]; exact hi)) hne
          have hsum_lt : di.sum < caps.sum := by
            have h1 : di = List.ofFn (fun k : Fin (M - 1) => di[k.val]'(hdil'.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hdil']); intro j hj _; simp
            have h2 : caps = List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(by simp [caps])) := by
              apply List.ext_getElem (by simp [caps]); intro j hj _; simp
            rw [h1, h2, List.sum_ofFn, List.sum_ofFn]
            exact Finset.sum_lt_sum (fun k _ => hd_le k.val (by simp [caps])) ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
          clear * - hfull hsum_lt; omega
        simp only [caps, List.getElem_ofFn] at hdi_eq; simp only [ebi, eci, List.getElem_ofFn]; clear * - hdi_eq; omega)




end

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 := by
  intro hH1 hH2 n p q t sr b₁ c₁ Dm B C a O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hBC hc0 hlex hc2cl hbgap hcgap hDmO hcond hs1 hs2 hsumf hsrc hubb hstop
  have : Fact H1 := ⟨hH1⟩
  have : Fact H2 := ⟨hH2⟩
  let bf : List S5Item := List.ofFn (fun i : Fin (n + 3) => ⟨B i, List.replicate (a i) (S5Op.attachC 2 [])⟩)
  let cf : List S5Item := List.ofFn (fun i : Fin (n + 3) => ⟨C i, (O i).map dummyOpF⟩)
  have hbfl : bf.length = n + 3 := by simp only [bf, List.length_ofFn]
  have hcfl : cf.length = n + 3 := by simp only [cf, List.length_ofFn]
  have hbf_get : ∀ i (hi : i < n + 3), bf[i]'(by rw [hbfl]; exact hi) = ⟨B ⟨i, hi⟩, List.replicate (a ⟨i, hi⟩) (S5Op.attachC 2 [])⟩ := fun i hi => by
    simp only [bf, List.getElem_ofFn]
  have hcf_get : ∀ i (hi : i < n + 3), cf[i]'(by rw [hcfl]; exact hi) = ⟨C ⟨i, hi⟩, (O ⟨i, hi⟩).map dummyOpF⟩ := fun i hi => by
    simp only [cf, List.getElem_ofFn]
  have hbf_dF : ∀ i : Fin (n + 3), (bf[i.val]'(by rw [hbfl]; exact i.isLt)).dF = a i := fun i => by
    rw [hbf_get i.val i.isLt]; exact s5OpsDF_replicate_attachC2 (a i)
  have hcf_dF : ∀ i : Fin (n + 3), (cf[i.val]'(by rw [hcfl]; exact i.isLt)).dF = (O i).sum := fun i => by
    rw [hcf_get i.val i.isLt]; exact s5OpsDF_map_dummyOpF (O i) (fun x hx => (hBC i).2.2 x hx |>.1)
  have hcf_u1 : ∀ i : Fin (n + 3), (cf[i.val]'(by rw [hcfl]; exact i.isLt)).u1 = (O i).count 1 := fun i => by
    rw [hcf_get i.val i.isLt]; exact s5ItemU1_map_dummyOpF (O i) (fun x hx => (hBC i).2.2 x hx |>.1)
  have hcf_O : ∀ i : Fin (n + 3), s5ItemO (cf[i.val]'(by rw [hcfl]; exact i.isLt)) = ((O i).filter (2 ≤ ·)).sum := fun i => by
    rw [hcf_get i.val i.isLt]; exact s5ItemO_map_dummyOpF (O i) (fun x hx => (hBC i).2.2 x hx |>.1)
  have hbf_map_deg : (bf.map S5Item.deg).sum = ∑ i : Fin (n + 3), B i := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp only [List.length_map, hbfl, List.length_ofFn]); intro i hi _
    simp only [List.getElem_map, List.getElem_ofFn, bf]
  have hcf_map_deg : (cf.map S5Item.deg).sum = ∑ i : Fin (n + 3), C i := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp only [List.length_map, hcfl, List.length_ofFn]); intro i hi _
    simp only [List.getElem_map, List.getElem_ofFn, cf]
  have hbf_DF_sum : s5ItemsDF bf = ∑ i : Fin (n + 3), a i := by
    dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp only [List.length_map, hbfl, List.length_ofFn]); intro i hi _
    have hi' : i < n + 3 := by simp only [List.length_map, hbfl] at hi; exact hi
    simpa only [List.getElem_map, List.getElem_ofFn] using hbf_dF ⟨i, hi'⟩
  have hcf_DF_sum : s5ItemsDF cf = ∑ i : Fin (n + 3), (O i).sum := by
    dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp only [List.length_map, hcfl, List.length_ofFn]); intro i hi _
    have hi' : i < n + 3 := by simp only [List.length_map, hcfl] at hi; exact hi
    simpa only [List.getElem_map, List.getElem_ofFn] using hcf_dF ⟨i, hi'⟩
  have hcf_U1_sum : s5ItemsU1 cf = ∑ i : Fin (n + 3), (O i).count 1 := by
    dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp only [List.length_map, hcfl, List.length_ofFn]); intro i hi _
    have hi' : i < n + 3 := by simp only [List.length_map, hcfl] at hi; exact hi
    simpa only [List.getElem_map, List.getElem_ofFn] using hcf_u1 ⟨i, hi'⟩
  have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    rw [hbf_get i (hbfl ▸ hi)]; exact ⟨Nat.le_of_succ_le (hBC ⟨i, hbfl ▸ hi⟩).1, s5OpsValid_replicate_attachC2 _⟩
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    rw [hcf_get i (hcfl ▸ hi)]; exact ⟨(hBC ⟨i, hcfl ▸ hi⟩).2.1, s5OpsValid_map_dummyOpF (O ⟨i, hcfl ▸ hi⟩) (fun x hx => (hBC ⟨i, hcfl ▸ hi⟩).2.2 x hx |>.1)⟩
  have hbf3 : ∀ it ∈ bf, 3 ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; rw [hbf_get i (hbfl ▸ hi)]; exact (hBC ⟨i, hbfl ▸ hi⟩).1
  have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    rw [hbf_get i (hbfl ▸ hi)] at hop; simp only [List.mem_replicate] at hop; rw [hop.2]; rfl
  have hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    rw [hcf_get i (hcfl ▸ hi)] at hop
    rcases List.mem_map.mp hop with ⟨x, hx, rfl⟩
    have h1 := (hBC ⟨i, hcfl ▸ hi⟩).2.2 x hx; rw [s5OpDF_dummyOpF x h1.1]; exact h1
  have hbflex : List.Pairwise s5LexItems bf := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hi' : i < n + 3 := hbfl ▸ hi; have hj' : j < n + 3 := hbfl ▸ hj
    have h := (hlex ⟨i, hi'⟩ ⟨j, hj'⟩ hij).1
    dsimp only [s5LexItems]; rw [hbf_dF ⟨i, hi'⟩, hbf_dF ⟨j, hj'⟩, hbf_get i hi', hbf_get j hj']; exact h
  have hcflex : List.Pairwise s5LexItems cf := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    have hi' : i < n + 3 := hcfl ▸ hi; have hj' : j < n + 3 := hcfl ▸ hj
    have h := (hlex ⟨i, hi'⟩ ⟨j, hj'⟩ hij).2
    dsimp only [s5LexItems]; rw [hcf_dF ⟨i, hi'⟩, hcf_dF ⟨j, hj'⟩, hcf_get i hi', hcf_get j hj']; exact h
  have hdc_eq : s5DcapAll bf cf = (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by omega) hbfl hcfl (hbf3 _ (List.getElem_mem _)) (by rw [hcf_get 0 (by omega)]; exact hc0)
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp only [List.length_map, List.length_zip, hbfl, hcfl, min_self, List.length_ofFn]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, bf, cf]
    rw [h2] at h1; clear * - h1; omega
  have hcert : S5Dmge3Cert (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) p q t sr b₁ c₁ (bf : Multiset S5Item) (cf : Multiset S5Item) := by
    rcases hcond with ⟨hbc4, w, hwdf⟩ | ⟨hDm_eq3, hb4, hc4, hcf3_f, hbf_cl_f, hb5, hO4_f, ⟨hb8_f, hc8_f, h13_f⟩, hsr_le_f⟩
    · have hb_sum_ge : 3 * (n + 3) ≤ ∑ i : Fin (n + 3), B i := by
        have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hBC i).1)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h; clear * - h; omega
      have h2_df : 2 + ∑ i : Fin (n + 3), a i ≤ b₁ + c₁ := by clear * - hb_sum_ge hs1 hubb; omega
      have hw_le : a w ≤ ∑ i : Fin (n + 3), a i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
      have hDm_le : Dm ≤ b₁ + c₁ := by clear * - hwdf hw_le h2_df hDm3; omega
      have hDc_ge : s5ItemsU1 cf + Dm ≤ s5ItemsDF cf := by
        rcases hDmO with ⟨y, hyD⟩
        exact s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hcf_ops it hit op hop).1)
          ⟨cf[y.val]'(by rw [hcfl]; exact y.isLt), List.getElem_mem _, by rw [hcf_O y]; exact hyD⟩
      exact s5_F3A_terminal_Dmge3_bswap (by omega) hp2 hpq hq3 hqt hb1 hc1 hDm3
        bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all (hbf3 _ (List.getElem_mem _)) (by rw [hcf_get 0 (by omega)]; exact hc0)
        hbf_op1 hcf_ops
        (fun z hz h2 => by exfalso; have := hbf3 z hz; clear * - this h2; omega)
        (fun it hit _ hlt => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have hi' : i < n + 3 := hbfl ▸ hi
          rw [hbf_dF ⟨0, by omega⟩, hbf_dF ⟨i, hi'⟩] at hlt
          rw [hbf_get 0 (by omega), hbf_get i hi', hcf_get (n + 3 - 1) (by omega)]
          exact hbgap ⟨i, hi'⟩ hlt)
        (fun it hit _ hor => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have hi' : i < n + 3 := hcfl ▸ hi
          have hne : O ⟨i, hi'⟩ ≠ [] := fun h0 => by
            have hd0 : (cf[i]'hi).dF = 0 := by rw [hcf_dF ⟨i, hi'⟩, h0]; rfl
            rcases hor with h1 | ⟨_, h2⟩
            · clear * - hd0 h1; omega
            · clear * - hd0 h2; omega
          rw [hcf_get 0 (by omega), hcf_get i hi', hbf_get (n + 3 - 1) (by omega)]
          exact hcgap ⟨i, hi'⟩ hne)
        (Or.inr (Or.inl ⟨bf[w.val]'(by rw [hbfl]; exact w.isLt), List.getElem_mem _,
          Or.inr (Or.inr ⟨by rw [hbf_get w.val w.isLt]; exact (hBC w).1, by rw [hbf_dF w]; exact hwdf,
            Or.inr (Or.inr ⟨hbf3, by clear * - hbc4; omega⟩)⟩)⟩))
        ⟨by rw [hbf_DF_sum]; clear * - hDm_le hwdf hw_le hDm3; omega, fun ib hib ic hic => by
          have h1 : ib.dF ≤ s5ItemsDF bf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hib)
          have h2 : ic.u1 ≤ s5ItemsU1 cf := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hic)
          clear * - h1 h2 hDm_le; omega⟩
        (by rw [hbf_DF_sum] at *; clear * - hDm_le hwdf hw_le hDc_ge hDm3; omega)
        (by clear * - hDc_ge; omega)
        (fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have hi' : i < n + 3 := hcfl ▸ hi
          by_cases h3 : 3 ≤ C ⟨i, hi'⟩
          · exact Or.inl ⟨cf[i]'hi, List.getElem_mem _, by rw [hcf_get i hi']; exact h3, Nat.le_add_right _ _⟩
          · have h2 : C ⟨i, hi'⟩ = 2 := by have := (hBC ⟨i, hi'⟩).2.1; clear * - this h3; omega
            have h0 := hc2cl ⟨i, hi'⟩ h2
            exact Or.inl ⟨cf[0]'(by rw [hcfl]; omega), List.getElem_mem _, by rw [hcf_get 0 (by omega)]; exact hc0, by rw [hcf_dF ⟨i, hi'⟩, h0]; simp⟩)
        (fun z hz h2 => by
          rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
          have hi' : i < n + 3 := hcfl ▸ hi
          have h0 := hc2cl ⟨i, hi'⟩ (by rw [hcf_get i hi'] at h2; exact h2)
          exact Or.inl (by rw [hcf_dF ⟨i, hi'⟩, h0]; simp))
        (by rw [hbf_map_deg]; exact hs1) (by rw [hbf_map_deg, hcf_map_deg]; exact hs2)
        (by rw [hbf_DF_sum, hcf_DF_sum]; exact hsumf)
        hsrc (by clear * - hubb; omega) (by rw [hbf_DF_sum]; exact hubb)
        (fun ⟨_, _, _, hb1', hc1'⟩ => by clear * - hb1' hc1' hbc4; omega)
        (by rw [hdc_eq]; exact hstop) rfl
    · subst hDm_eq3
      exact s5_fam3_dm3_cleanB_close (by omega) hp2 hpq hq3 hqt hb4 hc4 bf cf hbfl hcfl hbflex hcflex
        hbf_all hcf_all hbf3
        (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; rw [hcf_get i (hcfl ▸ hi)]; exact hcf3_f ⟨i, hcfl ▸ hi⟩)
        (by rw [hbf_get 0 (by omega)]; exact hb5)
        (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; rw [hbf_dF ⟨i, hbfl ▸ hi⟩]; exact hbf_cl_f ⟨i, hbfl ▸ hi⟩)
        hcf_ops
        (by rcases hDmO with ⟨y, hyD⟩; exact ⟨cf[y.val]'(by rw [hcfl]; exact y.isLt), List.getElem_mem _, by rw [hcf_O y]; exact hyD⟩)
        (fun it hit hvp => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          rw [hcf_O ⟨i, hcfl ▸ hi⟩] at hvp; rw [hcf_get i (hcfl ▸ hi)]; exact hO4_f ⟨i, hcfl ▸ hi⟩ hvp)
        (Or.inr ⟨by
          rcases hb8_f with h8 | h5
          · exact Or.inl (by rw [hbf_get 0 (by omega)]; exact h8)
          · exact Or.inr (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; rw [hbf_get i (hbfl ▸ hi)]; exact h5 ⟨i, hbfl ▸ hi⟩),
          by rw [hcf_get 0 (by omega)]; exact Nat.le_trans hc8_f (by decide : 8 ≤ 9), by clear * - h13_f; omega, Or.inl h13_f⟩)
        (by rw [hbf_map_deg]; exact hs1) (by rw [hbf_map_deg, hcf_map_deg]; exact hs2)
        (by rw [hbf_DF_sum, hcf_DF_sum]; exact hsumf) hsrc (by clear * - hubb; omega)
        (by rw [hdc_eq]; exact hsr_le_f) rfl
  rcases hcert n bf cf hbfl hcfl rfl rfl ⟨hMt1, hMpq⟩ hbf_op1 with
    ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T, hQT, hd0, hje, hsr', hgb, hgc, hb0', hc0', hpt', hm', hK0, hK1, hK2, hW⟩
  refine ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T, ?_, hd0, hje, hsr', hgb, hgc,
    by rw [hbf_get (π 0).val (π 0).isLt] at hb0'; exact hb0',
    by rw [hcf_get (σ 0).val (σ 0).isLt] at hc0'; exact hc0', ?_, hm', hK0, hK1, hK2, hW⟩
  · intro i
    have h1 := (hQT i).1; rw [hbf_dF (π i)] at h1
    have h2 := (hQT i).2
    have hmap : (cf[(σ i).val]'(by omega)).ops.map s5OpDF = O (σ i) := by
      rw [hcf_get (σ i).val (σ i).isLt, List.map_map]
      exact (List.map_congr_left (fun x hx => s5OpDF_dummyOpF x ((hBC (σ i)).2.2 x hx).1)).trans (List.map_id _)
    rw [hmap] at h2; exact ⟨h1, h2⟩
  · intro x
    rcases hpt' x with ⟨h1, h2, h3, h4⟩
    rw [hbf_get (π x.succ).val (π x.succ).isLt] at h1
    rw [hcf_get (σ x.succ).val (σ x.succ).isLt] at h2
    exact ⟨h1, h2, h3, h4⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1
