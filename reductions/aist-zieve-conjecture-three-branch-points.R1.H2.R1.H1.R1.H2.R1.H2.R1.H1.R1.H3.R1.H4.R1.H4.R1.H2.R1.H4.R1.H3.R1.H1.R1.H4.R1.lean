import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H4.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H3.R1.H1.R1.H4 (dirty2_close_dmge3_alloc) Cert Reduction

Reduces the dirty2 Dm >= 3 terminal certificate obligation via s5_dirty2_close_dmge3_alloc to universal BOX (H1) and DMGE3 (H2) certificate leaves.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1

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
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg)
    (d_00 d_start d_end rem0 eb0 ec0 : ℕ) (js je : Fin (M - 1))
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1)
    (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (rem_b rem_c : Fin (M - 1) → ℕ)
    (hrem_b_eq : ∀ i : Fin (M - 1),
      rem_b i = (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt))
    (hrem_c_eq : ∀ i : Fin (M - 1),
      rem_c i = (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt))
    (hje_max : ∀ i : Fin (M - 1), rem_b i ≤ rem_b je)
    (hjs_max : ∀ i : Fin (M - 1), rem_c i ≤ rem_c js)
    (hrem0_le : rem0 ≤ min ((b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3)
      ((c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3))
    (hd_end : d_end = min rem0 (rem_b je))
    (hd_start : d_start = min (rem0 - d_end) (rem_c js))
    (hd_00 : d_00 = rem0 - d_end - d_start)
    (heb0 : eb0 = (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3 - d_00 - d_start)
    (hec0 : ec0 = (c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3 - d_00 - d_end)
    (hrem_split : d_00 + d_start + d_end = rem0)
    (heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0))
    (hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(hecl.symm ▸ hi) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0))
    (hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0) :
    (0 < d_start → 0 < d_end → js ≠ je) ∧
    (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
    (0 < d_00 → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0) ∧
    (∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0 + 2) := by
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
    have hbi_le : (b_cur[i + 1]'hib).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
      list_pairwise_ge_getElem hbpw (Nat.succ_pos i) hib
    have hci_le : (c_in[i + 1]'hic).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
      list_pairwise_ge_getElem hcpw (Nat.succ_pos i) hic
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hrb_i := hrem_b_eq ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c_eq ⟨i, hi⟩; dsimp only at hrc_i
    have hres := s5_diag_dom_arith
      (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg (c_in[0]'(s5_lt0_len2 hclen hM2)).deg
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
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2)
            ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  obtain ⟨d_int, hd_int⟩ : ∃ l, l = s5DiagPrefix (s5DiagCaps b_cur c_in) sr := ⟨_, rfl⟩
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum, hdifull⟩
  rw [← hd_int] at hdil0 hdisum hdifull
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdile' : ∀ i (hi : i < M - 1),
      d_int[i]'(hdil.symm ▸ hi) ≤
        (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) := by
    intro i hi
    have h := hdile i (by clear * - hi hcaps_len; omega)
    have heq : (s5DiagPrefix (s5DiagCaps b_cur c_in) sr)[i]'(by rw [s5DiagPrefix_length, hcaps_len]; exact hi) =
        d_int[i]'(hdil.symm ▸ hi) := by subst hd_int; rfl
    rwa [heq] at h
  obtain ⟨rem_b, hrem_b⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt) := ⟨_, fun _ => rfl⟩
  obtain ⟨rem_c, hrem_c⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt) := ⟨_, fun _ => rfl⟩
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
      eb_int[i]'(hebl.symm ▸ hi) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) := by
    intro i hi; simp only [heb_int, List.getElem_ofFn]
  have hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(hecl.symm ▸ hi) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) := by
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
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) +
        eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) +
        ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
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
    have hdi_eq : d_int[i.val]'(hdil.symm ▸ i.isLt) =
        min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
            ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) := by
      have hf : d_int = s5DiagCaps b_cur c_in := hdifull hfull
      have heq : d_int[i.val]'(hdil.symm ▸ i.isLt) =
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
  have hb_cons : b_cur = (b_cur[0]'(s5_lt0_len2 hblen hM2)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(s5_lt0_len2 hclen hM2)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len2 hblen hM2) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len2 hclen hM2) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let d_int := s5DiagPrefix (s5DiagCaps b_cur c_in) sr
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum0, _⟩
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdisum : d_int.sum = min sr (s5DcapInt b_cur c_in) := hdisum0.trans (by rw [hcaps_sum])
  let d_00 := sr - d_int.sum
  let eb0 := (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3 - d_00
  let ec0 := (c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(by omega))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(by omega))
  have hd00_le : d_00 ≤ min ((b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3) ((c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    dsimp only [d_00]; rw [hdisum]; clear * - hall; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    have hdle : d_int[i]'(by omega) ≤ (s5DiagCaps b_cur c_in)[i]'(by omega) := hdile i (by omega)
    rw [hcaps_get i hi] at hdle
    simp only [eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    constructor <;> (clear * - hbi2 hci2 hdle; omega)
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int 0 0
      (by simp [hblen]) hdil (by simp [eb_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [eb0, d_00] at *; clear * - ht hsp hds_le hb0 hd00_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil (by simp [ec_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(s5_lt0_len2 hclen hM2)).deg + (c_in.tail.map S5Item.deg).sum := by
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
  have hbi_le : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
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
  have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
  have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
  have hbi_le : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  have hbks2 : 2 ≤ (b_cur[ks + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hcke2 : 2 ≤ (c_in[ke + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbke_le : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hcks_le : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  by_cases hbc : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg
  · by_cases hds0 : d_start = 0
    · rw [hds0]; clear * - hbi_le hci2 hbc hb0 hc0 hde_le; omega
    · by_cases hik : i < ks
      · have hcks_le_ci : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        clear * - hbi_le hcks_le_ci hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0; omega
      · have hbi_le_ks : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (b_cur[ks + 1]'(by omega)).deg := by
          by_cases heq : ks = i
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        by_cases hde0 : d_end = 0
        · rw [hde0]; clear * - hbi_le_ks hcks_le hbi2 hci2 hbc hb0 hc0 hds_le hds0; omega
        · clear * - hbi_le_ks hcks_le hbke_le hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
  · by_cases hde0 : d_end = 0
    · rw [hde0]; clear * - hci_le hbi2 hbc hb0 hc0 hds_le; omega
    · by_cases hki : ke < i
      · have hci_le_cke : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (c_in[ke + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        by_cases hds0 : d_start = 0
        · rw [hds0]; clear * - hbke_le hci_le_cke hbi2 hci2 hbc hb0 hc0 hde_le hde0; omega
        · clear * - hbke_le hcks_le hci_le_cke hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
      · have hbke_le_i : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := by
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
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in)
    (hint_lt : s5DcapInt b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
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
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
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
  obtain ⟨ds, hds_def⟩ : ∃ x, x = min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3) (L_ec.foldr max 0)) := ⟨_, rfl⟩
  obtain ⟨de, hde_def⟩ : ∃ x, x = (sr - s5DcapInt b_cur c_in) - ds := ⟨_, rfl⟩
  have hds_le : ds ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3 ∧
      ds ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg := by
    have h1 := hds_def; rw [← hks_v] at h1; clear * - h1; omega
  have hde_le : de ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3 ∧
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
  obtain ⟨eb0, heb0_def⟩ : ∃ x, x = (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3 - ds := ⟨_, rfl⟩
  obtain ⟨ec0, hec0_def⟩ : ∃ x, x = (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3 - de := ⟨_, rfl⟩
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(hdil_d.symm ▸ i.isLt) -
      (if i.val = ke then de else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(hdil_d.symm ▸ i.isLt) -
      (if i.val = ks then ds else 0))
  have hebl : eb_int.length = M - 1 := by simp [eb_int]
  have hecl : ec_int.length = M - 1 := by simp [ec_int]
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil_d.symm ▸ hi) + (if i = ke then de else 0) +
          eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil_d.symm ▸ hi) + (if i = ks then ds else 0) +
          ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    constructor <;> split_ifs with h <;> (try subst h) <;> (clear * - hbi2 hci2 hds_le hde_le; omega)
  have hb0_eq : 3 + ds + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg := by
    clear * - hb0 hds_le heb0_def; omega
  have hc0_eq : 3 + de + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg := by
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
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    by_cases hle : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
    · left; clear * - hle hbi2 hci2; omega
    · right; clear * - hle hbi2 hci2; omega
  · intro i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi, heb0_def, hec0_def]
    exact s5e1_diag_path_ends_over_dom b_cur c_in hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hks_m hke_m hds_le hde_le i hi


private lemma s5_diag_originA1_dom {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁)) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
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
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hfc : sr ≤ s5FullCap b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) ≤ d_end ∧ ec_int[i]'(hecl.symm ▸ hi) ≤ d_start) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) ∧
      d_start ≤ min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
      d_end ≤ min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0) ∧
      d_int.sum ≤ s5DcapInt b_cur c_in ∧
      (0 < d_00 → d_int.sum = s5DcapInt b_cur c_in ∧
        d_start = min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
        d_end = min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0)) := by
  have hb_cons : b_cur = (b_cur[0]'(s5_lt0_len hblen hM3)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(s5_lt0_len hclen hM3)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := fun i hi => by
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
  have hle_Es : ∀ i (hi : i < M - 1), (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ Es := by
    intro i hi
    have hmem : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∈ L_ec :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_ec, hblen, hclen]; omega, by simp [L_ec, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_ec).1 _ hmem
  have hle_Ee : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ Ee := by
    intro i hi
    have hmem : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ∈ L_eb :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_eb, hblen, hclen]; omega, by simp [L_eb, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_eb).1 _ hmem
  let A := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3
  let B := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3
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
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ke then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ks then d_start else 0))
  have hdi_full : 0 < rem → ∀ i (hi : i < M - 1),
      d_int[i]'(by clear * - hdil hcaps_len hi; omega) = min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro hrem i hi
    have hsr_ge : s5DcapInt b_cur c_in ≤ sr := by dsimp only [rem, sr_int] at hrem; clear * - hrem; omega
    have hsum_eq : d_int.sum = (s5DiagCaps b_cur c_in).sum := by rw [hd_sum, hcaps_sum]; dsimp only [sr_int]; clear * - hsr_ge; omega
    rw [← hcaps_get i hi]
    exact s5e1_list_eq_of_le_sum d_int (s5DiagCaps b_cur c_in) (by clear * - hdil hcaps_len; omega)
      (fun j hj => hd_le j (by clear * - hdil hcaps_len hj; omega)) hsum_eq i (by clear * - hdil hcaps_len hi; omega)
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; exact hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; exact hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    have hdi_le : d_int[i]'(by clear * - hdil hcaps_len hi; omega) ≤ min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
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
    hsum_arith d_00 d_start d_end d_int.sum eb_int.sum (b_cur[0]'(s5_lt0_len hblen hM3)).deg
      (b_cur.tail.map S5Item.deg).sum (b_cur.map S5Item.deg).sum M sr hM3 hb0 htot_sr hd00_le_A
      (s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke d_end
        (by simp [hblen]) (by clear * - hdil hcaps_len; omega) (by simp [eb_int]) hke_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1))
      (s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega))
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum :=
    hsum_arith d_00 d_end d_start d_int.sum ec_int.sum (c_in[0]'(s5_lt0_len hclen hM3)).deg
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
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    clear * - hdi hbi2 hci2; omega
  · intro hd00 i hi
    have hrem : 0 < rem :=
      (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → 0 < r)
        rem ds_cap de_cap hd00
    have hdi := hdi_full hrem i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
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
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_end Ee (if i = ke then d_end else 0)
        hdi hbi2 hci2 hde_eq hb_le,
      (by clear * - ; intro b c di ds es x h1 h2 h3 h4 h5; omega :
        ∀ b c di ds es x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → ds = es → c - b ≤ es →
          c - 2 - di - x ≤ ds)
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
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
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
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


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt1 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 1 < n := by omega

private lemma s5g_lt2_ge3 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 2 < n := by omega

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


private lemma s5g_flow_c {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 2 ≤ d) :
    let A := a - 3; let B := b - 3; let C := c - 2; let D := d - 2
    let x1 := min A B; let x3 := min C D
    let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
    min (b - 3) (c - 3) + min (d - 2) (a - 2) ≤ x1 + x2 + y2 + x3 := by
  intro A B C D x1 x3 x2 y2
  dsimp only [x2, y2, x1, x3, A, B, C, D]
  by_cases hcd : c - 2 ≤ d - 2
  · rw [Nat.min_eq_left hcd]; omega
  · rw [Nat.min_eq_right (le_of_not_ge hcd)]; omega


private lemma s5g_sum_deg_head_tail (L : List S5Item) (hL : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hL).deg + (L.tail.map S5Item.deg).sum := by
  cases L with | nil => simp at hL | cons _ _ => simp

/-! ###### Part 5g.1: Elementary Non-Nesting, Domination & `all 3` `D_gt1 = 0` Helpers -/


private lemma s5g_build_diag_alloc {M sr b₁ c₁ : ℕ} (b_sw c_sw : List S5Item)
    (hM3 : 3 ≤ M) (hbsw_l : b_sw.length = M) (hcsw_l : c_sw.length = M)
    (hb2 : ∀ it ∈ b_sw, 2 ≤ it.deg) (hb0 : 3 ≤ (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg)
    (hc2 : ∀ it ∈ c_sw, 2 ≤ it.deg) (hc0 : 3 ≤ (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg)
    (hsum1 : (b_sw.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_sw.map S5Item.deg).sum + b₁ = (c_sw.map S5Item.deg).sum + c₁)
    (js je : Fin (M - 1)) (s_cap e_cap z_cap : ℕ)
    (hjsne : 0 < s_cap → 0 < e_cap → js ≠ je)
    (hrem : sr ≤ (List.ofFn (fun i : Fin (M - 1) =>
      min ((b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2)
          ((c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2))).sum + s_cap + e_cap + z_cap)
    (hs_b0 : s_cap + z_cap ≤ (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg - 3)
    (he_c0 : e_cap + z_cap ≤ (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg - 3)
    (hs_c : s_cap ≤ (c_sw[js.val + 1]'(s5_succ_lt hcsw_l js.isLt)).deg - 2 -
      min ((b_sw[js.val + 1]'(s5_succ_lt hbsw_l js.isLt)).deg - 2)
          ((c_sw[js.val + 1]'(s5_succ_lt hcsw_l js.isLt)).deg - 2))
    (he_b : e_cap ≤ (b_sw[je.val + 1]'(s5_succ_lt hbsw_l je.isLt)).deg - 2 -
      min ((b_sw[je.val + 1]'(s5_succ_lt hbsw_l je.isLt)).deg - 2)
          ((c_sw[je.val + 1]'(s5_succ_lt hcsw_l je.isLt)).deg - 2)) :
    ∃ (d_00 d_start d_end : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  let caps := List.ofFn (fun i : Fin (M - 1) =>
    min ((b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2)
        ((c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2))
  have hcapsl : caps.length = M - 1 := by simp only [caps, List.length_ofFn]
  let sr_int := min sr caps.sum
  rcases list_cap_alloc caps sr_int (Nat.min_le_right _ _) with ⟨d_int, hdil, hd_le, hd_sum⟩
  have hdil' : d_int.length = M - 1 := hdil.trans hcapsl
  let rem := sr - sr_int
  have hrem_le : rem ≤ s_cap + e_cap + z_cap := by dsimp only [rem, sr_int, caps]; clear * - hrem; omega
  let d_start := min rem s_cap
  let d_end := min (rem - d_start) e_cap
  let d_00 := rem - d_start - d_end
  let eb0 := (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg - 3 - d_00 - d_start
  let ec0 := (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg - 3 - d_00 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = je.val then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = js.val then d_start else 0))
  have hebl' : eb_int.length = M - 1 := by simp only [eb_int, List.length_ofFn]
  have hecl' : ec_int.length = M - 1 := by simp only [ec_int, List.length_ofFn]
  have h0b : 3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg := by
    dsimp only [eb0, d_00, d_end, d_start]; clear * - hrem_le hs_b0 hb0; omega
  have h0c : 3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg := by
    dsimp only [ec0, d_00, d_end, d_start]; clear * - hrem_le he_c0 hc0; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl'.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg := fun i hi => by
    have hdi := hd_le i (hcapsl.symm ▸ hi)
    simp only [caps, List.getElem_ofFn] at hdi
    have hb_i := hb2 _ (List.getElem_mem (l := b_sw) (n := i + 1) (s5_succ_lt hbsw_l hi))
    have hc_i := hc2 _ (List.getElem_mem (l := c_sw) (n := i + 1) (s5_succ_lt hcsw_l hi))
    simp only [eb_int, ec_int, List.getElem_ofFn]; constructor
    · by_cases hje : i = je.val
      · subst hje; simp only [↓reduceIte]; dsimp only [d_end]; clear * - hdi he_b hb_i; omega
      · simp only [hje, ↓reduceIte]; clear * - hdi hb_i; omega
    · by_cases hjs : i = js.val
      · subst hjs; simp only [↓reduceIte]; dsimp only [d_start]; clear * - hdi hs_c hc_i; omega
      · simp only [hjs, ↓reduceIte]; clear * - hdi hc_i; omega
  have hebt : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_sw.tail d_int eb_int je.val d_end
      (by simp [hbsw_l]) hdil' hebl' je.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5g_sum_deg_head_tail b_sw (s5_lt0 hbsw_l hM3)
    clear * - ht hsp h0b hd_sum hsum1 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
  have hect : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_sw.tail d_int ec_int js.val d_start
      (by simp [hcsw_l]) hdil' hecl' js.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5g_sum_deg_head_tail c_sw (s5_lt0 hcsw_l hM3)
    clear * - ht hsp h0c hd_sum hsum1 hsum2 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
  refine ⟨d_00, d_start, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
    by dsimp only [d_00, d_end, d_start, rem, sr_int]; clear * - hd_sum; omega,
    h0b, h0c, hpt, hebt, hect,
    fun h1 h2 => hjsne (by dsimp only [d_start] at h1; clear * - h1; omega) (by dsimp only [d_end] at h2; clear * - h2; omega),
    fun hpos i hi => ?_⟩
  have hfull : d_int.sum = caps.sum := by dsimp only [d_00, d_end, d_start, rem, sr_int] at hpos; clear * - hpos hd_sum; omega
  have hdi_eq : d_int[i]'(hdil'.symm ▸ hi) = caps[i]'(hcapsl.symm ▸ hi) := by
    by_contra hne
    have hlt : d_int[i]'(hdil'.symm ▸ hi) < caps[i]'(hcapsl.symm ▸ hi) :=
      Nat.lt_of_le_of_ne (hd_le i (hcapsl.symm ▸ hi)) hne
    have hsum_lt : d_int.sum < caps.sum := by
      have h1 : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil'.symm ▸ k.isLt)) := by
        apply List.ext_getElem (by simp [hdil']); intro j hj _; simp
      have h2 : caps = List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(hcapsl.symm ▸ k.isLt)) := by
        apply List.ext_getElem (by simp [hcapsl]); intro j hj _; simp
      have hs1 : d_int.sum = (List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil'.symm ▸ k.isLt))).sum := congrArg List.sum h1
      have hs2 : caps.sum = (List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(hcapsl.symm ▸ k.isLt))).sum := congrArg List.sum h2
      rw [hs1, hs2, List.sum_ofFn, List.sum_ofFn]
      exact Finset.sum_lt_sum (fun k _ => hd_le k.val (hcapsl.symm ▸ k.isLt)) ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
    clear * - hfull hsum_lt; omega
  simp only [caps, List.getElem_ofFn] at hdi_eq
  simp only [eb_int, ec_int, List.getElem_ofFn]; clear * - hdi_eq; omega


private lemma s5_hub_swap_c_xor {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(s5g_lt1 hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∧
        (b_cur[2]'(s5g_lt2_ge3 hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg))
    (u : Fin (M - 1)) (hcu3 : 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg) :
    let c_sw := c_in.swap 0 (u.val + 1)
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      c_sw.length = M ∧ (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      c_sw[0]'(by simp [c_sw, hclen]; omega) = c_in[u.val + 1]'(s5_succ_lt hclen u.isLt) ∧
      c_sw[u.val + 1]'(by simp [c_sw, hclen]; omega) = c_in[0]'(s5_lt0 hclen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → c_sw[i]'(by simp [c_sw, hclen]; omega) = c_in[i]'(hclen.symm ▸ hi)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(by simp [c_sw, hclen]; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(by simp [c_sw, hclen]; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  intro c_sw
  have hcsw_l : c_sw.length = M := by simp [c_sw, hclen]
  have hcsw_ms : (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) :=
    Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
  have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt) := by
    dsimp only [c_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - u hclen; omega)]
  have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = c_in[0]'(s5_lt0_len hclen hM3) := by
    dsimp only [c_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hclen; omega)]
  have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 →
      c_sw[i]'(by clear * - hi hcsw_l; omega) = c_in[i]'(by clear * - hi hclen; omega) := fun i hi h0 hu =>
    List.getElem_swap_of_ne h0 hu _
  have hcsw_sum : (c_sw.map S5Item.deg).sum = (c_in.map S5Item.deg).sum := by
    simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw_ms
  by_cases hM3_eq : M = 3
  · subst hM3_eq
    rcases hsr.2 rfl with ⟨hsrb, hsrc, hb10, hb20⟩
    rcases s5_diag_M3_hub_swap b_cur c_sw hblen hcsw_l hb2 hb0
        (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
        (by rw [hcsw_0]; exact hcu3) hsum1 (by rw [hcsw_sum]; exact hsum2) hsrb hsrc (Or.inr ⟨hb10, hb20⟩) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
      hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
  · have hall : sr ≤ s5DcapAll b_cur c_in := hsr.1.resolve_right hM3_eq
    let A := (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 3
    let B := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3
    let C := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 2
    let D := (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2
    let x1 := min A B; let x3 := min C D; let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
    have hflow : min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
        ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
        min ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2)
        ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 2) ≤ x1 + x2 + y2 + x3 :=
      s5g_flow_c hcu3 hb0 hc0 (hb2 _ (List.getElem_mem _))
    let caps := List.ofFn (fun i : Fin (M - 1) =>
      min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
          ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
    have hcaps_sum : sr ≤ caps.sum + x2 + y2 + x1 := by
      have hold : s5DcapAll b_cur c_in =
          min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
              ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum := by
        have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
          cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
        have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
          cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt]
        congr 2; apply List.ext_getElem (by simp [hblen, hclen])
        intro i hi _; simp [List.getElem_tail]
      have hdiff : caps.sum + min ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2)
          ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 2) =
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum + x3 := by
        dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hcongr : ∑ i ∈ Finset.univ.erase u,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
            ∑ i ∈ Finset.univ.erase u,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) :=
          Finset.sum_congr rfl (fun i hi => by
            have hne : i.val ≠ u.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            rw [hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega)])
        rw [hcongr, hcsw_u]; dsimp only [x3, C, D]; omega
      rw [hold] at hall; clear * - hall hflow hdiff; omega
    rcases s5g_build_diag_alloc b_cur c_sw hM3 hblen hcsw_l hb2 hb0
        (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hcsw_0]; exact hcu3)
        hsum1 (by rw [hcsw_sum]; exact hsum2) u u x2 y2 x1
        (fun hx2 hy2 => by dsimp only [x2, y2, x3] at hx2 hy2; clear * - hx2 hy2; omega)
        (by dsimp only [caps] at hcaps_sum; exact hcaps_sum)
        (by dsimp only [x1, x2, B]; clear * - ; omega)
        (by rw [hcsw_0]; dsimp only [x1, y2, A]; clear * - ; omega)
        (by rw [hcsw_u]; dsimp only [x2, x3, C, D]; clear * - ; omega)
        (by rw [hcsw_u]; dsimp only [y2, x3, C, D]; clear * - ; omega) with
      ⟨d_00, d_start, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
       hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d_00, d_start, d_end, u, u, d_int, eb_int, ec_int, eb0, ec0,
      hdil', hebl', hecl', hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o,
      hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩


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


private lemma s5h_getElem_deg_le_zero {L : List S5Item}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) {i : ℕ} (hi : i < L.length) (h0 : 0 < L.length) :
    (L[i]'hi).deg ≤ (L[0]'h0).deg := by
  cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hpw (Nat.zero_lt_succ m) hi


private lemma s5h_deg_sum_cons0 (L : List S5Item) (h0 : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'h0).deg + (L.tail.map S5Item.deg).sum := by
  cases L with | nil => simp at h0 | cons _ _ => rfl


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


private lemma list_pairwise_getElem {α : Type*} {R : α → α → Prop} {L : List α}
    (h : List.Pairwise R L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    R (L[i]'(Nat.lt_trans hij hj)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp h i j (Nat.lt_trans hij hj) hj hij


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


private lemma s5_dirty2_close_init_alloc {M sr b₁ c₁ xb u0 : ℕ}
    (hM3 : 3 ≤ M) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb)
    (bf cf c_sw : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M) (hcswl : c_sw.length = M)
    (hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) bf)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) cf)
    (hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hbf0_3 : 3 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item))
    (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (hcsw_sum : (c_sw.map S5Item.deg).sum = (cf.map S5Item.deg).sum)
    (hsw_ub : c_sw ≠ cf → (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = u0 → (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ xb + 1)
    (hu_sw : c_sw = cf ∨ ∃ u : Fin (M - 1), c_sw = cf.swap 0 (u.val + 1) ∧ 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg)
    (hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
        (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)) :
    ∃ (d00 ds de eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil_h : di.length = M - 1) (hebl_h : ebi.length = M - 1) (hecl_h : eci.length = M - 1),
    d00 + ds + de + di.sum = sr ∧
    3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
    3 + d00 + de + ec0 = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg ∧
    (∀ i (hi : i < M - 1),
      2 + di[i]'(by clear * - hi hdil_h; omega) + (if i = je.val then de else 0) + ebi[i]'(by clear * - hi hebl_h; omega) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di[i]'(by clear * - hi hdil_h; omega) + (if i = js.val then ds else 0) + eci[i]'(by clear * - hi hecl_h; omega) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg) ∧
    eb0 + ebi.sum = c₁ ∧ ec0 + eci.sum = b₁ ∧
    (0 < ds → 0 < de → js ≠ je) ∧
    (0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(by clear * - hi hebl_h; omega) = 0 ∨ eci[i]'(by clear * - hi hecl_h; omega) = 0) ∧
    (M ≠ 3 → 0 < d00 + ds + de → de = 0 ∧
      (c_sw ≠ cf → (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = u0 → 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → d00 = 0 → 1 ≤ eb0 + ec0)) := by
  rcases hu_sw with hsw_eq | ⟨u_sw, hsw_eq, hcu3⟩
  · subst c_sw
    -- c_sw = cf: use straight-diagonal if sr <= s5DcapAll, else M = 3 via s5_diag_originA1_dom!
    by_cases hall_sr : sr ≤ s5DcapAll bf cf
    · let caps := List.ofFn (fun i : Fin (M - 1) =>
        min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2))
      have hcaps_eq : s5DcapInt bf cf = caps.sum := by
        dsimp only [s5DcapInt, caps]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl])
        intro i hi _; simp [List.getElem_tail]
      let sr_int := min sr caps.sum
      rcases list_cap_alloc caps sr_int (Nat.min_le_right _ _) with ⟨di, hdil, hdi_le, hdi_sum⟩
      have hdil' : di.length = M - 1 := by simp [caps] at hdil; exact hdil
      let d00 := sr - sr_int
      have hd00_le : d00 ≤ min ((bf[0]'(s5_lt0_len hbfl hM3)).deg - 3) ((cf[0]'(s5_lt0_len hcfl hM3)).deg - 3) := by
        have hhd_b : bf.headD ⟨3, []⟩ = bf[0]'(s5_lt0_len hbfl hM3) := by cases bf with | nil => simp at hbfl; omega | cons _ _ => rfl
        have hhd_c : cf.headD ⟨3, []⟩ = cf[0]'(s5_lt0_len hcfl hM3) := by cases cf with | nil => simp at hcfl; omega | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c, hcaps_eq] at hall_sr
        dsimp only [d00, sr_int]; clear * - hall_sr; omega
      let eb0 := (bf[0]'(s5_lt0_len hbfl hM3)).deg - 3 - d00
      let ec0 := (cf[0]'(s5_lt0_len hcfl hM3)).deg - 3 - d00
      let ebi := List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2 - di[i.val]'(hdil'.symm ▸ i.isLt))
      let eci := List.ofFn (fun i : Fin (M - 1) => (cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2 - di[i.val]'(hdil'.symm ▸ i.isLt))
      have hpt : ∀ i (hi : i < M - 1),
          2 + di[i]'(hdil'.symm ▸ hi) + 0 + ebi[i]'(by simp [ebi]; exact hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
          2 + di[i]'(hdil'.symm ▸ hi) + 0 + eci[i]'(by simp [eci]; exact hi) = (cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg := fun i hi => by
        have h1 := hdi_le i (by simp [caps]; exact hi); simp only [caps, List.getElem_ofFn] at h1
        have hb_i := hb2 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
        have hc_i := hc2 _ (List.getElem_mem (l := cf) (n := i + 1) (by clear * - hi hcfl; omega))
        simp only [ebi, eci, List.getElem_ofFn]; clear * - h1 hb_i hc_i; omega
      have h0b : 3 + d00 + 0 + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg := by dsimp only [eb0]; clear * - hd00_le hbf0_3; omega
      have h0c : 3 + d00 + 0 + ec0 = (cf[0]'(s5_lt0_len hcfl hM3)).deg := by dsimp only [ec0]; clear * - hd00_le hcf0; omega
      have hebt : eb0 + ebi.sum = c₁ := by
        have ht := s5_sum_tail_deg_eq (M - 1) bf.tail di ebi 0 0 (by simp [hbfl]) hdil' (by simp [ebi]) (by clear * - hM3; omega)
          (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
        have hsp : (bf.map S5Item.deg).sum = (bf[0]'(s5_lt0_len hbfl hM3)).deg + (bf.tail.map S5Item.deg).sum :=
          s5h_deg_sum_cons0 bf (by clear * - hM3 hbfl; omega)
        dsimp only [d00, sr_int] at h0b ⊢; clear * - ht hsp h0b hdi_sum hs1 hM3; omega
      have hect : ec0 + eci.sum = b₁ := by
        have ht := s5_sum_tail_deg_eq (M - 1) cf.tail di eci 0 0 (by simp [hcfl]) hdil' (by simp [eci]) (by clear * - hM3; omega)
          (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
        have hsp : (cf.map S5Item.deg).sum = (cf[0]'(s5_lt0_len hcfl hM3)).deg + (cf.tail.map S5Item.deg).sum :=
          s5h_deg_sum_cons0 cf (by clear * - hM3 hcfl; omega)
        dsimp only [d00, sr_int] at h0c ⊢; clear * - ht hsp h0c hdi_sum hs1 hs2 hM3; omega
      refine ⟨d00, 0, 0, eb0, ec0, ⟨0, by clear * - hM3; omega⟩, ⟨0, by clear * - hM3; omega⟩, di, ebi, eci,
        hdil', by simp [ebi], by simp [eci], by dsimp only [d00, sr_int]; clear * - hdi_sum; omega, h0b, h0c,
        fun i hi => by simpa using hpt i hi, hebt, hect, fun h _ => absurd h (Nat.lt_irrefl 0), fun hpos i hi => ?_,
        fun _ _ => ⟨rfl, fun hne => absurd rfl hne⟩⟩
      have hfull : di.sum = caps.sum := by dsimp only [d00, sr_int] at hpos; clear * - hpos hdi_sum; omega
      have hdi_eq : di[i]'(hdil'.symm ▸ hi) = caps[i]'(by simp [caps]; exact hi) := by
        by_contra hne
        have hlt : di[i]'(hdil'.symm ▸ hi) < caps[i]'(by simp [caps]; exact hi) :=
          Nat.lt_of_le_of_ne (hdi_le i (by simp [caps]; exact hi)) hne
        have hsum_lt : di.sum < caps.sum := by
          have h1 : di.sum = ∑ j : Fin (M - 1), di[j.val]'(hdil'.symm ▸ j.isLt) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil']); intro r hr _; simp
          have h2 : caps.sum = ∑ j : Fin (M - 1), caps[j.val]'(by simp [caps]) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [caps]); intro r hr _; simp only [List.getElem_ofFn]
          rw [h1, h2]
          exact Finset.sum_lt_sum (fun j _ => hdi_le j.val (by simp [caps]))
            ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
        clear * - hfull hsum_lt; omega
      simp only [ebi, eci, List.getElem_ofFn, hdi_eq, caps]
      by_cases hbc : (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ≤ (cf[i + 1]'(s5_lt_succ_len hcfl hi)).deg
      · left; clear * - hbc; omega
      · right; clear * - hbc; omega
    · have hM3_eq : M = 3 := hsr.resolve_left hall_sr
      rcases s5_diag_originA1_dom bf cf hM3 hbfl hcfl hbpw hb2 hbf0_3 hcpw hc2 hcf0 hs1 hs2
          (Or.inr (Or.inr ⟨hM3_eq, by clear * - hsrb hM3_eq; omega, by clear * - hsrc hM3_eq; omega⟩)) with
        ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
         hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, _, _, _⟩
      exact ⟨d00, ds, de, eb0, ec0, js, je, di, ebi, eci, hdil, hebl, hecl,
        hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, fun hne3 => absurd hM3_eq hne3⟩
  · subst c_sw
    -- c_sw = cf.swap 0 (u_sw + 1): use s5_hub_swap_c_xor!
    rcases s5_hub_swap_c_xor bf cf hM3 hbfl hcfl hb2 hbf0_3 hc2 hcf0 hs1 hs2 hsr_c u_sw hcu3 with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
       _, _, hcsw0, hcswu, hcswo, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
    by_cases hM3_eq : M = 3
    · exact ⟨d00, ds, de, eb0, ec0, js, je, di, ebi, eci, hdil, hebl, hecl,
        hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, fun hne3 => absurd hM3_eq hne3⟩
    · -- For M >= 4, construct the swapped c-list directly with de = 0.
      -- Notice: s5_hub_swap_c_xor already hides de = 0 existentially; to see de = 0 AND the flow bound,
      -- reconstruct the exact 15-line flow from s5_hub_swap_c_xor when M != 3!
      have hall_sr : sr ≤ s5DcapAll bf cf := hsr.resolve_right hM3_eq
      let A := (cf[u_sw.val + 1]'(s5_lt_succ_len hcfl u_sw.isLt)).deg - 3
      let B := (bf[0]'(s5_lt0_len hbfl hM3)).deg - 3
      let C := (cf[0]'(s5_lt0_len hcfl hM3)).deg - 2
      let D := (bf[u_sw.val + 1]'(s5_lt_succ_len hbfl u_sw.isLt)).deg - 2
      let x1 := min A B; let x3 := min C D; let x2 := min (B - x1) (C - x3)
      let caps := List.ofFn (fun i : Fin (M - 1) =>
        min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2)
            (((cf.swap 0 (u_sw.val + 1))[i.val + 1]'(s5_lt_succ_len hcswl i.isLt)).deg - 2))
      have hdiff_cap : s5DcapAll bf cf + x3 = caps.sum + min B (C - 1) + min D (A + 1) := by
        have hhd_b : bf.headD ⟨3, []⟩ = bf[0]'(s5_lt0_len hbfl hM3) := by cases bf with | nil => simp at hbfl; omega | cons _ _ => rfl
        have hhd_c : cf.headD ⟨3, []⟩ = cf[0]'(s5_lt0_len hcfl hM3) := by cases cf with | nil => simp at hcfl; omega | cons _ _ => rfl
        have hold : s5DcapAll bf cf = min B (C - 1) + (List.ofFn (fun i : Fin (M - 1) =>
            min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2))).sum := by
          simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt, B, C]
          have hC1 : (cf[0]'(s5_lt0_len hcfl hM3)).deg - 2 - 1 = (cf[0]'(s5_lt0_len hcfl hM3)).deg - 3 := by clear * - hcf0; omega
          rw [hC1]; congr 2; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [List.getElem_tail]
        rw [hold]; dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u_sw), ← Finset.add_sum_erase _ _ (Finset.mem_univ u_sw)]
        have hcongr : ∑ i ∈ Finset.univ.erase u_sw,
            min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2)
              (((cf.swap 0 (u_sw.val + 1))[i.val + 1]'(s5_lt_succ_len hcswl i.isLt)).deg - 2) =
            ∑ i ∈ Finset.univ.erase u_sw,
            min ((bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2) ((cf[i.val + 1]'(s5_lt_succ_len hcfl i.isLt)).deg - 2) :=
          Finset.sum_congr rfl fun i hi => by
            have hne' : i.val ≠ u_sw.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            rw [hcswo (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne'; omega)]
        rw [hcongr, hcswu]; dsimp only [x3, A, C, D]; clear * - hcu3; omega
      have hC1 : 1 ≤ C := by dsimp only [C]; clear * - hcf0; omega
      have hD_le_B1 : D ≤ B + 1 := by
        have hle := s5h_getElem_deg_le_zero hbpw (i := u_sw.val + 1) (by clear * - u_sw hbfl; omega) (by clear * - hM3 hbfl; omega)
        dsimp only [D, B]; clear * - hle hbf0_3; omega
      have hcaps_sum : sr ≤ caps.sum + x1 + x2 := by
        have hmin_ineq : min B (C - 1) + min D (A + 1) ≤ x1 + x2 + x3 := by
          dsimp only [x1, x2, x3]; clear * - hC1 hD_le_B1; omega
        clear * - hall_sr hdiff_cap hmin_ineq; omega
      obtain ⟨sr_int, hsr_int_def⟩ : ∃ v, v = min sr caps.sum := ⟨_, rfl⟩
      rcases list_cap_alloc caps sr_int (by rw [hsr_int_def]; exact Nat.min_le_right _ _) with ⟨di', hdil', hdi'_le, hdi'_sum⟩
      have hdil'' : di'.length = M - 1 := by simp [caps] at hdil'; exact hdil'
      obtain ⟨rem, hrem_def⟩ : ∃ v, v = sr - sr_int := ⟨_, rfl⟩
      obtain ⟨ds', hds'_def⟩ : ∃ v, v = min rem x2 := ⟨_, rfl⟩
      obtain ⟨d00', hd00'_def⟩ : ∃ v, v = rem - ds' := ⟨_, rfl⟩
      obtain ⟨eb0', heb0'_def⟩ : ∃ v, v = B - d00' - ds' := ⟨_, rfl⟩
      obtain ⟨ec0', hec0'_def⟩ : ∃ v, v = A - d00' := ⟨_, rfl⟩
      have hx2_le_C : x2 ≤ C - x3 := Nat.min_le_right _ _
      have hds_le_x2 : ds' ≤ x2 := by rw [hds'_def]; exact Nat.min_le_right _ _
      obtain ⟨ebi', hebi'_def⟩ : ∃ L : List ℕ, L = List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2 - di'[i.val]'(by clear * - i hdil''; omega)) := ⟨_, rfl⟩
      obtain ⟨eci', heci'_def⟩ : ∃ L : List ℕ, L = List.ofFn (fun i : Fin (M - 1) => ((cf.swap 0 (u_sw.val + 1))[i.val + 1]'(s5_lt_succ_len hcswl i.isLt)).deg - 2 -
        di'[i.val]'(by clear * - i hdil''; omega) - (if i.val = u_sw.val then ds' else 0)) := ⟨_, rfl⟩
      have hebl'' : ebi'.length = M - 1 := by rw [hebi'_def]; simp
      have hecl'' : eci'.length = M - 1 := by rw [heci'_def]; simp
      have hpt' : ∀ i (hi : i < M - 1),
          2 + di'[i]'(by clear * - hi hdil''; omega) + 0 + ebi'[i]'(by clear * - hi hebl''; omega) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
          2 + di'[i]'(by clear * - hi hdil''; omega) + (if i = u_sw.val then ds' else 0) + eci'[i]'(by clear * - hi hecl''; omega) =
            ((cf.swap 0 (u_sw.val + 1))[i + 1]'(s5_lt_succ_len hcswl hi)).deg := fun i hi => by
        have h1 := hdi'_le i (by simp [caps]; exact hi); simp only [caps, List.getElem_ofFn] at h1
        have hb_i := hb2 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
        have hc_i := hc2 _ (hcsw_sub _ (List.getElem_mem (l := cf.swap 0 (u_sw.val + 1)) (n := i + 1) (by clear * - hi hcswl; omega)))
        simp only [hebi'_def, heci'_def, List.getElem_ofFn]; constructor
        · clear * - h1 hb_i; omega
        · by_cases hiu : i = u_sw.val
          · subst hiu; simp only [↓reduceIte]; rw [hcswu] at h1 ⊢
            have h1' : di'[u_sw.val]'(by clear * - u_sw hdil''; omega) ≤ x3 := by dsimp only [x3, C, D]; clear * - h1; omega
            have hC_def : C + 2 = (cf[0]'(s5_lt0_len hcfl hM3)).deg := by dsimp only [C]; clear * - hcf0; omega
            clear * - h1' hds_le_x2 hx2_le_C hC_def; omega
          · simp only [hiu, ↓reduceIte]; clear * - h1 hc_i; omega
      have hrem_le : rem ≤ x1 + x2 := by rw [hrem_def, hsr_int_def]; clear * - hcaps_sum; omega
      have hx1_le_A : x1 ≤ A := Nat.min_le_left A B
      have hx1_le_B : x1 ≤ B := Nat.min_le_right A B
      have hx2_le_B : x2 ≤ B - x1 := Nat.min_le_left _ _
      have hd00_le_x1 : d00' ≤ x1 := by rw [hd00'_def, hds'_def]; clear * - hrem_le; omega
      have h0b' : 3 + d00' + ds' + eb0' = (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
        have hB : 3 + B = (bf[0]'(s5_lt0_len hbfl hM3)).deg := by dsimp only [B]; clear * - hbf0_3; omega
        rw [heb0'_def]; clear * - hd00_le_x1 hds_le_x2 hx1_le_B hx2_le_B hB; omega
      have h0c' : 3 + d00' + 0 + ec0' = ((cf.swap 0 (u_sw.val + 1))[0]'(s5_lt0_len hcswl hM3)).deg := by
        have hA : 3 + A = (cf[u_sw.val + 1]'(s5_lt_succ_len hcfl u_sw.isLt)).deg := by dsimp only [A]; clear * - hcu3; omega
        rw [hcsw0, hec0'_def]; clear * - hd00_le_x1 hx1_le_A hA; omega
      have hd00_ds_eq : d00' + ds' = rem := by rw [hd00'_def, hds'_def]; exact Nat.sub_add_cancel (Nat.min_le_left _ _)
      have hrem_sr_eq : rem + sr_int = sr := by rw [hrem_def, hsr_int_def]; exact Nat.sub_add_cancel (Nat.min_le_left _ _)
      have hsum_d : d00' + ds' + di'.sum = sr := by clear * - hd00_ds_eq hrem_sr_eq hdi'_sum; omega
      have hebt' : eb0' + ebi'.sum = c₁ := by
        have ht := s5_sum_tail_deg_eq (M - 1) bf.tail di' ebi' 0 0 (by simp [hbfl]) hdil'' hebl'' (by clear * - hM3; omega)
          (fun i hi => by simpa [List.getElem_tail] using (hpt' i hi).1)
        have hsp : (bf.map S5Item.deg).sum = (bf[0]'(s5_lt0_len hbfl hM3)).deg + (bf.tail.map S5Item.deg).sum :=
          s5h_deg_sum_cons0 bf (by clear * - hM3 hbfl; omega)
        clear * - ht hsp h0b' hsum_d hs1 hM3; omega
      have hect' : ec0' + eci'.sum = b₁ := by
        have ht := s5_sum_tail_deg_eq (M - 1) (cf.swap 0 (u_sw.val + 1)).tail di' eci' u_sw.val ds'
          (by simp [hcswl]) hdil'' hecl'' u_sw.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt' i hi).2)
        have hsp : ((cf.swap 0 (u_sw.val + 1)).map S5Item.deg).sum =
            ((cf.swap 0 (u_sw.val + 1))[0]'(s5_lt0_len hcswl hM3)).deg + ((cf.swap 0 (u_sw.val + 1)).tail.map S5Item.deg).sum :=
          s5h_deg_sum_cons0 (cf.swap 0 (u_sw.val + 1)) (by clear * - hM3 hcswl; omega)
        clear * - ht hsp h0c' hsum_d hs1 hs2 hcsw_sum hM3; omega
      refine ⟨d00', ds', 0, eb0', ec0', u_sw, u_sw, di', ebi', eci', hdil'', hebl'', hecl'',
        by clear * - hsum_d; omega, h0b', h0c',
        fun i hi => by simpa using hpt' i hi, hebt', hect', fun _ h => absurd h (Nat.lt_irrefl 0), fun hpos i hi => ?_,
        fun _ _ => ⟨rfl, fun hne_sw hu0_eq hbf5 hd00z => ?_⟩⟩
      · have hpos_rem : 0 < rem := by clear * - hpos hd00_ds_eq; omega
        have hfull : di'.sum = caps.sum := by rw [hrem_def, hsr_int_def] at hpos_rem; rw [hsr_int_def] at hdi'_sum; clear * - hpos_rem hdi'_sum; omega
        have hdi_eq : di'[i]'(by clear * - hi hdil''; omega) = caps[i]'(by simp [caps]; exact hi) := by
          by_contra hne'
          have hlt : di'[i]'(by clear * - hi hdil''; omega) < caps[i]'(by simp [caps]; exact hi) :=
            Nat.lt_of_le_of_ne (hdi'_le i (by simp [caps]; exact hi)) hne'
          have hsum_lt : di'.sum < caps.sum := by
            have h1 : di'.sum = ∑ j : Fin (M - 1), di'[j.val]'(by clear * - j hdil''; omega) := by
              rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil'']); intro r hr _; simp
            have h2 : caps.sum = ∑ j : Fin (M - 1), caps[j.val]'(by simp [caps]) := by
              rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [caps]); intro r hr _; simp only [List.getElem_ofFn]
            rw [h1, h2]
            exact Finset.sum_lt_sum (fun j _ => hdi'_le j.val (by simp [caps]))
              ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
          clear * - hfull hsum_lt; omega
        simp only [hebi'_def, heci'_def, List.getElem_ofFn, hdi_eq, caps]
        by_cases hbc : (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ≤ ((cf.swap 0 (u_sw.val + 1))[i + 1]'(s5_lt_succ_len hcswl hi)).deg
        · left; clear * - hbc; omega
        · right; clear * - hbc; omega
      · -- Prove 1 <= eb0' + ec0' when d00' = 0 and c_sw != cf, c_sw[0].u1 = u0, 5 <= bf[0].deg!
        have hcf0_le := hsw_ub hne_sw hu0_eq
        have hbu_ge := hbf_ge _ (List.getElem_mem (l := bf) (n := u_sw.val + 1) (by clear * - u_sw hbfl; omega))
        have hB2 : 2 ≤ B := by dsimp only [B]; clear * - hbf5; omega
        have hC_le_D1 : C ≤ D + 1 := by dsimp only [C, D]; clear * - hcf0_le hbu_ge hxb3; omega
        have hC_sub_x3 : C - x3 ≤ 1 := by dsimp only [x3]; clear * - hC_le_D1; omega
        have hds_le1 : ds' ≤ 1 := by clear * - hds_le_x2 hx2_le_C hC_sub_x3; omega
        rw [heb0'_def, hec0'_def]; clear * - hB2 hds_le1 hd00z; omega


private lemma s5_dirty2_close_cost_arith {M p q t sr b₁ c₁ xb u0 Dm : ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf c_sw : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M) (hcswl : c_sw.length = M)
    (hbf0_inv : 4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨ (xb = 4 ∧ 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)))
    (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it)
    (hc1_ge2_of_b0ge5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → 2 ≤ c₁)
    (hbf_lt : ∀ w ∈ bf, w.dF < Dm - 2)
    (hDm_le_u0 : Dm ≤ 3 + u0)
    (iw : Fin M)
    (hiw_u1_max : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 ∧
      (it.u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 → it.dF ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).dF))
    (hiw_ge_u0 : u0 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hc_O : ∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cf, 3 ≤ z.deg)) ∧
      s5ItemO it ≤ Dm)
    (hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item))
    (hcsw0_u1 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hmax_df_or_c0ge5 : (∀ it ∈ c_sw, 3 ≤ it.deg → it.u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 →
        it.dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) ∨
      (c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)) :
    ∀ (c_l : List S5Item) (hcl_l : c_l.length = M) (_hcl_ms : (c_l : Multiset S5Item) = (cf : Multiset S5Item))
    (_hcl0 : c_l[0]'(by clear * - hM3 hcl_l; omega) = c_sw[0]'(s5_lt0_len hcswl hM3))
    (eb_v ec_v : ℕ) (u : Fin (M - 1))
    (_hbu_b : 2 + eb_v ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg)
    (_hcu_c : 2 + ec_v ≤ (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).deg)
    (_hWu : (ec_v = 0 ∧ 2 * eb_v + s5ItemsDF bf ≤ b₁ + c₁ ∧ eb_v ≤ c₁) ∨
      (eb_v = 0 ∧ ec_v ≤ b₁ ∧ (ec_v ≤ 1 ∨ (ec_v ≤ 2 ∧ (s5ItemO (c_l[u.val + 1]'(by clear * - u hcl_l; omega)) = 0 ∨
        (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).u1 < (c_l[0]'(by clear * - hM3 hcl_l; omega)).u1)))) ∨
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧ ¬ (c_sw = cf ∧ 5 ≤ (c_l[0]'(by clear * - hM3 hcl_l; omega)).deg) ∧
        2 * (eb_v + ec_v) ≤ b₁ + c₁ ∧ eb_v + ec_v + 2 ≤ b₁ + c₁) ∨
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧ 5 ≤ (c_l[0]'(by clear * - hM3 hcl_l; omega)).deg ∧
        2 * (eb_v + ec_v) ≤ b₁ + c₁ - 2 ∧ eb_v + ec_v + 4 ≤ b₁ + c₁) ∨
      (1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∧ 2 * (eb_v + ec_v) ≤ b₁ + c₁ + 1 ∧ eb_v + ec_v + 1 ≤ b₁ + c₁ ∧ eb_v ≤ 2)),
    1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).dF) + (eb_v + ec_v) ≤ (t - M) + q - 1 := by
  intro c_l hcl_l hcl_ms hcl0 eb_v ec_v u hbu_b hcu_c hWu
  have hcl_sub : ∀ it ∈ c_l, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcl_ms ▸ Multiset.mem_coe.mpr hit)
  have hcl_df : s5ItemsDF c_l = s5ItemsDF cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcl_ms
  have hcl_u1 : s5ItemsU1 c_l = s5ItemsU1 cf := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcl_ms
  let Bu := (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF
  let B0 := (bf[0]'(s5_lt0_len hbfl hM3)).dF
  let Cu := (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).dF
  let C0 := (c_l[0]'(by clear * - hM3 hcl_l; omega)).dF
  let w_u1 := (c_l[0]'(by clear * - hM3 hcl_l; omega)).u1
  let Cu_u1 := (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).u1
  have hBu_lt : Bu < Dm - 2 := hbf_lt _ (List.getElem_mem _)
  have hB_pair : B0 + Bu ≤ s5ItemsDF bf :=
    s5h_map_sum_pair_le S5Item.dF bf (by clear * - hM3 hbfl; omega) (by clear * - u hbfl; omega)
  have hC_pair : C0 + Cu ≤ s5ItemsDF cf := by
    rw [← hcl_df]; exact s5h_map_sum_pair_le S5Item.dF c_l (by clear * - hM3 hcl_l; omega) (by clear * - u hcl_l; omega)
  have hU1_pair : w_u1 + Cu_u1 ≤ s5ItemsU1 cf := by
    rw [← hcl_u1]; exact s5h_map_sum_pair_le s5ItemU1 c_l (by clear * - hM3 hcl_l; omega) (by clear * - u hcl_l; omega)
  have hw_u1_eq : w_u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 := by dsimp only [w_u1]; rw [hcl0]; exact hcsw0_u1
  have hDm_w : Dm ≤ 3 + w_u1 := by rw [hw_u1_eq]; clear * - hDm_le_u0 hiw_ge_u0; omega
  have hmem_u := hcl_sub _ (List.getElem_mem (l := c_l) (n := u.val + 1) (by clear * - u hcl_l; omega))
  have hmem_0 := hcl_sub _ (List.getElem_mem (l := c_l) (n := 0) (by clear * - hM3 hcl_l; omega))
  have hspu := hc_sp _ hmem_u; have hsp0 := hc_sp _ hmem_0
  have hw_le_C0 : w_u1 ≤ C0 := by dsimp only [w_u1, C0]; clear * - hsp0; omega
  have hOu : s5ItemO (c_l[u.val + 1]'(by clear * - u hcl_l; omega)) ≤ Dm := by
    by_cases h0 : s5ItemO (c_l[u.val + 1]'(by clear * - u hcl_l; omega)) = 0; · omega
    · exact (hc_O _ hmem_u (by clear * - h0; omega)).2.2
  have hC_bound : (Cu ≤ C0) ∨ (Cu_u1 < w_u1 ∧ Cu ≤ Cu_u1 + Dm) ∨
      (Cu ≤ w_u1 + 1 ∧ ec_v = 0) ∨
      (c_sw = cf ∧ 5 ≤ (c_l[0]'(by clear * - hM3 hcl_l; omega)).deg ∧ Cu_u1 = w_u1 ∧ Cu ≤ w_u1 + Dm ∧ 0 < s5ItemO (c_l[u.val + 1]'(by clear * - u hcl_l; omega))) := by
    by_cases h3 : 3 ≤ (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).deg
    · have hle := (hiw_u1_max _ hmem_u h3).1; rw [← hw_u1_eq] at hle
      by_cases heq : Cu_u1 = w_u1
      · rcases hmax_df_or_c0ge5 with hmax | ⟨hcsweq, hc05⟩
        · left; have h1 := hmax _ (Multiset.mem_coe.mp (hcswms.symm ▸ hcl_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := c_l) (n := u.val + 1) (by clear * - u hcl_l; omega)))) h3 (by rw [← hcl0]; exact heq)
          dsimp only [Cu, C0]; rw [hcl0]; exact h1
        · by_cases hO0 : s5ItemO (c_l[u.val + 1]'(by clear * - u hcl_l; omega)) = 0
          · left; dsimp only [Cu, C0]; clear * - hspu hsp0 hO0 heq; omega
          · exact Or.inr (Or.inr (Or.inr ⟨hcsweq, by rw [hcl0]; exact hc05, heq, by dsimp only [Cu, w_u1]; clear * - hspu heq hOu; omega, by clear * - hO0; omega⟩))
      · exact Or.inr (Or.inl ⟨by clear * - hle heq; omega, by dsimp only [Cu, Cu_u1]; clear * - hspu hOu; omega⟩)
    · have h2 : (c_l[u.val + 1]'(by clear * - u hcl_l; omega)).deg = 2 := by have := hc2 _ hmem_u; clear * - this h3; omega
      have hO0 : s5ItemO (c_l[u.val + 1]'(by clear * - u hcl_l; omega)) = 0 := by
        by_contra h; have := (hc_O _ hmem_u (by clear * - h; omega)).1; clear * - this h2; omega
      have hu1 := hcf_d2_u1 _ hmem_u h2
      exact Or.inr (Or.inr (Or.inl ⟨by dsimp only [Cu]; clear * - hspu hO0 hu1 hiw_ge_u0 hw_u1_eq; omega, by clear * - hcu_c h2; omega⟩))
  have h3qt : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) := by
    clear * - hsum_f hpq hqt hM3; omega
  have h2qt : 2 * ((t - M) + q - 1) ≥ M + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by
    clear * - hsum_f hpq hqt hMt1 hM3; omega
  have hub_b0 : 3 + s5ItemsDF bf ≤ M + b₁ := by clear * - hub_b; omega
  have hub_c0 : 3 + s5ItemsU1 cf ≤ M + c₁ := by clear * - hub_c; omega
  have hc1_or : 2 ≤ c₁ ∨ (1 ≤ B0 ∧ eb_v ≤ 2) := by
    by_cases h5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg
    · exact Or.inl (hc1_ge2_of_b0ge5 h5)
    · right; refine ⟨(hbf0_inv.2.resolve_left h5).2, ?_⟩
      have h1 := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      clear * - hbu_b h1 h5; omega
  -- Abstract all compound terms into plain Nat variables so omega runs in <1ms per branch!
  change 1 + (Bu + Cu) + (eb_v + ec_v) ≤ (t - M) + q - 1
  generalize hQT : (t - M) + q - 1 = QT at h3qt h2qt ⊢
  generalize hDFb : s5ItemsDF bf = DFb at hB_pair hCap0 hCap_df h3qt h2qt hub_b0 hWu
  generalize hDFc : s5ItemsDF cf = DFc at hC_pair hCap_df h3qt h2qt
  generalize hU1c : s5ItemsU1 cf = U1c at hU1_pair hCap0 hub_c0
  clear hQT hDFb hDFc hU1c
  rcases hWu with ⟨hec0, hgold, heb_c1⟩ | ⟨heb0', hec_b1, hec_small⟩ | ⟨hb5, hnotA, hbal, hsum2⟩ | ⟨hb5, hc5, hbal, hsum4⟩ | ⟨hB01, hbal, hsum1, heb2⟩
  · rcases hc1_or with hc1_2 | ⟨hB01, heb2⟩
    · rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, _⟩ | ⟨_, _, hCu_eq, hCu_le, _⟩
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hC hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
      · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hCu_2 hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
      · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hCu_eq hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, _⟩ | ⟨_, _, hCu_eq, hCu_le, _⟩
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hC hw_le_C0 hM3 hb1 hc1 hDm3 hB01 heb2; omega
      · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1 hDm3 hB01 heb2; omega
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hCu_2 hw_le_C0 hM3 hb1 hc1 hDm3 hB01 heb2; omega
      · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hec0 hgold heb_c1 hCu_eq hCu_le hw_le_C0 hM3 hb1 hc1 hDm3 hB01 heb2; omega
  · have hec_le2 : ec_v ≤ 2 := by rcases hec_small with h1 | ⟨h2, _⟩ <;> omega
    rcases hc1_or with hc1_2 | ⟨hB01, _⟩
    · rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, hec0'⟩ | ⟨_, _, hCu_eq, hCu_le, hOpos⟩
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec_le2 hC hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
      · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec_le2 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec0' hCu_2 hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
      · have hec_le1 : ec_v ≤ 1 := by
          rcases hec_small with h1 | ⟨_, hO0 | hlt⟩
          · exact h1
          · clear * - hO0 hOpos; omega
          · clear * - hlt hCu_eq; omega
        clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec_le1 hCu_eq hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, hec0'⟩ | ⟨_, _, hCu_eq, hCu_le, hOpos⟩
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec_le2 hC hw_le_C0 hM3 hb1 hc1 hDm3 hB01; omega
      · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec_le2 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1 hDm3 hB01; omega
      · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec0' hCu_2 hw_le_C0 hM3 hb1 hc1 hDm3 hB01; omega
      · have hec_le1 : ec_v ≤ 1 := by
          rcases hec_small with h1 | ⟨_, hO0 | hlt⟩
          · exact h1
          · clear * - hO0 hOpos; omega
          · clear * - hlt hCu_eq; omega
        clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 heb0' hec_b1 hec_le1 hCu_eq hCu_le hw_le_C0 hM3 hb1 hc1 hDm3 hB01; omega
  · have hc1_2 := hc1_ge2_of_b0ge5 hb5
    rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, _⟩ | ⟨hcsweq, hc5, _, _, _⟩
    · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum2 hC hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum2 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum2 hCu_2 hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · exact absurd ⟨hcsweq, hc5⟩ hnotA
  · have hc1_2 := hc1_ge2_of_b0ge5 hb5
    rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, _⟩ | ⟨_, _, hCu_eq, hCu_le, _⟩
    · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum4 hC hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum4 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum4 hCu_2 hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hbal hsum4 hCu_eq hCu_le hw_le_C0 hM3 hb1 hc1_2 hDm3; omega
  · rcases hC_bound with hC | ⟨hCu_lt, hCu_le⟩ | ⟨hCu_2, _⟩ | ⟨_, _, hCu_eq, hCu_le, _⟩
    · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hB01 hbal hsum1 heb2 hC hw_le_C0 hM3 hb1 hc1 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hB01 hbal hsum1 heb2 hCu_lt hCu_le hw_le_C0 hM3 hb1 hc1 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hB01 hbal hsum1 heb2 hCu_2 hw_le_C0 hM3 hb1 hc1 hDm3; omega
    · clear * - h3qt h2qt hB_pair hC_pair hU1_pair hBu_lt hDm_w hCap0 hCap_df hub_b0 hub_c0 hB01 hbal hsum1 heb2 hCu_eq hCu_le hw_le_C0 hM3 hb1 hc1 hDm3; omega

private lemma s5_dirty2_close_gold_alloc {M sr b₁ : ℕ} (c₁ : ℕ)
    (hM3 : 3 ≤ M) (bf : List S5Item) (hbfl : bf.length = M)
    (hb3 : ∀ it ∈ bf, 3 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁) :
    ∀ (d00' ds' de' eb0' : ℕ) (je' : Fin (M - 1)) (di' ebi' : List ℕ)
    (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1)
    (_hdt' : d00' + ds' + de' + di'.sum = sr)
    (_hb0e' : 3 + d00' + ds' + eb0' = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (_hpt_b : ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je'.val then de' else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
        (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg)
    (_hebt' : eb0' + ebi'.sum = c₁) (u : Fin (M - 1)),
    2 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + s5ItemsDF bf ≤ b₁ + c₁ := by
  intro d00' ds' de' eb0' je' di' ebi' hdil' hebl' hdt' hb0e' hpt_b hebt' u
  have hsum_eb : ebi'.sum = ∑ j : Fin (M - 1), ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
  have hsum_di : di'.sum = ∑ j : Fin (M - 1), di'[j.val]'(hdil'.symm ▸ j.isLt) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil']); intro i hi _; simp
  have hoth_ge : M - 2 ≤ (∑ j ∈ Finset.univ.erase u, ebi'[j.val]'(hebl'.symm ▸ j.isLt)) +
      (∑ j ∈ Finset.univ.erase u, di'[j.val]'(hdil'.symm ▸ j.isLt)) + (if je' = u then 0 else de') := by
    have hpt_oth : ∀ j ∈ Finset.univ.erase u,
        1 ≤ ebi'[j.val]'(hebl'.symm ▸ j.isLt) + di'[j.val]'(hdil'.symm ▸ j.isLt) +
          (if j = je' then de' else 0) := fun j _ => by
      have h1 := hpt_b j.val j.isLt; have h3 := hb3 _ (List.getElem_mem (l := bf) (n := j.val + 1) (by clear * - j hbfl; omega))
      by_cases hj : j = je'
      · subst hj; simp only [↓reduceIte] at h1 ⊢; clear * - h1 h3; omega
      · rw [if_neg hj]; rw [if_neg (fun h => hj (Fin.ext h))] at h1; clear * - h1 h3; omega
    have hs := Finset.sum_le_sum hpt_oth
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have hde_sum : (∑ j ∈ Finset.univ.erase u, if j = je' then de' else 0) = if je' = u then 0 else de' := by
      by_cases hje : je' = u
      · rw [if_pos hje]; apply Finset.sum_eq_zero; intro j hj; rw [if_neg (fun h => Finset.ne_of_mem_erase hj (h.trans hje))]
      · rw [if_neg hje, Finset.sum_ite_eq']; simp [Finset.mem_erase.mpr ⟨hje, Finset.mem_univ _⟩]
    rw [hde_sum] at hs; exact hs
  have hsp_eb : ebi'.sum = ebi'[u.val]'(hebl'.symm ▸ u.isLt) + ∑ j ∈ Finset.univ.erase u, ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
    rw [hsum_eb, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hsp_di : di'.sum = di'[u.val]'(hdil'.symm ▸ u.isLt) + ∑ j ∈ Finset.univ.erase u, di'[j.val]'(hdil'.symm ▸ j.isLt) := by
    rw [hsum_di, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hbu_le := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
  have hptu := hpt_b u.val u.isLt
  by_cases hje : je' = u
  · subst hje; simp only [↓reduceIte] at hoth_ge hptu
    clear * - hoth_ge hsp_eb hsp_di hbu_le hptu hb0e' hdt' hebt' hub_b hM3; omega
  · rw [if_neg hje] at hoth_ge; rw [if_neg (fun h => hje (Fin.ext h).symm)] at hptu
    clear * - hoth_ge hsp_eb hsp_di hbu_le hptu hb0e' hdt' hebt' hub_b hM3; omega


private lemma s5_dirty2_close_hdp0_diu_sr
    {M p q t sr b₁ c₁ xb u0 Dm : ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hxb3 : 3 ≤ xb) (hDm3 : 3 ≤ Dm)
    (bf cf c_sw : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M) (hcswl : c_sw.length = M)
    (hbflex : List.Pairwise s5LexItems bf)
    (hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hbf0_inv : 4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨ (xb = 4 ∧ 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)))
    (hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2)
    (hc_O : ∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cf, 3 ≤ z.deg)) ∧
      s5ItemO it ≤ Dm)
    (hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it)
    (hc1_ge2_of_b0ge5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → 2 ≤ c₁)
    (hbf_lt : ∀ w ∈ bf, w.dF < Dm - 2)
    (hDm_le_u0 : Dm ≤ 3 + u0)
    (iw : Fin M)
    (hiw_u1_max : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 ∧
      (it.u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 → it.dF ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).dF))
    (hiw_ge_u0 : u0 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hcsw0_u1 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hmax_df_or_c0ge5 : (∀ it ∈ c_sw, 3 ≤ it.deg → it.u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 →
        it.dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) ∨
      (c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg))
    (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (hms_df : s5ItemsDF c_sw = s5ItemsDF cf)
    (hms_u1 : s5ItemsU1 c_sw = s5ItemsU1 cf)
    (eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di' ebi' eci' : List ℕ)
    (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1)
    (hdi'_sum : di'.sum = sr)
    (hb0e : 3 + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0e : 3 + ec0 = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hpt' : ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then 0 else 0) + ebi'[i]'(hebl'.symm ▸ hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then 0 else 0) + eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg)
    (hebt' : eb0 + ebi'.sum = c₁) (hect' : ec0 + eci'.sum = b₁)
    (u : Fin (M - 1))
    (hu_gt : (t - M) + q - 1 < 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF) +
      (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)))
    (hdiu_sr : di'[u.val]'(hdil'.symm ▸ u.isLt) = sr) :
    sr = 0 ∧ 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg < (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
  have hdi_oth0 : ∀ v : Fin (M - 1), v ≠ u → di'[v.val]'(hdil'.symm ▸ v.isLt) = 0 := fun v hvu => by
    have hs : di'.sum = ∑ j : Fin (M - 1), di'[j.val]'(hdil'.symm ▸ j.isLt) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil']); intro r hr _; simp
    rw [hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiu_sr] at hdi'_sum
    have hzero : ∑ j ∈ Finset.univ.erase u, di'[j.val]'(hdil'.symm ▸ j.isLt) = 0 := by clear * - hdi'_sum; omega
    exact Finset.sum_eq_zero_iff.mp hzero v (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ _⟩)
  have heb_oth_ge : (M - 2) * (xb - 2) ≤ ∑ j ∈ Finset.univ.erase u, ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
    have hpt_o : ∀ j ∈ Finset.univ.erase u, xb - 2 ≤ ebi'[j.val]'(hebl'.symm ▸ j.isLt) := fun j hj => by
      have h1 := (hpt' j.val j.isLt).1; simp only [ite_self, add_zero] at h1
      have h0 := hdi_oth0 j (Finset.ne_of_mem_erase hj)
      have hge := hbf_ge _ (List.getElem_mem (l := bf) (n := j.val + 1) (by clear * - j hbfl; omega))
      clear * - h1 h0 hge; omega
    have hs := Finset.sum_le_sum hpt_o
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    exact hs
  have hsp_eb : ebi'.sum = ebi'[u.val]'(hebl'.symm ▸ u.isLt) + ∑ j ∈ Finset.univ.erase u, ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
    have h1 : ebi'.sum = ∑ j : Fin (M - 1), ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl']); intro r hr _; simp
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hpt_u := hpt' u.val u.isLt; simp only [ite_self, add_zero] at hpt_u
  -- Check case: bf[0].deg = 4, or sr >= 1, or bf[u+1].deg = bf[0].deg!
  by_cases h5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg
  · have hc1_2 := hc1_ge2_of_b0ge5 h5
    have heb0_2 : 2 ≤ eb0 := by clear * - hb0e h5; omega
    have hbu_le0 := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    have hcu_xb2 := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
    have hec_b1 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ b₁ := by
      have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect'; omega
    have hBu_le_B0 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
        (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := fun heq => by
      have hlex := list_pairwise_getElem hbflex (i := 0) (j := u.val + 1) (Nat.zero_lt_succ u.val) (by clear * - u hbfl; omega)
      dsimp only [s5LexItems] at hlex; clear * - hlex heq; omega
    -- Check if (sr = 0 ∧ bf[u+1].deg < bf[0].deg) fails:
    by_cases hcond : sr = 0 ∧ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg < (bf[0]'(s5_lt0_len hbfl hM3)).deg
    · exact ⟨hcond.1, h5, hcond.2⟩
    · exfalso
      -- Either sr >= 1 OR bf[u+1].deg = bf[0].deg!
      -- Verify 1 + Bu + Cu + eb_u + ec_u <= (t - M) + q - 1 directly.
      have h3qt : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) := by
        clear * - hsum_f hpq hqt hM3; omega
      have h2qt : 2 * ((t - M) + q - 1) ≥ M + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by
        clear * - hsum_f hpq hqt hMt1 hM3; omega
      -- Derive: if bf[u+1].deg = bf[0].deg then 2 * Bu <= DF(bf); if sr >= 1 then eb_u + ec_u drops!
      have hB_pair : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf :=
        s5h_map_sum_pair_le S5Item.dF bf (by clear * - hM3 hbfl; omega) (by clear * - u hbfl; omega)
      have hC_pair : (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by
        rw [← hms_df]; exact s5h_map_sum_pair_le S5Item.dF c_sw (by clear * - hM3 hcswl; omega) (by clear * - u hcswl; omega)
      have hU1_pair : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 ≤ s5ItemsU1 cf := by
        rw [← hms_u1]; exact s5h_map_sum_pair_le s5ItemU1 c_sw (by clear * - hM3 hcswl; omega) (by clear * - u hcswl; omega)
      have hBu_lt := hbf_lt _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hsp0 := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
      have hspu := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
      have hOu : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤ Dm := by
        by_cases h0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0; · rw [h0]; exact Nat.zero_le _
        · exact (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h0; omega)).2.2
      have hM2_xb : xb - 2 ≤ (M - 2) * (xb - 2) := Nat.le_mul_of_pos_left _ (by clear * - hM3; omega)
      have heb_ub1 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + (xb - 2) + eb0 ≤ c₁ := by
        clear * - hsp_eb heb_oth_ge hM2_xb hebt'; omega
      have heb_ub2 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + sr ≤ eb0 + 1 := by
        clear * - hpt_u hdiu_sr hb0e hbu_le0; omega
      have hec_ub_xb : eci'[u.val]'(hecl'.symm ▸ u.isLt) + sr ≤ xb := by
        clear * - hpt_u hdiu_sr hcu_xb2; omega
      -- When c_sw[u+1].deg = xb + 2 and sr = 0, c_sw[u+1] has O = 0 (since 0 < O implies deg <= 4 or xb = 4, deg = 5).
      -- So Cu = Cu_u1 <= w_u1 <= C0 -> Cu <= C0!!
      -- AND if c_sw[u+1].deg <= xb + 1, then eci'[u] + sr <= xb - 1!!
      have hec_or_Cu : (eci'[u.val]'(hecl'.symm ▸ u.isLt) + sr ≤ xb - 1) ∨
          ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) := by
        by_cases hle1 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg ≤ xb + 1
        · exact Or.inl (by clear * - hpt_u hdiu_sr hle1; omega)
        · right; have heq2 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = xb + 2 := by clear * - hcu_xb2 hle1; omega
          have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by
            by_contra h; have := (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h; omega)).2.1
            rcases this with h4 | ⟨hxb4, h5, _⟩
            · clear * - heq2 hxb3 h4; omega
            · clear * - heq2 hxb4 h5; omega
          have hu1_le := (hiw_u1_max _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - heq2 hxb3; omega)).1
          rw [← hcsw0_u1] at hu1_le; clear * - hspu hsp0 hO0 hu1_le; omega
      have hDm_w : Dm ≤ 3 + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 := by clear * - hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega
      have hw_le_C0 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by clear * - hsp0; omega
      have hCu_le_u1Dm : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 + Dm := by clear * - hspu hOu; omega
      -- Rewrite all inequalities with ZERO Nat subtractions & abstract compound terms to plain Nat variables!
      let QT := (t - M) + q - 1
      have hu_gt' : QT ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) := by dsimp only [QT]; clear * - hu_gt; omega
      have h3qt' : M + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) ≤ 3 * QT + 1 := by dsimp only [QT]; clear * - h3qt hM3; omega
      have hBu_le_DFb : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := by clear * - hB_pair; omega
      have hBu_lt' : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 3 ≤ Dm := by clear * - hBu_lt hDm3; omega
      have hCap_df' : 3 * Dm ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf + 2 := by clear * - hCap_df hDm3; omega
      have heb_sum_c1 : 2 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + sr + xb ≤ c₁ + 3 := by clear * - heb_ub1 heb_ub2 hxb3; omega
      have heb_c1_2 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + xb ≤ c₁ := by clear * - heb_ub1 heb0_2 hxb3; omega
      -- Pre-combine 3*hu_gt' + h3qt' into a single core inequality (eliminating QT!)
      have hcore3 : M + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) ≤
          3 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
            ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) + 1 := by
        clear * - h3qt' hu_gt'; omega
      rcases hec_or_Cu with hec_xb1 | hCu_le_C0
      · have hec_xb1' : eci'[u.val]'(hecl'.symm ▸ u.isLt) + sr + 1 ≤ xb := by clear * - hec_xb1 hxb3; omega
        by_cases hsame : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg = (bf[0]'(s5_lt0_len hbfl hM3)).deg
        · have hBuB0 := hBu_le_B0 hsame
          have h2Bu : 2 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := by clear * - hB_pair hBuB0; omega
          have heb_ec_1 : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 1 + xb ≤ 2 * b₁ + 2 * c₁ + 3 := by
            clear * - heb_c1_2 heb_sum_c1 hec_xb1' hec_b1; omega
          by_cases h3 : 3 ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg
          · have hu1_le := (hiw_u1_max _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h3).1
            rw [← hcsw0_u1] at hu1_le
            by_cases heq : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1
            · rcases hmax_df_or_c0ge5 with hmax | ⟨_, hc5⟩
              · have hCuC0 := hmax _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)) h3 heq
                have h2Cu : 2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by clear * - hC_pair hCuC0; omega
                clear * - hcore3 h2Bu h2Cu heb_ec_1 hM3 hxb3; omega
              · have hec0_2 : 2 ≤ ec0 := by clear * - hc0e hc5; omega
                have hec_b1' : eci'[u.val]'(hecl'.symm ▸ u.isLt) + 2 ≤ b₁ := by
                  have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect' hec0_2; omega
                have hCu_C0 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + 3 := by
                  clear * - hCu_le_u1Dm heq hDm_w hw_le_C0; omega
                have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * s5ItemsDF cf + 3 := by
                  clear * - hC_pair hCu_C0; omega
                have heb_ec_1b : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 3 + xb ≤ 2 * b₁ + 2 * c₁ + 3 := by
                  clear * - heb_c1_2 heb_sum_c1 hec_xb1' hec_b1 hec_b1'; omega
                clear * - hcore3 h2Bu h3Cu heb_ec_1b hM3 hxb3; omega
            · have hCu_C0 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 1 ≤ 2 * (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + 3 := by
                clear * - hCu_le_u1Dm hu1_le heq hDm_w hw_le_C0; omega
              have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 1 ≤ 2 * s5ItemsDF cf + 3 := by
                clear * - hC_pair hCu_C0; omega
              clear * - hcore3 h2Bu h3Cu heb_ec_1 hM3 hxb3; omega
          · have h2 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 := by have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))); clear * - this h3; omega
            have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by clear * - hpt_u h2; omega
            have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by by_contra h; have := (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h; omega)).1; clear * - this h2; omega
            have hCu_le_w1 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 + 1 := by
              have hu1_d2 := hcf_d2_u1 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h2; clear * - hspu hO0 hu1_d2 hiw_ge_u0 hcsw0_u1; omega
            have h2Cu1 : 2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf + 1 := by
              clear * - hC_pair hCu_le_w1 hw_le_C0; omega
            have h2core : 2 * M + 4 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) ≤
                6 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
                  ebi'[u.val]'(hebl'.symm ▸ u.isLt)) + 2 := by
              clear * - hcore3 hec0'; omega
            clear * - h2core h2Bu h2Cu1 heb_sum_c1 hM3 hb1 hxb3; omega
        · have hsr1 : 1 ≤ sr := by clear * - hcond hsame hbu_le0; omega
          have heb_ub2' : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + sr ≤ eb0 := by
            clear * - hpt_u hdiu_sr hb0e hbu_le0 hsame; omega
          have heb_sum_c1' : 2 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + sr + xb ≤ c₁ + 2 := by clear * - heb_ub1 heb_ub2' hxb3; omega
          by_cases h3 : 3 ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg
          · have hu1_le := (hiw_u1_max _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h3).1
            rw [← hcsw0_u1] at hu1_le
            by_cases heq : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1
            · rcases hmax_df_or_c0ge5 with hmax | ⟨_, hc5⟩
              · have hCuC0 := hmax _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)) h3 heq
                have h2Cu : 2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by clear * - hC_pair hCuC0; omega
                have hBu_C0 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by
                  clear * - hBu_lt' hDm_w hw_le_C0; omega
                have h3B_3C : 3 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤
                    2 * s5ItemsDF bf + 2 * s5ItemsDF cf := by
                  clear * - hBu_le_DFb hC_pair h2Cu hBu_C0; omega
                have heb_ec_2a : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 1 + 2 * sr + xb ≤ 2 * b₁ + 2 * c₁ + 2 := by
                  clear * - heb_c1_2 heb_sum_c1' hec_xb1' hec_b1; omega
                clear * - hcore3 h3B_3C heb_ec_2a hsr1 hM3 hxb3; omega
              · have hec0_2 : 2 ≤ ec0 := by clear * - hc0e hc5; omega
                have hec_b1' : eci'[u.val]'(hecl'.symm ▸ u.isLt) + 2 ≤ b₁ := by
                  have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect' hec0_2; omega
                -- Exact Farkas certificate (×4): 2*hcore3 + 4*hBu_le_DFb + 4*hC_pair + hU1_pair + 2*hBu_lt' + 4*hDm_w + hub_c + 4*hw_le_C0 + hM3 + hxb3 + 3*heb_sum_c1' + 2*hec_xb1' + 4*hec_b1' + 4*hsr1 + 2*hCu_le_u1Dm + heq
                have hA1 : 6 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 6 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 6 ≤
                    4 * s5ItemsDF bf + 4 * s5ItemsDF cf + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 + 12 := by
                  clear * - hBu_le_DFb hC_pair hBu_lt' hDm_w hw_le_C0 hCu_le_u1Dm heq; omega
                have hA2 : 6 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 6 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + sr ≤
                    4 * s5ItemsDF bf + 4 * s5ItemsDF cf + M + c₁ + 3 := by
                  clear * - hA1 hU1_pair hub_c; omega
                have hA3 : 6 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 6 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 5 * sr + xb + 10 ≤ 4 * b₁ + 3 * c₁ + 6 := by
                  clear * - heb_sum_c1' hec_xb1' hec_b1'; omega
                clear * - hcore3 hA2 hA3 hsr1 hM3 hxb3; omega
            · -- 2c: exact Farkas (×2): hcore3 + 3*hBu_le_DFb + 2*hC_pair + hDm_w + hub_b + heb_c1_2 + hec_b1 + 2*hw_le_C0 + heb_sum_c1' + 2*hec_xb1' + 2*hsr1 + hCu_le_u1Dm + hu1_le/heq
              have hB1 : 3 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
                  sr + 4 ≤ 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + M + b₁ + 3 := by
                have hC_step : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 1 ≤ 2 * s5ItemsDF cf + 3 := by
                  clear * - hC_pair hCu_le_u1Dm hu1_le heq hDm_w hw_le_C0; omega
                clear * - hBu_le_DFb hub_b hC_step; omega
              have hB2 : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 3 * sr + 2 ≤ b₁ + 2 * c₁ + 2 := by
                clear * - heb_c1_2 heb_sum_c1' hec_xb1' hec_b1; omega
              clear * - hcore3 hB1 hB2 hsr1; omega
          · have h2 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 := by have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))); clear * - this h3; omega
            have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by clear * - hpt_u h2; omega
            have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by by_contra h; have := (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h; omega)).1; clear * - this h2; omega
            have hCu_le_w1 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 + 1 := by
              have hu1_d2 := hcf_d2_u1 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h2; clear * - hspu hO0 hu1_d2 hiw_ge_u0 hcsw0_u1; omega
            have h2Cu1 : 2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf + 1 := by
              clear * - hC_pair hCu_le_w1 hw_le_C0; omega
            have hB1 : 12 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 12 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 3 * sr + 18 ≤
                6 * s5ItemsDF bf + 6 * s5ItemsDF cf + 3 * M + 3 * b₁ + 3 * Dm + 6 := by
              clear * - hBu_le_DFb h2Cu1 hBu_lt' hub_b; omega
            have hB2 : 12 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 6 * sr + 6 * xb ≤ 6 * c₁ + 12 := by
              clear * - heb_sum_c1'; omega
            have hB3 : 12 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 12 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 3 * sr + 12 ≤
                7 * s5ItemsDF bf + 7 * s5ItemsDF cf + 3 * M + 4 * b₁ + c₁ + 2 := by clear * - hB1 hCap_df'; omega
            clear * - hcore3 hec0' hB3 hB2 hsr1 hM3 hb1 hxb3; omega
      · have h2Cu : 2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by clear * - hC_pair hCu_le_C0; omega
        have hBu_C0 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by
          clear * - hBu_lt' hDm_w hw_le_C0; omega
        have h3B_3C : 3 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤
            2 * s5ItemsDF bf + 2 * s5ItemsDF cf := by
          clear * - hBu_le_DFb hC_pair h2Cu hBu_C0; omega
        have heb_ec_3 : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + xb ≤ 2 * b₁ + 2 * c₁ + 3 := by
          clear * - heb_c1_2 heb_sum_c1 hec_ub_xb hec_b1; omega
        clear * - hcore3 h3B_3C heb_ec_3 hM3 hxb3; omega
  · -- bf[0].deg = 4 (all bf = 4, xb = 4, 1 <= B0): eb_u <= 2, ec_u <= 4, eb_oth >= 2*(M-2) >= 2, and eb0 = 1.
    exfalso
    have hxb4 : xb = 4 := (hbf0_inv.2.resolve_left h5).1
    have hB01 : 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := (hbf0_inv.2.resolve_left h5).2
    have hbu4 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg = 4 := by
      have h1 := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have h2 := hbf_ge _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      clear * - h1 h2 h5 hxb4; omega
    have h3qt : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) := by clear * - hsum_f hpq hqt hM3; omega
    have h2qt : 2 * ((t - M) + q - 1) ≥ M + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by clear * - hsum_f hpq hqt hMt1 hM3; omega
    have hBuB0 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := by
      have hlex := list_pairwise_getElem hbflex (i := 0) (j := u.val + 1) (Nat.zero_lt_succ u.val) (by clear * - u hbfl; omega)
      have hb04 : (bf[0]'(s5_lt0_len hbfl hM3)).deg = 4 := by clear * - hbf0_inv h5; omega
      dsimp only [s5LexItems] at hlex; clear * - hlex hbu4 hb04; omega
    have hB_pair : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf :=
        s5h_map_sum_pair_le S5Item.dF bf (by clear * - hM3 hbfl; omega) (by clear * - u hbfl; omega)
    have hC_pair : (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by
        rw [← hms_df]; exact s5h_map_sum_pair_le S5Item.dF c_sw (by clear * - hM3 hcswl; omega) (by clear * - u hcswl; omega)
    have heb_c1 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 3 ≤ c₁ := by
      have h1 : 2 ≤ (M - 2) * (xb - 2) := by rw [hxb4]; clear * - hM3; omega
      have heb0_1 : 1 ≤ eb0 := by clear * - hb0e hbf0_inv; omega
      clear * - hsp_eb heb_oth_ge h1 hebt' heb0_1; omega
    have heb_le2 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ 2 := by clear * - hpt_u hbu4; omega
    have hec_le4 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ 4 := by
      have := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
      clear * - this hpt_u hxb4; omega
    have hec_b1 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ b₁ := by
      have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect'; omega
    have hBu_lt := hbf_lt _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
    have hsp0 := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
    have hspu := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
    have hOu : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤ Dm := by
      by_cases h0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0; · rw [h0]; exact Nat.zero_le _
      · exact (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h0; omega)).2.2
    have hCu_ub : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm := by
      by_cases h3 : 3 ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg
      · have h1 := (hiw_u1_max _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h3).1; rw [← hcsw0_u1] at h1; clear * - hspu hsp0 h1 hOu; omega
      · have h2 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 := by have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))); clear * - this h3; omega
        have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by by_contra h; have := (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h; omega)).1; clear * - this h2; omega
        have h1 := hcf_d2_u1 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h2; clear * - hspu hsp0 hO0 h1 hiw_ge_u0 hcsw0_u1 hDm3; omega
    -- If ec_u = 4 then c_sw[u+1].deg = 6 -> O = 0 -> Cu <= C0! If ec_u <= 3 then eb_u + ec_u <= 5 and c1 >= eb_u + 3!
    by_cases hec4 : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 4
    · have hdeg6 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 6 := by
        have := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))); clear * - this hpt_u hec4 hxb4; omega
      have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by
        by_contra h; have := (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h; omega)).2.1
        rcases this with h4 | ⟨_, h5, _⟩
        · clear * - hdeg6 h4; omega
        · clear * - hdeg6 h5; omega
      have h1 := (hiw_u1_max _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - hdeg6; omega)).1; rw [← hcsw0_u1] at h1
      have h2Bu : 2 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := by clear * - hB_pair hBuB0; omega
      have h2Cu : 2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by clear * - hC_pair hsp0 hspu hO0 h1; omega
      have hBu_lt' : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 3 ≤ Dm := by clear * - hBu_lt hDm3; omega
      have hCap_df' : 3 * Dm ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf + 2 := by clear * - hCap_df hDm3; omega
      have hcore3 : M + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) ≤
          3 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
            ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) + 1 := by
        clear * - h3qt hu_gt hM3; omega
      have h3Bu : 3 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 1 ≤ 2 * s5ItemsDF bf := by
        clear * - h2Bu hB_pair hB01; omega
      have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * s5ItemsDF cf := by
        clear * - h2Cu; omega
      have h3eb : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 4 ≤ 2 * c₁ := by
        clear * - heb_c1 heb_le2; omega
      have h3ec : 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ 2 * b₁ + 4 := by
        clear * - hec_b1 hec_le4; omega
      clear * - hcore3 h3Bu h3Cu h3eb h3ec hM3; omega
    · have hec_le3 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ 3 := by clear * - hec_le4 hec4; omega
      have h2Bu : 2 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := by clear * - hB_pair hBuB0; omega
      have hcore3 : M + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) ≤
          3 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
            ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) + 1 := by
        clear * - h3qt hu_gt hM3; omega
      have h3Bu : 3 * (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + 1 ≤ 2 * s5ItemsDF bf := by
        clear * - h2Bu hB_pair hB01; omega
      have hDm_C0 : Dm ≤ 3 + (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by
        clear * - hDm_le_u0 hiw_ge_u0 hcsw0_u1 hsp0; omega
      have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * s5ItemsDF cf + 3 := by
        clear * - hC_pair hCu_ub hDm_C0; omega
      have h3eb : 3 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 4 ≤ 2 * c₁ := by
        clear * - heb_c1 heb_le2; omega
      have h3ec : 3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ 2 * b₁ + 3 := by
        clear * - hec_b1 hec_le3; omega
      clear * - hcore3 h3Bu h3Cu h3eb h3ec hM3; omega


private lemma s5_dirty2_close_hdp0_swap_v {M p q t b₁ c₁ xb Dm : ℕ}
    (hM3 : 3 ≤ M) (hpq : p ≤ q) (hqt : q ≤ t) (hxb3 : 3 ≤ xb)
    (bf cf c_sw : List S5Item) (hbfl : bf.length = M) (hcswl : c_sw.length = M)
    (_hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2)
    (hc_O : ∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧ s5ItemO it ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it)
    (hDm_le_u0 : Dm ≤ 3 + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1)
    (hiw_u1_max : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).u1)
    (hcf_d2_u1_sw : ∀ it ∈ cf, it.deg = 2 → it.u1 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 + 1)
    (hmax_df_or_c0ge5 : (∀ it ∈ c_sw, 3 ≤ it.deg → it.u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 → it.dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) ∨
      (c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg))
    (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (hms_df : s5ItemsDF c_sw = s5ItemsDF cf)
    (ec0 : ℕ) (ebi' eci' : List ℕ) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1)
    (hc0e : 3 + ec0 = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hect' : ec0 + eci'.sum = b₁)
    (heci'_eq : ∀ i (hi : i < M - 1), eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg - 2)
    (u v : Fin (M - 1))
    (hu_gt : (t - M) + q - 1 < 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF) +
      (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)))
    (hpb : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF ≤ s5ItemsDF bf)
    (hpeb : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + ebi'[v.val]'(hebl'.symm ▸ v.isLt) + 2 ≤ c₁)
    (_hpeb_sum : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + 2 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ c₁)
    (hbu_ge : xb - 2 ≤ ebi'[u.val]'(hebl'.symm ▸ u.isLt)) :
    1 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF) +
      (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1 := by
  have hC_pair : (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ s5ItemsDF cf := by
    rw [← hms_df]; exact s5h_map_sum_pair_le S5Item.dF c_sw (by clear * - hM3 hcswl; omega) (by clear * - u hcswl; omega)
  have h3qt : 3 * ((t - M) + q - 1) ≥ M - 1 + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) := by clear * - hsum_f hpq hqt hM3; omega
  have hec_b1 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ b₁ := by
    have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect'; omega
  have hsp0 := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
  have hspu := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
  have hOu : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤ Dm := by
    by_cases h0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0; · rw [h0]; exact Nat.zero_le _
    · exact (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h0; omega)).2
  have hec_xb2 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ xb := by
    have := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
    rw [heci'_eq u.val u.isLt]; clear * - this; omega
  have hw_le_C0 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by clear * - hsp0; omega
  have hCu_le_u1Dm : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 + Dm := by clear * - hspu hOu; omega
  have h2B : 2 * (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ 2 * s5ItemsDF bf := by
    clear * - hpb; omega
  by_contra hlt_v
  have hcore3_v : M + 2 * (s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁) ≤
      2 * ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
        ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
      ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF +
        ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) + 1 := by
    clear * - h3qt hu_gt hlt_v hM3; omega
  by_cases h3 : 3 ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg
  · have hu1_le := hiw_u1_max _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h3
    by_cases heq : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1
    · rcases hmax_df_or_c0ge5 with hmax | ⟨_, hc5⟩
      · have hCuC0 := hmax _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)) h3 heq
        have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * s5ItemsDF cf := by
          clear * - hC_pair hCuC0; omega
        have hE : 2 * ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) +
            3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 2 ≤ 2 * b₁ + 2 * c₁ := by
          clear * - hpeb hec_b1 hec_xb2 hbu_ge hxb3; omega
        clear * - hcore3_v h2B h3Cu hE hM3; omega
      · have hec0_2 : 2 ≤ ec0 := by clear * - hc0e hc5; omega
        have hec_b1' : eci'[u.val]'(hecl'.symm ▸ u.isLt) + 2 ≤ b₁ := by
          have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect' hec0_2; omega
        have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * s5ItemsDF cf + 3 := by
          clear * - hC_pair hCu_le_u1Dm heq hDm_le_u0 hw_le_C0; omega
        have hE : 2 * ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) +
            3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 6 ≤ 2 * b₁ + 2 * c₁ := by
          clear * - hpeb hec_b1' hec_xb2 hbu_ge hxb3; omega
        clear * - hcore3_v h2B h3Cu hE hM3; omega
    · have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + 1 ≤ 2 * s5ItemsDF cf + 3 := by
        clear * - hC_pair hCu_le_u1Dm hu1_le heq hDm_le_u0 hw_le_C0; omega
      have hE : 2 * ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) +
          3 * eci'[u.val]'(hecl'.symm ▸ u.isLt) + 1 ≤ 2 * b₁ + 2 * c₁ := by
        clear * - hpeb hec_b1 hec_xb2 hbu_ge hxb3; omega
      clear * - hcore3_v h2B h3Cu hE hM3; omega
  · have h2 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 := by have := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))); clear * - this h3; omega
    have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by rw [heci'_eq u.val u.isLt]; clear * - h2; omega
    have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by by_contra h; have := (hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - h; omega)).1; clear * - this h2; omega
    have hCu_le_w1 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 + 1 := by
      have hu1_d2 := hcf_d2_u1_sw _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) h2; clear * - hspu hO0 hu1_d2; omega
    have h3Cu : 3 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ 2 * s5ItemsDF cf + 2 := by
      clear * - hC_pair hCu_le_w1 hw_le_C0; omega
    have hE : 2 * ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 4 ≤ 2 * c₁ := by
      clear * - hpeb; omega
    clear * - hcore3_v hec0' h2B h3Cu hE hM3; omega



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


/-- Universal F3-A low-regime Dm >= 3 box theta-certificate producer. -/
def H1 : Prop :=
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

/-- Universal F3-A low-regime Dm >= 3 (on_c / bswap) theta-certificate producer. -/
def H2 : Prop :=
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


private lemma s5_box_bridge_cert [Fact H1] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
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
  have hHbox : H1 := Fact.out
  dsimp only [H1] at hHbox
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

private lemma s5_originA1_F3_box_core [Fact H1] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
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

private lemma s5_F3A_box_core_W0pos [Fact H1] {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 u0_box W0_box : ℕ}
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


private lemma s5_dmge3_bridge_cert [Fact H2] {d M p q t sr b₁ c₁ Dm : ℕ}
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
  have hH3 : H2 := Fact.out
  dsimp only [H2] at hH3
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

private lemma s5_F3A_terminal_Dmge3_on_c [Fact H2] {d M p q t sr b₁ c₁ Dm : ℕ}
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

private lemma s5_F3A_terminal_Dmge3_bswap [Fact H2] {d M p q t sr b₁ c₁ Dm : ℕ}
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


variable [Fact H1] [Fact H2]


omit [Fact H2] in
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
omit [Fact H2] in
private lemma s5_dirty2_close_hdp0
    {d M p q t sr b₁ c₁ xb u0 Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm3 : 3 ≤ Dm)
    (bf cf c_sw : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M) (hcswl : c_sw.length = M)
    (hbflex : List.Pairwise s5LexItems bf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hbf0_inv : 4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨ (xb = 4 ∧ 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)))
    (hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O : ∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cf, 3 ≤ z.deg)) ∧
      s5ItemO it ≤ Dm)
    (hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hb3 : ∀ it ∈ bf, 3 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (_hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hc1_ge2_of_b0ge5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → 2 ≤ c₁)
    (hbf_lt : ∀ w ∈ bf, w.dF < Dm - 2)
    (hDm_le_u0 : Dm ≤ 3 + u0)
    (iw : Fin M)
    (hiw_u1_max : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 ∧
      (it.u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 → it.dF ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).dF))
    (hiw_ge_u0 : u0 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item))
    (_hcsw0_3 : 3 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hcsw0_u1 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hmax_df_or_c0ge5 : (∀ it ∈ c_sw, 3 ≤ it.deg → it.u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 →
        it.dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) ∨
      (c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg))
    (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (_hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf)
    (_hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf)
    (_hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf)
    (hms_df : s5ItemsDF c_sw = s5ItemsDF cf)
    (hms_ds : s5ItemsDS c_sw = s5ItemsDS cf)
    (hms_u1 : s5ItemsU1 c_sw = s5ItemsU1 cf)
    (hcsw_sum : (c_sw.map S5Item.deg).sum = (cf.map S5Item.deg).sum)
    (hna3' : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hO_dom : ∀ u : Fin (M - 1),
      ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
        ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 ∧
          s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 ∧
          2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1)) ∧
      (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
        s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤
          s5ItemO (c_sw[0]'(s5_lt0_len hcswl hM3)) +
          (max (Dm - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1) - (Dm - 2)) + Dm))
    (d00 ds de eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0e : 3 + d00 + de + ec0 = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg)
    (_hebt : eb0 + ebi.sum = c₁) (_hect : ec0 + eci.sum = b₁)
    (_hne : 0 < ds → 0 < de → js ≠ je)
    (_hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0)
    (_hM4_info : M ≠ 3 → 0 < d00 + ds + de → de = 0 ∧
      (c_sw ≠ cf → (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = u0 → 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → d00 = 0 → 1 ≤ eb0 + ec0))
    (hdp0 : d00 + ds + de = 0) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hcost_arith := s5_dirty2_close_cost_arith hM3 hpq hqt hMt1 hb1 hc1 hDm3 bf cf c_sw hbfl hcfl hcswl
    hbf0_inv hc2 hb_dom hc_sp hc1_ge2_of_b0ge5 hbf_lt hDm_le_u0 iw hiw_u1_max hiw_ge_u0 hc_O hcf_d2_u1
    hCap0_pair.1 hCap_df hsum_f hub_b hub_c hcswms hcsw0_u1 hmax_df_or_c0ge5
  have hgold_alloc := s5_dirty2_close_gold_alloc c₁ hM3 bf hbfl hb3 hb_dom hub_b
  have hCap0 := hCap0_pair.1
  have hd00z : d00 = 0 := by clear * - hdp0; omega
  have hdsz : ds = 0 := by clear * - hdp0; omega
  have hdez : de = 0 := by clear * - hdp0; omega
  have hdi_sum : di.sum = sr := by clear * - hdt hdp0; omega
  have hdi_le : ∀ i (hi : i < M - 1), di[i]'(hdil.symm ▸ hi) ≤
      min ((bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg - 2) ((c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg - 2) := fun i hi => by
    have h1 := hpt i hi; simp [hdsz, hdez] at h1; clear * - h1; omega
  rcases s5_alloc_balance_dint sr bf c_sw di hM3 hbfl hcswl hb2 (fun it hit => hc2 it (hcsw_sub it hit)) hdil hdi_sum hdi_le le_rfl with
    ⟨di', hdil', hdi'_sum, hdi'_le, hbal⟩
  obtain ⟨ebi', hebi'_def⟩ : ∃ L : List ℕ, L = List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2 - di'[i.val]'(hdil'.symm ▸ i.isLt)) := ⟨_, rfl⟩
  obtain ⟨eci', heci'_def⟩ : ∃ L : List ℕ, L = List.ofFn (fun i : Fin (M - 1) => (c_sw[i.val + 1]'(s5_lt_succ_len hcswl i.isLt)).deg - 2 - di'[i.val]'(hdil'.symm ▸ i.isLt)) := ⟨_, rfl⟩
  have hebl' : ebi'.length = M - 1 := by rw [hebi'_def]; simp
  have hecl' : eci'.length = M - 1 := by rw [heci'_def]; simp
  have hpt' : ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then 0 else 0) + ebi'[i]'(hebl'.symm ▸ hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then 0 else 0) + eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg := fun i hi => by
    have h1 := hdi'_le i hi; have hb_i := hb2 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
    have hc_i := hc2 _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := i + 1) (by clear * - hi hcswl; omega)))
    simp only [hebi'_def, heci'_def, List.getElem_ofFn, ite_self, add_zero]; clear * - h1 hb_i hc_i; omega
  have hebt' : eb0 + ebi'.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) bf.tail di' ebi' 0 0 (by simp [hbfl]) hdil' hebl' (by clear * - hM3; omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt' i hi).1)
    have hsp : (bf.map S5Item.deg).sum = (bf[0]'(s5_lt0_len hbfl hM3)).deg + (bf.tail.map S5Item.deg).sum :=
      s5h_deg_sum_cons0 bf (by clear * - hM3 hbfl; omega)
    clear * - ht hsp hb0e hd00z hdsz hdi'_sum hs1 hM3; omega
  have hect' : ec0 + eci'.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_sw.tail di' eci' 0 0 (by simp [hcswl]) hdil' hecl' (by clear * - hM3; omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt' i hi).2)
    have hsp : (c_sw.map S5Item.deg).sum = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg + (c_sw.tail.map S5Item.deg).sum :=
      s5h_deg_sum_cons0 c_sw (by clear * - hM3 hcswl; omega)
    clear * - ht hsp hc0e hd00z hdez hdi'_sum hs1 hs2 hcsw_sum hM3; omega
  have hDm_hub_ok : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨
      (Dm - 2 ≤ (eb0 + ec0) + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∧
        (Dm - 1 ≤ (eb0 + ec0) + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨
          ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
            1 ≤ (ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt)) +
              (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF + (c_sw[u1.val + 1]'(s5_lt_succ_len hcswl u1.isLt)).u1 ∧
            1 ≤ (ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt)) +
              (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF + (c_sw[u2.val + 1]'(s5_lt_succ_len hcswl u2.isLt)).u1)) := by
    rcases hbf0_inv.2 with h5 | ⟨_, hB01⟩
    · right; have heb0_2 : 2 ≤ eb0 := by clear * - hb0e hd00z hdsz h5; omega
      exact ⟨by clear * - heb0_2 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega, Or.inl (by clear * - heb0_2 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega)⟩
    · left; clear * - hB01 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega
  -- Check hcost_leB on (bf, c_sw, di', ebi', eci')!
  by_cases hall_cost : ∀ u : Fin (M - 1),
      1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1
  · rw [← hcswms]
    exact s5_F3A_dmge3_close_alloc (d := d) (d_00 := 0) (d_start := 0) (d_end := 0) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw hbfl hcswl
        hbf_all (fun it hit => hcf_all it (hcsw_sub it hit)) hbf_op1 (fun it hit => hcf_ops it (hcsw_sub it hit))
        hbf_d2
        (by rw [hms_u1]; have h1 := hCap0_pair.1
            have h2 := hCap0_pair.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
              (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
            clear * - h1 h2; omega)
        (by rw [hms_df]; exact hCap_df)
        (by rw [hms_df]; exact hDm_ex) hO_dom (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbf0_inv.1))))) (Or.inl hb_dom) hub_b hna3' js je di' ebi' eci'
        hdil' hebl' hecl' hDm_hub_ok (by clear * - hdi'_sum; omega) (by clear * - hb0e hd00z hdsz; omega)
        (by clear * - hc0e hd00z hdez; omega) hpt' hebt' hect' (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
        (by rw [hms_df]; exact hsum_f) hall_cost (by rw [hms_ds]; exact hd)
  · -- A slot u failed hcost_leB! Prove sr = 0 and swap c_sw[u+1] ↔ c_sw[v+1] for v != u!
    push Not at hall_cost; rcases hall_cost with ⟨u, hu_gt⟩
    have hEtot_eq : (∑ j : Fin (M - 1), (((bf[j.val + 1]'(s5_lt_succ_len hbfl j.isLt)).deg - 2 - di'[j.val]'(hdil'.symm ▸ j.isLt)) +
        ((c_sw[j.val + 1]'(s5_lt_succ_len hcswl j.isLt)).deg - 2 - di'[j.val]'(hdil'.symm ▸ j.isLt)))) = ebi'.sum + eci'.sum := by
      rw [Finset.sum_add_distrib]
      have h1 : ebi'.sum = ∑ j : Fin (M - 1), ((bf[j.val + 1]'(s5_lt_succ_len hbfl j.isLt)).deg - 2 - di'[j.val]'(hdil'.symm ▸ j.isLt)) := by
        rw [hebi'_def, List.sum_ofFn]
      have h2 : eci'.sum = ∑ j : Fin (M - 1), ((c_sw[j.val + 1]'(s5_lt_succ_len hcswl j.isLt)).deg - 2 - di'[j.val]'(hdil'.symm ▸ j.isLt)) := by
        rw [heci'_def, List.sum_ofFn]
      rw [h1, h2]
    have hbal_u := hbal u.val u.isLt; dsimp only at hbal_u; rw [hEtot_eq] at hbal_u
    have heb_u_eq : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2 - di'[u.val]'(hdil'.symm ▸ u.isLt) = ebi'[u.val]'(hebl'.symm ▸ u.isLt) := by
      simp [hebi'_def]
    have hec_u_eq : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg - 2 - di'[u.val]'(hdil'.symm ▸ u.isLt) = eci'[u.val]'(hecl'.symm ▸ u.isLt) := by
      simp [heci'_def]
    rw [heb_u_eq, hec_u_eq] at hbal_u
    have hsr0 : sr = 0 ∧ 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
        (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg < (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
      rcases hbal_u with hle_bal | hebu0 | hecu0 | hdiu_sr
      · exfalso
        have hok := hcost_arith c_sw hcswl hcswms rfl (ebi'[u.val]'(hebl'.symm ▸ u.isLt)) (eci'[u.val]'(hecl'.symm ▸ u.isLt)) u
          (by have := (hpt' u.val u.isLt).1; clear * - this; omega)
          (by have := (hpt' u.val u.isLt).2; clear * - this; omega) ?_
        · clear * - hok hu_gt; omega
        · by_cases h5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg
          · have heb0_2 : 2 ≤ eb0 := by clear * - hb0e hd00z hdsz h5; omega
            by_cases hA : c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg
            · have hec0_2 : 2 ≤ ec0 := by clear * - hc0e hd00z hdez hA; omega
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, hA.2, by clear * - hle_bal hebt' hect' heb0_2 hec0_2; omega,
                by have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
                   have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega))
                   clear * - h1 h2 hebt' hect' heb0_2 hec0_2; omega⟩)))
            · exact Or.inr (Or.inr (Or.inl ⟨h5, hA, by clear * - hle_bal hebt' hect' heb0_2; omega,
                by have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
                   have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega))
                   clear * - h1 h2 hebt' hect' heb0_2; omega⟩))
          · have hB01 : 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := (hbf0_inv.2.resolve_left h5).2
            have heb0_1 : 1 ≤ eb0 := by clear * - hb0e hd00z hdsz hbf0_inv; omega
            have hbu4 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg ≤ 4 := by
              have h1 := hb_dom _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
              clear * - h1 h5; omega
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hB01, by clear * - hle_bal hebt' hect' heb0_1; omega,
              by have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
                 have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega))
                 clear * - h1 h2 hebt' hect' heb0_1; omega,
              by have := (hpt' u.val u.isLt).1; clear * - this hbu4; omega⟩)))
      · exfalso
        have hpt_u := hpt' u.val u.isLt; simp only [ite_self, add_zero] at hpt_u
        have hdi_b : di'[u.val]'(hdil'.symm ▸ u.isLt) = (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg - 2 := by
          clear * - hpt_u hebu0; omega
        have hbu_ge := hbf_ge _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
        have hcu_le := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
        have hec_le2 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ 2 := by clear * - hpt_u hdi_b hbu_ge hcu_le; omega
        have hec_b1 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ b₁ := by
          have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect'; omega
        have hok := hcost_arith c_sw hcswl hcswms rfl (ebi'[u.val]'(hebl'.symm ▸ u.isLt)) (eci'[u.val]'(hecl'.symm ▸ u.isLt)) u
          (by clear * - hpt_u; omega) (by clear * - hpt_u; omega) (Or.inr (Or.inl ⟨hebu0, hec_b1, ?_⟩))
        · clear * - hok hu_gt; omega
        · by_cases hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0
          · exact Or.inr ⟨hec_le2, Or.inl hO0⟩
          · have hOp := hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - hO0; omega)
            rcases hOp.2.1 with h4 | ⟨hxb4, h5, hO2, _⟩
            · exact Or.inl (by clear * - hpt_u hdi_b hbu_ge h4 hxb3; omega)
            · exact Or.inl (by clear * - hpt_u hdi_b hbu_ge hxb4 h5; omega)
      · exfalso
        have hpt_u := hpt' u.val u.isLt; simp only [ite_self, add_zero] at hpt_u
        have hgold := hgold_alloc 0 0 0 eb0 je di' ebi' hdil' hebl' (by clear * - hdi'_sum; omega)
          (by clear * - hb0e hd00z hdsz; omega) (fun i hi => by simpa using (hpt' i hi).1) hebt' u
        have heb_c1 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ c₁ := by
          have := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega)); clear * - this hebt'; omega
        have hok := hcost_arith c_sw hcswl hcswms rfl (ebi'[u.val]'(hebl'.symm ▸ u.isLt)) (eci'[u.val]'(hecl'.symm ▸ u.isLt)) u
          (by clear * - hpt_u; omega) (by clear * - hpt_u; omega) (Or.inl ⟨hecu0, hgold, heb_c1⟩)
        clear * - hok hu_gt; omega
      · exact s5_dirty2_close_hdp0_diu_sr hM3 hpq hqt hMt1 hb1 hxb3 hDm3 bf cf c_sw hbfl hcfl hcswl
          hbflex hbf_ge hbf0_inv hcf_le hc_O hcf_d2_u1 hCap_df hsum_f hub_b hub_c hc2 hb_dom hc_sp
          hc1_ge2_of_b0ge5 hbf_lt hDm_le_u0 iw hiw_u1_max hiw_ge_u0 hcsw0_u1 hmax_df_or_c0ge5
          hcsw_sub hms_df hms_u1 eb0 ec0 js je di' ebi' eci' hdil' hebl' hecl' hdi'_sum
          (by clear * - hb0e hd00z hdsz; omega) (by clear * - hc0e hd00z hdez; omega)
          hpt' hebt' hect' u hu_gt hdiu_sr
    -- Now sr = 0, 5 <= bf[0].deg, bf[u+1].deg < bf[0].deg! Pick v != u and swap c_sw[u+1] ↔ c_sw[v+1]!
    rcases hsr0 with ⟨hsr_eq0, hbf5, hbu_lt0⟩
    have hv_ex : ∃ v : Fin (M - 1), v ≠ u := by
      by_cases hu0 : u.val = 0
      · exact ⟨⟨1, by clear * - hM3; omega⟩, fun h => by have := congrArg Fin.val h; simp [hu0] at this⟩
      · exact ⟨⟨0, by clear * - hM3; omega⟩, fun h => hu0 (congrArg Fin.val h).symm⟩
    rcases hv_ex with ⟨v, hvu⟩
    let c_sw2 := c_sw.swap (u.val + 1) (v.val + 1)
    have hcsw2_l : c_sw2.length = M := by simp [c_sw2, hcswl]
    have hcsw2_ms : (c_sw2 : Multiset S5Item) = (c_sw : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm c_sw (u.val + 1) (v.val + 1))
    have hcsw2_cf : (c_sw2 : Multiset S5Item) = (cf : Multiset S5Item) := hcsw2_ms.trans hcswms
    have hcsw2_0 : c_sw2[0]'(by clear * - hM3 hcsw2_l; omega) = c_sw[0]'(s5_lt0_len hcswl hM3) :=
      List.getElem_swap_of_ne (Nat.zero_ne_add_one u.val) (Nat.zero_ne_add_one v.val) (by rw [List.length_swap, hcswl]; clear * - hM3; omega)
    have hcsw2_u : c_sw2[u.val + 1]'(by clear * - u hcsw2_l; omega) = c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt) := by
      dsimp only [c_sw2]; rw [List.getElem_swap_left (by rw [List.length_swap, hcswl]; clear * - u; omega), dif_pos (by clear * - v hcswl; omega)]
    have hcsw2_v : c_sw2[v.val + 1]'(by clear * - v hcsw2_l; omega) = c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt) := by
      dsimp only [c_sw2]; rw [List.getElem_swap_right (by rw [List.length_swap, hcswl]; clear * - v; omega), dif_pos (by clear * - u hcswl; omega)]
    have hcsw2_o : ∀ k (hk : k < M), k ≠ u.val + 1 → k ≠ v.val + 1 →
        c_sw2[k]'(by clear * - hk hcsw2_l; omega) = c_sw[k]'(by clear * - hk hcswl; omega) := fun k hk hku hkv =>
      List.getElem_swap_of_ne hku hkv (by rw [List.length_swap, hcswl]; exact hk)
    let di0 := List.replicate (M - 1) 0
    let ebi0 := List.ofFn (fun i : Fin (M - 1) => (bf[i.val + 1]'(s5_lt_succ_len hbfl i.isLt)).deg - 2)
    let eci0 := List.ofFn (fun i : Fin (M - 1) => (c_sw2[i.val + 1]'(by clear * - i hcsw2_l; omega)).deg - 2)
    have hdi0_sum : di0.sum = 0 := by simp [di0]
    have hdi'_zero : ∀ i (hi : i < M - 1), di'[i]'(hdil'.symm ▸ hi) = 0 := fun i hi => by
      have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := i) (by clear * - hi hdil'; omega)); clear * - this hdi'_sum hsr_eq0; omega
    have hebi0_eq : ∀ i (hi : i < M - 1), ebi0[i]'(by simp [ebi0]; exact hi) = ebi'[i]'(hebl'.symm ▸ hi) := fun i hi => by
      simp [ebi0, hebi'_def, hdi'_zero i hi]
    have heci'_eq : ∀ i (hi : i < M - 1), eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg - 2 := fun i hi => by
      simp [heci'_def, hdi'_zero i hi]
    have hpt0 : ∀ i (hi : i < M - 1),
        2 + di0[i]'(by simp [di0]; exact hi) + (if i = je.val then 0 else 0) + ebi0[i]'(by simp [ebi0]; exact hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di0[i]'(by simp [di0]; exact hi) + (if i = js.val then 0 else 0) + eci0[i]'(by simp [eci0]; exact hi) = (c_sw2[i + 1]'(by clear * - hi hcsw2_l; omega)).deg := fun i hi => by
      have hb_i := hb2 _ (List.getElem_mem (l := bf) (n := i + 1) (by clear * - hi hbfl; omega))
      have hc_i := hc2 _ (hcsw_sub _ (Multiset.mem_coe.mp (hcsw2_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := c_sw2) (n := i + 1) (by clear * - hi hcsw2_l; omega)))))
      simp only [di0, ebi0, eci0, List.getElem_replicate, List.getElem_ofFn, ite_self, add_zero]; clear * - hb_i hc_i; omega
    have hebt0 : eb0 + ebi0.sum = c₁ := by
      have heq : ebi0 = ebi' := by apply List.ext_getElem (by simp [ebi0, hebl']); intro i hi _; exact hebi0_eq i (by simp [ebi0] at hi; exact hi)
      rw [heq]; exact hebt'
    have hect0 : ec0 + eci0.sum = b₁ := by
      have hsw_c : (c_sw2.map S5Item.deg).sum = (c_sw.map S5Item.deg).sum := by
        simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw2_ms
      have ht := s5_sum_tail_deg_eq (M - 1) c_sw2.tail di0 eci0 0 0 (by simp [hcsw2_l]) (by simp [di0]) (by simp [eci0]) (by clear * - hM3; omega)
        (fun i hi => by simpa [List.getElem_tail] using (hpt0 i hi).2)
      have hsp : (c_sw2.map S5Item.deg).sum = (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)).deg + (c_sw2.tail.map S5Item.deg).sum :=
        s5h_deg_sum_cons0 c_sw2 (by clear * - hM3 hcsw2_l; omega)
      rw [hcsw2_0] at hsp
      have hsum_c : (c_sw2.map S5Item.deg).sum = 2 * M + 1 + sr + b₁ := by clear * - hsw_c hcsw_sum hs1 hs2; omega
      have htail_c : (c_sw2.tail.map S5Item.deg).sum = 2 * (M - 1) + eci0.sum := by clear * - ht hdi0_sum; omega
      clear * - hsum_c htail_c hsp hc0e hd00z hdez hM3 hsr_eq0; omega
    have hcost2 : ∀ k : Fin (M - 1),
        1 + ((bf[k.val + 1]'(s5_lt_succ_len hbfl k.isLt)).dF + (c_sw2[k.val + 1]'(by clear * - k hcsw2_l; omega)).dF) +
          (ebi0[k.val]'(by simp [ebi0]) + eci0[k.val]'(by simp [eci0])) ≤ (t - M) + q - 1 := fun k => by
      have h2qt : 2 * ((t - M) + q - 1) ≥ M + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by clear * - hsum_f hpq hqt hMt1 hM3; omega
      have heb0_2 : 2 ≤ eb0 := by clear * - hb0e hd00z hdsz hbf5; omega
      have hpair_eb : ∀ a b : Fin (M - 1), a ≠ b → ebi'[a.val]'(hebl'.symm ▸ a.isLt) + ebi'[b.val]'(hebl'.symm ▸ b.isLt) + eb0 ≤ c₁ := fun a b hab => by
        have h1 : ebi'.sum = ∑ j : Fin (M - 1), ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl']); intro r hr _; simp
        have h2 := Finset.sum_le_sum_of_subset (f := fun j : Fin (M - 1) => ebi'[j.val]'(hebl'.symm ▸ j.isLt)) (Finset.subset_univ ({a, b} : Finset (Fin (M - 1))))
        rw [Finset.sum_pair hab, ← h1] at h2; clear * - h2 hebt'; omega
      have hpair_ec : ∀ a b : Fin (M - 1), a ≠ b → eci'[a.val]'(hecl'.symm ▸ a.isLt) + eci'[b.val]'(hecl'.symm ▸ b.isLt) ≤ b₁ := fun a b hab => by
        have h1 : eci'.sum = ∑ j : Fin (M - 1), eci'[j.val]'(hecl'.symm ▸ j.isLt) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl']); intro r hr _; simp
        have h2 := Finset.sum_le_sum_of_subset (f := fun j : Fin (M - 1) => eci'[j.val]'(hecl'.symm ▸ j.isLt)) (Finset.subset_univ ({a, b} : Finset (Fin (M - 1))))
        rw [Finset.sum_pair hab, ← h1] at h2; clear * - h2 hect'; omega
      have hpair_b : ∀ a b : Fin (M - 1), a ≠ b →
          (bf[a.val + 1]'(s5_lt_succ_len hbfl a.isLt)).dF + (bf[b.val + 1]'(s5_lt_succ_len hbfl b.isLt)).dF ≤ s5ItemsDF bf := fun a b hab => by
        have h1 : s5ItemsDF bf = ∑ j : Fin M, (bf[j.val]'(by clear * - j hbfl; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro r hr _; simp
        have hne' : (⟨a.val + 1, by clear * - a; omega⟩ : Fin M) ≠ ⟨b.val + 1, by clear * - b; omega⟩ := fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
        have h2 := Finset.sum_le_sum_of_subset (f := fun j : Fin M => (bf[j.val]'(by clear * - j hbfl; omega)).dF) (Finset.subset_univ ({⟨a.val + 1, by clear * - a; omega⟩, ⟨b.val + 1, by clear * - b; omega⟩} : Finset (Fin M)))
        rw [Finset.sum_pair hne', ← h1] at h2; exact h2
      have hpair_c : ∀ a b : Fin (M - 1), a ≠ b →
          (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + (c_sw[a.val + 1]'(s5_lt_succ_len hcswl a.isLt)).dF +
            (c_sw[b.val + 1]'(s5_lt_succ_len hcswl b.isLt)).dF ≤ s5ItemsDF cf := fun a b hab => by
        have h1 : s5ItemsDF cf = ∑ j : Fin M, (c_sw[j.val]'(by clear * - j hcswl; omega)).dF := by
          rw [← hms_df]; dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcswl]); intro r hr _; simp
        have ha0 : (⟨0, by clear * - hM3; omega⟩ : Fin M) ≠ ⟨a.val + 1, by clear * - a; omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have hb0 : (⟨0, by clear * - hM3; omega⟩ : Fin M) ≠ ⟨b.val + 1, by clear * - b; omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
        have hab' : (⟨a.val + 1, by clear * - a; omega⟩ : Fin M) ≠ ⟨b.val + 1, by clear * - b; omega⟩ := fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
        have h2 := Finset.sum_le_sum_of_subset (f := fun j : Fin M => (c_sw[j.val]'(by clear * - j hcswl; omega)).dF)
          (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨a.val + 1, by clear * - a; omega⟩, ⟨b.val + 1, by clear * - b; omega⟩} : Finset (Fin M)))
        rw [Finset.sum_insert (by simp [ha0, hb0]), Finset.sum_pair hab', ← h1] at h2; dsimp only at h2; clear * - h2; omega
      by_cases hku : k = u
      · subst k; rw [hebi0_eq u.val u.isLt, hcsw2_u]
        have heci0_u : eci0[u.val]'(by simp [eci0]) = eci'[v.val]'(hecl'.symm ▸ v.isLt) := by
          simp [eci0, hcsw2_u, heci'_eq v.val v.isLt]
        rw [heci0_u]
        have hpc := hpair_c u v hvu.symm; have hpec := hpair_ec u v hvu.symm
        have heb_lt : ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ eb0 := by
          have h1 := (hpt' u.val u.isLt).1; have h0 := hdi'_zero u.val u.isLt; clear * - h1 h0 hb0e hd00z hdsz hbu_lt0; omega
        have hpeb := hpair_eb u v hvu.symm
        have hbv_ge : xb - 2 ≤ ebi'[v.val]'(hebl'.symm ▸ v.isLt) := by
          have h1 := (hpt' v.val v.isLt).1; simp only [ite_self, add_zero] at h1
          have h0 := hdi'_zero v.val v.isLt
          have h2 := hbf_ge _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega))
          clear * - h1 h0 h2; omega
        have hBu_le : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := by
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))); exact this
        have hBu_lt := hbf_lt _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
        have hsp0 := hc_sp _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
        have hBu_C0 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF := by
          clear * - hBu_lt hDm_le_u0 hiw_ge_u0 hcsw0_u1 hsp0; omega
        have h2eb : 2 * ebi'[u.val]'(hebl'.symm ▸ u.isLt) + 1 ≤ c₁ := by
          clear * - hpeb heb_lt hbv_ge hxb3; omega
        clear * - hu_gt h2qt hpc hpec h2eb hBu_le hBu_C0 hM3; omega
      · by_cases hkv : k = v
        · subst k; rw [hebi0_eq v.val v.isLt, hcsw2_v]
          have heci0_v : eci0[v.val]'(by simp [eci0]) = eci'[u.val]'(hecl'.symm ▸ u.isLt) := by
            simp [eci0, hcsw2_v, heci'_eq u.val u.isLt]
          rw [heci0_v]
          have hpb := hpair_b u v hvu.symm; have hpeb := hpair_eb u v hvu.symm
          have heb_lt : ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ eb0 := by
            have h1 := (hpt' u.val u.isLt).1; simp only [ite_self, add_zero] at h1
            have h0 := hdi'_zero u.val u.isLt; clear * - h1 h0 hb0e hd00z hdsz hbu_lt0; omega
          have hbu_ge : xb - 2 ≤ ebi'[u.val]'(hebl'.symm ▸ u.isLt) := by
            have h1 := (hpt' u.val u.isLt).1; simp only [ite_self, add_zero] at h1
            have h0 := hdi'_zero u.val u.isLt
            have h2 := hbf_ge _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
            clear * - h1 h0 h2; omega
          exact s5_dirty2_close_hdp0_swap_v (Dm := Dm) hM3 hpq hqt hxb3 bf cf c_sw hbfl hcswl
            hbf_ge hcf_le (fun it hit h0 => ⟨(hc_O it hit h0).1, (hc_O it hit h0).2.2⟩) hsum_f hc2 hc_sp
            (by clear * - hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega)
            (fun it hit h3 => by have := (hiw_u1_max it hit h3).1; rw [← hcsw0_u1] at this; exact this)
            (fun it hit h2 => by have := hcf_d2_u1 it hit h2; clear * - this hiw_ge_u0 hcsw0_u1; omega)
            hmax_df_or_c0ge5 hcsw_sub hms_df ec0 ebi' eci' hebl' hecl'
            (by clear * - hc0e hd00z hdez; omega) hect' heci'_eq u v hu_gt hpb
            (by clear * - hpeb heb0_2; omega) (by clear * - hpeb heb_lt; omega) hbu_ge
        · -- k != u and k != v: disjoint from u, so (lhs_k + lhs_u <= 2 + DF_b + DF_c + b1 + c1 - 2 <= 2 * rhs)!
          rw [hebi0_eq k.val k.isLt, hcsw2_o (k.val + 1) (by clear * - k; omega) (fun h => hku (Fin.ext (by clear * - h; omega))) (fun h => hkv (Fin.ext (by clear * - h; omega)))]
          have heci0_k : eci0[k.val]'(by simp [eci0]) = eci'[k.val]'(hecl'.symm ▸ k.isLt) := by
            simp only [eci0, List.getElem_ofFn, hcsw2_o (k.val + 1) (by clear * - k; omega) (fun h => hku (Fin.ext (by clear * - h; omega))) (fun h => hkv (Fin.ext (by clear * - h; omega)))]
            exact (heci'_eq k.val k.isLt).symm
          rw [heci0_k]
          have hpb := hpair_b u k (Ne.symm hku); have hpc := hpair_c u k (Ne.symm hku)
          have hpeb := hpair_eb u k (Ne.symm hku); have hpec := hpair_ec u k (Ne.symm hku)
          clear * - hu_gt h2qt hpb hpc hpeb hpec heb0_2 hM3; omega
    have hO_dom2 : ∀ k : Fin (M - 1),
        ((c_sw2[k.val + 1]'(by clear * - k hcsw2_l; omega)).dF ≤ (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)).dF + Dm ∨
          ((c_sw2[k.val + 1]'(by clear * - k hcsw2_l; omega)).deg = 2 ∧
            s5ItemO (c_sw2[k.val + 1]'(by clear * - k hcsw2_l; omega)) = 0 ∧
            2 * (c_sw2[k.val + 1]'(by clear * - k hcsw2_l; omega)).dF + Dm ≤ s5ItemsDF c_sw2 + 1)) ∧
        (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
          s5ItemO (c_sw2[k.val + 1]'(by clear * - k hcsw2_l; omega)) ≤
            s5ItemO (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)) +
            (max (Dm - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)).u1) - (Dm - 2)) + Dm) := fun k => by
      rw [hcsw2_0, show s5ItemsDF c_sw2 = s5ItemsDF c_sw from congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcsw2_ms]
      by_cases hku : k = u; · subst k; rw [hcsw2_u]; exact hO_dom v
      · by_cases hkv : k = v; · subst k; rw [hcsw2_v]; exact hO_dom u
        · rw [hcsw2_o (k.val + 1) (by clear * - k; omega) (fun h => hku (Fin.ext (by clear * - h; omega))) (fun h => hkv (Fin.ext (by clear * - h; omega)))]; exact hO_dom k
    have hDm_hub2 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)).u1 ∨
        (Dm - 2 ≤ (eb0 + ec0) + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)).u1 ∧
          (Dm - 1 ≤ (eb0 + ec0) + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw2[0]'(by clear * - hM3 hcsw2_l; omega)).u1 ∨
            ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
              1 ≤ (ebi0[u1.val]'(by simp [ebi0]) + eci0[u1.val]'(by simp [eci0])) +
                (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF + (c_sw2[u1.val + 1]'(by clear * - u1 hcsw2_l; omega)).u1 ∧
              1 ≤ (ebi0[u2.val]'(by simp [ebi0]) + eci0[u2.val]'(by simp [eci0])) +
                (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF + (c_sw2[u2.val + 1]'(by clear * - u2 hcsw2_l; omega)).u1)) := by
      rw [hcsw2_0]; have heb0_2 : 2 ≤ eb0 := by clear * - hb0e hd00z hdsz hbf5; omega
      exact Or.inr ⟨by clear * - heb0_2 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega, Or.inl (by clear * - heb0_2 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega)⟩
    have hms2_c : s5ItemsCMs c_sw2 = s5ItemsCMs cf := by simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it : S5Item => it.deg + it.dbc)) hcsw2_cf
    have hms2_be : s5ItemsBExt c_sw2 = s5ItemsBExt cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcsw2_cf
    have hms2_ce : s5ItemsCExt c_sw2 = s5ItemsCExt cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcsw2_cf
    have hms2_df : s5ItemsDF c_sw2 = s5ItemsDF cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcsw2_cf
    have hms2_ds : s5ItemsDS c_sw2 = s5ItemsDS cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcsw2_cf
    have hms2_u1 : s5ItemsU1 c_sw2 = s5ItemsU1 cf := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcsw2_cf
    have hna3_2 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw2, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf5; omega
    rw [← hcsw2_cf]; exact s5_F3A_dmge3_close_alloc (d := d) (d_00 := 0) (d_start := 0) (d_end := 0) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw2 hbfl hcsw2_l
        hbf_all (fun it hit => hcf_all it (Multiset.mem_coe.mp (hcsw2_cf ▸ Multiset.mem_coe.mpr hit)))
        hbf_op1 (fun it hit => hcf_ops it (Multiset.mem_coe.mp (hcsw2_cf ▸ Multiset.mem_coe.mpr hit)))
        hbf_d2
        (by rw [hms2_u1]; have h1 := hCap0_pair.1
            have h2 := hCap0_pair.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
              (Multiset.mem_coe.mp (hcsw2_cf ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := c_sw2) (n := 0) (by clear * - hM3 hcsw2_l; omega))))
            clear * - h1 h2; omega)
        (by rw [hms2_df]; exact hCap_df)
        (by rw [hms2_df]; exact hDm_ex) hO_dom2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbf0_inv.1))))) (Or.inl hb_dom) hub_b hna3_2 js je di0 ebi0 eci0
        (by simp [di0]) (by simp [ebi0]) (by simp [eci0]) hDm_hub2 (by clear * - hdi0_sum hsr_eq0; omega)
        (by clear * - hb0e hd00z hdsz; omega) (by rw [hcsw2_0]; clear * - hc0e hd00z hdez; omega)
        hpt0 hebt0 hect0 (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0)) (by rw [hms2_df]; exact hsum_f) hcost2
        (by rw [hms2_ds]; exact hd)

omit [Fact H2] in
private lemma s5_dirty2_close_hdp_pos
    {d M p q t sr b₁ c₁ xb u0 Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm3 : 3 ≤ Dm)
    (bf cf c_sw : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M) (hcswl : c_sw.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hbf0_inv : 4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨ (xb = 4 ∧ 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)))
    (hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O : ∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cf, 3 ≤ z.deg)) ∧
      s5ItemO it ≤ Dm)
    (hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (_hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (_hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hb3 : ∀ it ∈ bf, 3 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hc1_ge2_of_b0ge5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → 2 ≤ c₁)
    (hbf_lt : ∀ w ∈ bf, w.dF < Dm - 2)
    (hDm_le_u0 : Dm ≤ 3 + u0)
    (iw : Fin M)
    (hiw_u1_max : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 ∧
      (it.u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 → it.dF ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).dF))
    (hiw_ge_u0 : u0 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item))
    (_hcsw0_3 : 3 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hcsw0_u1 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
    (hmax_df_or_c0ge5 : (∀ it ∈ c_sw, 3 ≤ it.deg → it.u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 →
        it.dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) ∨
      (c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg))
    (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf)
    (hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf)
    (hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf)
    (hms_df : s5ItemsDF c_sw = s5ItemsDF cf)
    (hms_ds : s5ItemsDS c_sw = s5ItemsDS cf)
    (hms_u1 : s5ItemsU1 c_sw = s5ItemsU1 cf)
    (hcsw_sum : (c_sw.map S5Item.deg).sum = (cf.map S5Item.deg).sum)
    (hna3' : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hO_dom : ∀ u : Fin (M - 1),
      ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
        ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 ∧
          s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 ∧
          2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1)) ∧
      (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
        s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤
          s5ItemO (c_sw[0]'(s5_lt0_len hcswl hM3)) +
          (max (Dm - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1) - (Dm - 2)) + Dm))
    (d00 ds de eb0 ec0 : ℕ) (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0e : 3 + d00 + de + ec0 = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hne : 0 < ds → 0 < de → js ≠ je)
    (hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0)
    (hM4_info : M ≠ 3 → 0 < d00 + ds + de → de = 0 ∧
      (c_sw ≠ cf → (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = u0 → 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → d00 = 0 → 1 ≤ eb0 + ec0))
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hdp0 : ¬ (d00 + ds + de = 0)) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hcost_arith := s5_dirty2_close_cost_arith hM3 hpq hqt hMt1 hb1 hc1 hDm3 bf cf c_sw hbfl hcfl hcswl
    hbf0_inv hc2 hb_dom hc_sp hc1_ge2_of_b0ge5 hbf_lt hDm_le_u0 iw hiw_u1_max hiw_ge_u0 hc_O hcf_d2_u1
    hCap0_pair.1 hCap_df hsum_f hub_b hub_c hcswms hcsw0_u1 hmax_df_or_c0ge5
  have hgold_alloc := s5_dirty2_close_gold_alloc c₁ hM3 bf hbfl hb3 hb_dom hub_b
  have hCap0 := hCap0_pair.1
  have hdp_pos : 0 < d00 + ds + de := by clear * - hdp0; omega
  -- Boost eb0 + ec0 >= 1 when needed (i.e. when Dm - 2 > B0 + c_sw[0].u1, which forces B0 = 0, 5 <= bf[0].deg, c_sw[0].u1 = u0)
  have hboost : ∃ (d00' ds' de' eb0' ec0' : ℕ) (js' je' : Fin (M - 1)) (di' ebi' eci' : List ℕ)
      (hdil_h : di'.length = M - 1) (hebl_h : ebi'.length = M - 1) (hecl_h : eci'.length = M - 1),
      d00' + ds' + de' + di'.sum = sr ∧
      3 + d00' + ds' + eb0' = (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      3 + d00' + de' + ec0' = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(by clear * - hi hdil_h; omega) + (if i = je'.val then de' else 0) + ebi'[i]'(by clear * - hi hebl_h; omega) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
        2 + di'[i]'(by clear * - hi hdil_h; omega) + (if i = js'.val then ds' else 0) + eci'[i]'(by clear * - hi hecl_h; omega) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg) ∧
      eb0' + ebi'.sum = c₁ ∧ ec0' + eci'.sum = b₁ ∧
      (0 < ds' → 0 < de' → js' ≠ je') ∧
      (0 < d00' + ds' + de' → ∀ i (hi : i < M - 1), ebi'[i]'(by clear * - hi hebl_h; omega) = 0 ∨ eci'[i]'(by clear * - hi hecl_h; omega) = 0) ∧
      (∀ i (hi : i < M - 1), ebi'[i]'(by clear * - hi hebl_h; omega) = 0 ∨ eci'[i]'(by clear * - hi hecl_h; omega) = 0) ∧
      (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨
        1 ≤ eb0' + ec0') := by
    by_cases hdone : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨ 1 ≤ eb0 + ec0
    · exact ⟨d00, ds, de, eb0, ec0, js, je, di, ebi, eci, hdil, hebl, hecl,
        hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hxor hdp_pos, hdone⟩
    · push Not at hdone; rcases hdone with ⟨hdm_gt, heb_ec0⟩
      have heb0z : eb0 = 0 := by clear * - heb_ec0; omega
      have hec0z : ec0 = 0 := by clear * - heb_ec0; omega
      have hB0z : (bf[0]'(s5_lt0_len hbfl hM3)).dF = 0 := by clear * - hdm_gt hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega
      have hu0_eq : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = u0 := by clear * - hdm_gt hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega
      have hbf5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := by
        rcases hbf0_inv.2 with h5 | ⟨_, h1⟩; { exact h5 }; { exfalso; clear * - h1 hB0z; omega }
      -- Check if we can trade ds -> d_int[js] (when 0 < ds and 1 <= ebi[js])
      by_cases htr_ds : 0 < ds ∧ 1 ≤ ebi[js.val]'(hebl.symm ▸ js.isLt)
      · have htr := s5_alloc_trade_ds_to_dint bf c_sw hM3 hbfl hcswl js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hxor
        let δ := min ds (ebi[js.val]'(hebl.symm ▸ js.isLt))
        have hδ1 : 1 ≤ δ := by dsimp only [δ]; clear * - htr_ds; omega
        exact ⟨d00, ds - δ, de, eb0 + δ, ec0, js, je, _, _, eci, htr.1, htr.2.1, hecl,
          htr.2.2.1, htr.2.2.2.1, hc0e, htr.2.2.2.2.1, htr.2.2.2.2.2.1, hect,
          htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.1,
          fun i hi => by rcases hxor hdp_pos i hi with h1 | h2; { left; have := htr.2.2.2.2.2.2.2.2 i hi; clear * - this h1; omega }; { exact Or.inr h2 },
          Or.inr (by clear * - hδ1; omega)⟩
      · -- Check if 0 < d00: find je' with 1 <= ebi[je'] (exists since eb0 = 0 and ebi.sum = c1 >= 1)!
        by_cases hd00_pos : 0 < d00
        · have hne_eb : ∃ k : Fin (M - 1), 1 ≤ ebi[k.val]'(hebl.symm ▸ k.isLt) := by
            by_contra hno
            have hz : ebi.sum = 0 := by
              have hof : ebi = List.ofFn (fun k : Fin (M - 1) => ebi[k.val]'(hebl.symm ▸ k.isLt)) := by
                apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
              rw [hof, List.sum_ofFn]
              apply Finset.sum_eq_zero; intro k _; by_contra hp; exact hno ⟨k, by clear * - hp; omega⟩
            clear * - hz hebt heb0z hc1; omega
          rcases hne_eb with ⟨k_eb, hk_pos⟩
          have hk_ne_js : 0 < ds → js ≠ k_eb := fun hds hEq => by subst hEq; exact htr_ds ⟨hds, hk_pos⟩
          by_cases hde0 : de = 0
          · have htr := s5_alloc_trade_d00_to_dend bf c_sw hM3 hbfl hcswl js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hxor k_eb (fun h => by clear * - h hde0; omega) hk_ne_js
            let δ := min d00 (ebi[k_eb.val]'(hebl.symm ▸ k_eb.isLt))
            have hδ1 : 1 ≤ δ := by dsimp only [δ]; clear * - hd00_pos hk_pos; omega
            exact ⟨d00 - δ, ds, de + δ, eb0 + δ, ec0, js, k_eb, di, _, eci, hdil, htr.1, hecl,
              htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, hect,
              htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.1,
              fun i hi => by rcases hxor hdp_pos i hi with h1 | h2; { left; have := htr.2.2.2.2.2.2.2.2 i hi; clear * - this h1; omega }; { exact Or.inr h2 },
              Or.inr (by clear * - hδ1; omega)⟩
          · -- de > 0 only happens when M = 3! Then M - 1 = 2, and if ds = 0 we can trade d00 -> d_start at any js' with 1 <= eci[js'] and js' != je!
            have hM3_eq : M = 3 := by by_contra hne3; exact hde0 (hM4_info hne3 hdp_pos).1
            -- Since M = 3, de > 0, and ebi[je] = 0? If 1 <= ebi[je], trade d00 -> de at je!
            by_cases hje_eb : 1 ≤ ebi[je.val]'(hebl.symm ▸ je.isLt)
            · have htr := s5_alloc_trade_d00_to_dend bf c_sw hM3 hbfl hcswl js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hxor je (fun _ => rfl) (fun hds => hne hds (by clear * - hde0; omega))
              let δ := min d00 (ebi[je.val]'(hebl.symm ▸ je.isLt))
              have hδ1 : 1 ≤ δ := by dsimp only [δ]; clear * - hd00_pos hje_eb; omega
              exact ⟨d00 - δ, ds, de + δ, eb0 + δ, ec0, js, je, di, _, eci, hdil, htr.1, hecl,
                htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, hect,
                htr.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.1,
                fun i hi => by rcases hxor hdp_pos i hi with h1 | h2; { left; have := htr.2.2.2.2.2.2.2.2 i hi; clear * - this h1; omega }; { exact Or.inr h2 },
                Or.inr (by clear * - hδ1; omega)⟩
            · -- ebi[je] = 0, and k_eb != je has ebi[k_eb] >= 1 -> by XOR, eci[k_eb] = 0 -> since eci.sum = b1 >= 1 and M = 3, eci[je] >= 1!
              -- Trade de -> d_int[je], increasing ec0 by min(de, eci[je]) >= 1.
              have hk_ne_je : k_eb ≠ je := fun h => by subst h; exact hje_eb hk_pos
              have hec_k0 : eci[k_eb.val]'(hecl.symm ▸ k_eb.isLt) = 0 :=
                (hxor hdp_pos k_eb.val k_eb.isLt).resolve_left (by clear * - hk_pos; omega)
              have hec_je_pos : 1 ≤ eci[je.val]'(hecl.symm ▸ je.isLt) := by
                have hsum : eci.sum = eci[je.val]'(hecl.symm ▸ je.isLt) + eci[k_eb.val]'(hecl.symm ▸ k_eb.isLt) := by
                  have h1 : eci.sum = ∑ i : Fin (M - 1), eci[i.val]'(hecl.symm ▸ i.isLt) := by
                    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
                  have huniv : (Finset.univ : Finset (Fin (M - 1))) = {je, k_eb} := by
                    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
                    have hx := x.isLt; have hje' := je.isLt; have hk' := k_eb.isLt
                    have hne' : je.val ≠ k_eb.val := fun h => hk_ne_je (Fin.ext h.symm)
                    by_cases h1' : x.val = je.val; · exact Or.inl (Fin.ext h1')
                    · exact Or.inr (Fin.ext (by clear * - hx hje' hk' hne' h1' hM3_eq; omega))
                  rw [h1, huniv, Finset.sum_pair hk_ne_je.symm]
                clear * - hsum hec_k0 hect hec0z hb1; omega
              -- Symmetric trade de -> d_int[je] increases ec0 by δ = min de eci[je] >= 1!
              let δ := min de (eci[je.val]'(hecl.symm ▸ je.isLt))
              have hδ1 : 1 ≤ δ := by dsimp only [δ]; clear * - hde0 hec_je_pos; omega
              have hδ_le1 : δ ≤ de := Nat.min_le_left _ _
              have hδ_le2 : δ ≤ eci[je.val]'(hecl.symm ▸ je.isLt) := Nat.min_le_right _ _
              let di' := di.set je.val (di[je.val]'(hdil.symm ▸ je.isLt) + δ)
              let eci' := eci.set je.val (eci[je.val]'(hecl.symm ▸ je.isLt) - δ)
              have hsum_set : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length) (val : ℕ), (L.set k val).sum + L[k]'hk = L.sum + val := by
                intro L; induction L with | nil => intro k hk; simp at hk | cons a r ihr =>
                  intro k hk val; cases k with | zero => simp; ac_rfl | succ j =>
                    simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
                    have := ihr j (by simp at hk; clear * - hk; omega) val; clear * - this; omega
              have hsd : di'.sum = di.sum + δ := by have := hsum_set di je.val (by clear * - je hdil; omega) (di[je.val]'(hdil.symm ▸ je.isLt) + δ); dsimp only [di']; clear * - this; omega
              have hse : eci'.sum + δ = eci.sum := by have := hsum_set eci je.val (by clear * - je hecl; omega) (eci[je.val]'(hecl.symm ▸ je.isLt) - δ); dsimp only [eci']; clear * - this hδ_le2; omega
              have hec_le : ∀ i (hi : i < M - 1), eci'[i]'(by simp [eci', hecl, hi]) ≤ eci[i]'(hecl.symm ▸ hi) := fun i hi => by
                dsimp only [eci']; by_cases h1 : i = je.val; · subst h1; rw [List.getElem_set_self]; clear * - hδ_le2; omega
                · rw [List.getElem_set_ne (Ne.symm h1)]
              refine ⟨d00, ds, de - δ, eb0, ec0 + δ, js, je, di', ebi, eci', by simp [di', hdil], hebl, by simp [eci', hecl],
                by clear * - hdt hsd hδ_le1; omega, hb0e, by clear * - hc0e hδ_le1; omega, fun i hi => ?_,
                hebt, by clear * - hect hse; omega, fun h1 h2 => hne h1 (by clear * - h2 hδ_le1; omega),
                fun _ i hi => by rcases hxor hdp_pos i hi with h1 | h2; { exact Or.inl h1 }; { right; have := hec_le i hi; clear * - this h2; omega },
                fun i hi => by rcases hxor hdp_pos i hi with h1 | h2; { exact Or.inl h1 }; { right; have := hec_le i hi; clear * - this h2; omega },
                Or.inr (by clear * - hδ1; omega)⟩
              have hpti := hpt i hi; dsimp only [di', eci']
              by_cases h1 : i = je.val
              · subst h1; rw [List.getElem_set_self, List.getElem_set_self, if_pos rfl]; rw [if_pos rfl] at hpti
                exact ⟨by clear * - hpti hδ_le1; omega, by clear * - hpti hδ_le2; omega⟩
              · rw [List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h1), if_neg h1]; rw [if_neg h1] at hpti; exact hpti
        · -- d00 = 0, eb0 = 0, ec0 = 0, ¬(0 < ds ∧ 1 <= ebi[js])!
          -- Since 3 + ds = bf[0].deg >= 5, we have 2 <= ds, so ebi[js] = 0!
          have hd00z : d00 = 0 := by clear * - hd00_pos; omega
          have hds2 : 2 ≤ ds := by clear * - hb0e hd00z heb0z hbf5; omega
          have heb_js0 : ebi[js.val]'(hebl.symm ▸ js.isLt) = 0 := by
            by_contra hp; exact htr_ds ⟨by clear * - hds2; omega, by clear * - hp; omega⟩
          by_cases hM3_eq : M = 3
          · -- M = 3, d00 = 0, ds >= 2, eb0 = ec0 = 0, ebi[js] = 0!
            -- Let other != js be the unique other index of Fin 2.
            have hsr_le_b1 : sr ≤ b₁ := by clear * - hsrb hM3_eq; omega
            have hsr_le_c1 : sr ≤ c₁ := by clear * - hsrc hM3_eq; omega
            have hoth_ex : ∃ oth : Fin (M - 1), oth ≠ js := by
              by_cases h0 : js.val = 0
              · exact ⟨⟨1, by clear * - hM3; omega⟩, fun h => by have := congrArg Fin.val h; simp [h0] at this⟩
              · exact ⟨⟨0, by clear * - hM3; omega⟩, fun h => h0 (congrArg Fin.val h).symm⟩
            rcases hoth_ex with ⟨oth, hoth_ne⟩
            have huniv : (Finset.univ : Finset (Fin (M - 1))) = {js, oth} := by
              ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
              have hx := x.isLt; have hjs' := js.isLt; have ho' := oth.isLt
              have hne' : js.val ≠ oth.val := fun h => hoth_ne (Fin.ext h.symm)
              by_cases h1 : x.val = js.val; · exact Or.inl (Fin.ext h1)
              · exact Or.inr (Fin.ext (by clear * - hx hjs' ho' hne' h1 hM3_eq; omega))
            have heb_sum : ebi.sum = ebi[js.val]'(hebl.symm ▸ js.isLt) + ebi[oth.val]'(hebl.symm ▸ oth.isLt) := by
              have h1 : ebi.sum = ∑ i : Fin (M - 1), ebi[i.val]'(hebl.symm ▸ i.isLt) := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
              rw [h1, huniv, Finset.sum_pair hoth_ne.symm]
            have hec_sum : eci.sum = eci[js.val]'(hecl.symm ▸ js.isLt) + eci[oth.val]'(hecl.symm ▸ oth.isLt) := by
              have h1 : eci.sum = ∑ i : Fin (M - 1), eci[i.val]'(hecl.symm ▸ i.isLt) := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
              rw [h1, huniv, Finset.sum_pair hoth_ne.symm]
            have hdi_sum : di.sum = di[js.val]'(hdil.symm ▸ js.isLt) + di[oth.val]'(hdil.symm ▸ oth.isLt) := by
              have h1 : di.sum = ∑ i : Fin (M - 1), di[i.val]'(hdil.symm ▸ i.isLt) := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
              rw [h1, huniv, Finset.sum_pair hoth_ne.symm]
            have heb_oth_pos : 1 ≤ ebi[oth.val]'(hebl.symm ▸ oth.isLt) := by clear * - heb_sum heb_js0 hebt heb0z hc1; omega
            have hec_oth0 : eci[oth.val]'(hecl.symm ▸ oth.isLt) = 0 :=
              (hxor hdp_pos oth.val oth.isLt).resolve_left (by clear * - heb_oth_pos; omega)
            have hec_js_eq : eci[js.val]'(hecl.symm ▸ js.isLt) = b₁ := by clear * - hec_sum hec_oth0 hect hec0z; omega
            have hpt_js := hpt js.val js.isLt; simp only [↓reduceIte] at hpt_js
            have hdi_js_ge : xb - 2 ≤ di[js.val]'(hdil.symm ▸ js.isLt) := by
              have hb_js := hbf_ge _ (List.getElem_mem (l := bf) (n := js.val + 1) (by clear * - js hbfl; omega))
              by_cases hde0 : de = 0
              · simp only [hde0, ite_self, add_zero] at hpt_js; clear * - hpt_js heb_js0 hb_js; omega
              · have hne' : js.val ≠ je.val := fun h => hne (by clear * - hds2; omega) (by clear * - hde0; omega) (Fin.ext h)
                rw [if_neg hne'] at hpt_js; clear * - hpt_js heb_js0 hb_js; omega
            have hc_js_le := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := js.val + 1) (by clear * - js hcswl; omega)))
            -- 2 + di[js] + ds + b1 = c_sw[js+1].deg <= xb + 2, while di[js] >= xb - 2, ds >= 2, b1 >= sr >= 2!
            -- LHS >= 2 + (xb - 2) + 2 + 2 = xb + 4 > xb + 2! CONTRADICTION!!
            exfalso; clear * - hpt_js hdi_js_ge hds2 hec_js_eq hsr_le_b1 hdt hc_js_le hxb3; omega
          · -- M >= 4, d00 = 0, de = 0 (by hM4_info), eb0 = ec0 = 0!
            exfalso
            rcases hM4_info hM3_eq hdp_pos with ⟨hdez, hsw_ge1⟩
            by_cases hsw_eq : c_sw = cf
            · -- If c_sw = cf, hpt_js gives c_sw[js+1] = 2 + di[js] + ds + ec_int[js] >= 4 > 3 = c_sw[0], contradicting hc_dom.
              have hc0_3 : (c_sw[0]'(s5_lt0_len hcswl hM3)).deg = 3 := by clear * - hc0e hd00z hdez hec0z; omega
              have hpt_js := hpt js.val js.isLt; simp only [↓reduceIte] at hpt_js
              have hle0 : (c_sw[js.val + 1]'(s5_lt_succ_len hcswl js.isLt)).deg ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg := by
                subst hsw_eq; exact hc_dom _ (List.getElem_mem _)
              clear * - hc0_3 hpt_js hds2 hle0; omega
            · have := hsw_ge1 hsw_eq hu0_eq hbf5 hd00z; clear * - this heb0z hec0z; omega
  rcases hboost with ⟨d00_b, ds_b, de_b, eb0_b, ec0_b, js', je', di_b, ebi', eci_b, hdil_b, hebl', hecl_b,
    hdt_b, hb0e', hc0e_b, hpt_b, hebt', hect_b, hne_b, hxor_b, hxor_all_b, hhub1_b⟩
  -- Trade `δe = min de_b eci_b[je']` from `de_b` into `di_b[je']`, ensuring `de' = 0 ∨ eci'[je'] = 0`.
  let δe := min de_b (eci_b[je'.val]'(by clear * - je' hecl_b; omega))
  have hδe1 : δe ≤ de_b := Nat.min_le_left _ _
  have hδe2 : δe ≤ eci_b[je'.val]'(by clear * - je' hecl_b; omega) := Nat.min_le_right _ _
  let d00' := d00_b; let ds' := ds_b; let de' := de_b - δe; let eb0' := eb0_b; let ec0' := ec0_b + δe
  let di' := di_b.set je'.val (di_b[je'.val]'(by clear * - je' hdil_b; omega) + δe)
  let eci' := eci_b.set je'.val (eci_b[je'.val]'(by clear * - je' hecl_b; omega) - δe)
  have hdil' : di'.length = M - 1 := by simp [di', hdil_b]
  have hecl' : eci'.length = M - 1 := by simp [eci', hecl_b]
  have hsum_set_e : ∀ (L : List ℕ) (k : ℕ) (hk : k < L.length) (val : ℕ), (L.set k val).sum + L[k]'hk = L.sum + val := by
    intro L; induction L with | nil => intro k hk; simp at hk | cons a r ihr =>
      intro k hk val; cases k with | zero => simp; ac_rfl | succ j =>
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
        have := ihr j (by simp at hk; clear * - hk; omega) val; clear * - this; omega
  have hsd_e : di'.sum = di_b.sum + δe := by
    have := hsum_set_e di_b je'.val (by clear * - je' hdil_b; omega) (di_b[je'.val]'(by clear * - je' hdil_b; omega) + δe)
    dsimp only [di']; clear * - this; omega
  have hse_e : eci'.sum + δe = eci_b.sum := by
    have := hsum_set_e eci_b je'.val (by clear * - je' hecl_b; omega) (eci_b[je'.val]'(by clear * - je' hecl_b; omega) - δe)
    dsimp only [eci']; clear * - this hδe2; omega
  have hdt' : d00' + ds' + de' + di'.sum = sr := by dsimp only [d00', ds', de']; clear * - hdt_b hsd_e hδe1; omega
  have hc0e' : 3 + d00' + de' + ec0' = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg := by dsimp only [d00', de', ec0']; clear * - hc0e_b hδe1; omega
  have hect' : ec0' + eci'.sum = b₁ := by dsimp only [ec0']; clear * - hect_b hse_e; omega
  have hne' : 0 < ds' → 0 < de' → js' ≠ je' := fun h1 h2 => hne_b h1 (by dsimp only [de'] at h2; clear * - h2 hδe1; omega)
  have hpt' : ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je'.val then de' else 0) + ebi'[i]'(hebl'.symm ▸ hi) = (bf[i + 1]'(s5_lt_succ_len hbfl hi)).deg ∧
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js'.val then ds' else 0) + eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_lt_succ_len hcswl hi)).deg := fun i hi => by
    have hpti := hpt_b i hi; dsimp only [di', eci', de', ds']
    by_cases h1 : i = je'.val
    · subst h1; rw [List.getElem_set_self, List.getElem_set_self, if_pos rfl]; rw [if_pos rfl] at hpti
      exact ⟨by clear * - hpti hδe1; omega, by clear * - hpti hδe2; omega⟩
    · rw [List.getElem_set_ne (Ne.symm h1), List.getElem_set_ne (Ne.symm h1), if_neg h1]; rw [if_neg h1] at hpti; exact hpti
  have hec_le_b : ∀ i (hi : i < M - 1), eci'[i]'(hecl'.symm ▸ hi) ≤ eci_b[i]'(by clear * - hi hecl_b; omega) := fun i hi => by
    dsimp only [eci']; by_cases h1 : i = je'.val; · subst h1; rw [List.getElem_set_self]; clear * - hδe2; omega
    · rw [List.getElem_set_ne (Ne.symm h1)]
  have hxor_all' : ∀ i (hi : i < M - 1), ebi'[i]'(hebl'.symm ▸ hi) = 0 ∨ eci'[i]'(hecl'.symm ▸ hi) = 0 := fun i hi => by
    rcases hxor_all_b i hi with h1 | h2; { exact Or.inl h1 }; { right; have := hec_le_b i hi; clear * - this h2; omega }
  have hxor' : 0 < d00' + ds' + de' → ∀ i (hi : i < M - 1), ebi'[i]'(hebl'.symm ▸ hi) = 0 ∨ eci'[i]'(hecl'.symm ▸ hi) = 0 :=
    fun _ => hxor_all'
  have hde_or_ec0 : de' = 0 ∨ eci'[je'.val]'(by clear * - je' hecl'; omega) = 0 := by
    dsimp only [de', eci', δe]; rw [List.getElem_set_self]; clear * -; omega
  have hhub1 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨
      1 ≤ eb0' + ec0' := by
    rcases hhub1_b with h | h; { exact Or.inl h }; { right; dsimp only [eb0', ec0']; clear * - h; omega }
  have hDm_hub_ok : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨
      (Dm - 2 ≤ (eb0' + ec0') + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∧
        (Dm - 1 ≤ (eb0' + ec0') + (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 ∨
          ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
            1 ≤ (ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt)) +
              (bf[u1.val + 1]'(s5_lt_succ_len hbfl u1.isLt)).dF + (c_sw[u1.val + 1]'(s5_lt_succ_len hcswl u1.isLt)).u1 ∧
            1 ≤ (ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt)) +
              (bf[u2.val + 1]'(s5_lt_succ_len hbfl u2.isLt)).dF + (c_sw[u2.val + 1]'(s5_lt_succ_len hcswl u2.isLt)).u1)) := by
    by_cases h5_or : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg
    · rcases hhub1 with h1 | h1
      · exact Or.inl h1
      · right; refine ⟨by clear * - h1 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega, ?_⟩
        by_cases h2 : 2 ≤ eb0' + ec0'
        · exact Or.inl (by clear * - h2 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega)
        · right
          have hsum1 : eb0' + ec0' = 1 := by clear * - h1 h2; omega
          by_contra hno2
          have hatmost1 : ∃ u0i : Fin (M - 1), ∀ v : Fin (M - 1), v ≠ u0i →
              ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∧ eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 := by
            by_cases hex1 : ∃ u1 : Fin (M - 1), 1 ≤ ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt)
            · rcases hex1 with ⟨u1, hu1⟩
              refine ⟨u1, fun v hvu => ?_⟩
              by_contra hne0
              exact hno2 ⟨u1, v, hvu.symm, by clear * - hu1; omega, by clear * - hne0; omega⟩
            · refine ⟨⟨0, by clear * - hM3; omega⟩, fun v _ => ?_⟩
              by_contra hne0; exact hex1 ⟨v, by clear * - hne0; omega⟩
          rcases hatmost1 with ⟨u0i, hu0i_oth⟩
          have heb_eq : ebi'.sum = ebi'[u0i.val]'(hebl'.symm ▸ u0i.isLt) := by
            have h1' : ebi'.sum = ∑ j : Fin (M - 1), ebi'[j.val]'(hebl'.symm ▸ j.isLt) := by
              rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
            rw [h1', ← Finset.add_sum_erase _ _ (Finset.mem_univ u0i)]
            have hz : ∑ j ∈ Finset.univ.erase u0i, ebi'[j.val]'(hebl'.symm ▸ j.isLt) = 0 :=
              Finset.sum_eq_zero fun j hj => (hu0i_oth j (Finset.ne_of_mem_erase hj)).1
            rw [hz, add_zero]
          have hec_eq : eci'.sum = eci'[u0i.val]'(hecl'.symm ▸ u0i.isLt) := by
            have h1' : eci'.sum = ∑ j : Fin (M - 1), eci'[j.val]'(hecl'.symm ▸ j.isLt) := by
              rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl']); intro i hi _; simp
            rw [h1', ← Finset.add_sum_erase _ _ (Finset.mem_univ u0i)]
            have hz : ∑ j ∈ Finset.univ.erase u0i, eci'[j.val]'(hecl'.symm ▸ j.isLt) = 0 :=
              Finset.sum_eq_zero fun j hj => (hu0i_oth j (Finset.ne_of_mem_erase hj)).2
            rw [hz, add_zero]
          have hoth_d : M - 2 ≤ di'.sum + (if je' = u0i then 0 else de') := by
            have hpt_o : ∀ j ∈ Finset.univ.erase u0i, 1 ≤ di'[j.val]'(hdil'.symm ▸ j.isLt) + (if j = je' then de' else 0) := fun j hj => by
              have h1' := (hpt' j.val j.isLt).1; have h0 := (hu0i_oth j (Finset.ne_of_mem_erase hj)).1
              have h3 := hb3 _ (List.getElem_mem (l := bf) (n := j.val + 1) (by clear * - j hbfl; omega))
              by_cases hje : j = je'
              · subst hje; simp only [↓reduceIte] at h1' ⊢; clear * - h1' h0 h3; omega
              · rw [if_neg hje]; rw [if_neg (fun h => hje (Fin.ext h))] at h1'; clear * - h1' h0 h3; omega
            have hs := Finset.sum_le_sum hpt_o
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u0i), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, Finset.sum_add_distrib] at hs
            have hdi_le' : ∑ j ∈ Finset.univ.erase u0i, di'[j.val]'(hdil'.symm ▸ j.isLt) ≤ di'.sum := by
              have h1' : di'.sum = ∑ j : Fin (M - 1), di'[j.val]'(hdil'.symm ▸ j.isLt) := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil']); intro i hi _; simp
              rw [h1', ← Finset.add_sum_erase _ _ (Finset.mem_univ u0i)]; exact Nat.le_add_left _ _
            have hde_s : (∑ j ∈ Finset.univ.erase u0i, if j = je' then de' else 0) = if je' = u0i then 0 else de' := by
              by_cases hje : je' = u0i
              · rw [if_pos hje]; apply Finset.sum_eq_zero; intro j hj; rw [if_neg (fun h => Finset.ne_of_mem_erase hj (h.trans hje))]
              · rw [if_neg hje, Finset.sum_ite_eq']; simp [Finset.mem_erase.mpr ⟨hje, Finset.mem_univ _⟩]
            rw [hde_s] at hs; clear * - hs hdi_le'; omega
          rcases hxor_all' u0i.val u0i.isLt with heb_u0 | hec_u0
          · have hc1_2 := hc1_ge2_of_b0ge5 h5_or
            clear * - heb_eq heb_u0 hebt' hsum1 hc1_2; omega
          · have hb1_1 : b₁ = 1 ∧ ec0' = 1 ∧ eb0' = 0 := by clear * - hec_eq hec_u0 hect' hsum1 hb1; omega
            have hds_ge2 : 2 ≤ d00' + ds' := by clear * - hb0e' hb1_1 h5_or; omega
            have hsr_geM : M ≤ sr := by
              by_cases hje : je' = u0i
              · rw [if_pos hje] at hoth_d; clear * - hdt' hds_ge2 hoth_d hM3; omega
              · rw [if_neg hje] at hoth_d; clear * - hdt' hds_ge2 hoth_d hM3; omega
            clear * - hsr_geM hsrb hb1_1; omega
    · have hB01 : 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := (hbf0_inv.2.resolve_left h5_or).2
      exact Or.inl (by clear * - hB01 hDm_le_u0 hiw_ge_u0 hcsw0_u1; omega)
  have hcost_xor : ∀ u : Fin (M - 1),
      1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1 := fun u => by
    have hptu := hpt' u.val u.isLt
    refine hcost_arith c_sw hcswl hcswms rfl (ebi'[u.val]'(hebl'.symm ▸ u.isLt)) (eci'[u.val]'(hecl'.symm ▸ u.isLt)) u
      (by clear * - hptu; omega) (by clear * - hptu; omega) ?_
    rcases hxor_all' u.val u.isLt with hebu0 | hecu0
    · right; left
      have hec_b1 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ b₁ := by
        have := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega)); clear * - this hect'; omega
      have hbu_ge := hbf_ge _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega))
      have hcu_le := hcf_le _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega)))
      by_cases hec0 : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0
      · exact ⟨hebu0, hec_b1, Or.inl (by clear * - hec0; omega)⟩
      · have hdeu0 : (if u.val = je'.val then de' else 0) = 0 := by
          by_cases hje : u.val = je'.val
          · rw [if_pos hje]
            rcases hde_or_ec0 with h0 | h0
            · exact h0
            · exfalso; have hje_f : u = je' := Fin.ext hje; subst hje_f; exact hec0 h0
          · rw [if_neg hje]
        rw [hdeu0] at hptu
        have hec_le2 : eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ 2 := by clear * - hptu hebu0 hbu_ge hcu_le; omega
        refine ⟨hebu0, hec_b1, ?_⟩
        by_cases hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0
        · exact Or.inr ⟨hec_le2, Or.inl hO0⟩
        · have hOp := hc_O _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))) (by clear * - hO0; omega)
          rcases hOp.2.1 with h4 | ⟨hxb4, h5, _, _⟩
          · exact Or.inl (by clear * - hptu hebu0 hbu_ge h4 hxb3; omega)
          · exact Or.inl (by clear * - hptu hebu0 hbu_ge hxb4 h5; omega)
    · left; refine ⟨hecu0, hgold_alloc d00' ds' de' eb0' je' di' ebi' hdil' hebl' hdt' hb0e' (fun i hi => (hpt' i hi).1) hebt' u, ?_⟩
      have := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega)); clear * - this hebt'; omega
  rw [← hcswms]
  exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw hbfl hcswl
      hbf_all (fun it hit => hcf_all it (hcsw_sub it hit)) hbf_op1 (fun it hit => hcf_ops it (hcsw_sub it hit))
      hbf_d2
      (by rw [hms_u1]; have h1 := hCap0_pair.1
          have h2 := hCap0_pair.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
            (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
          clear * - h1 h2; omega)
      (by rw [hms_df]; exact hCap_df)
      (by rw [hms_df]; exact hDm_ex) hO_dom (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hbf0_inv.1))))) (Or.inl hb_dom) hub_b hna3' js' je' di' ebi' eci'
      hdil' hebl' hecl' hDm_hub_ok hdt' hb0e' hc0e' hpt' hebt' hect' hne' hxor'
      (by rw [hms_df]; exact hsum_f) hcost_xor (by rw [hms_ds]; exact hd)

private lemma s5_dirty2_close_dmge3_alloc {d M p q t sr b₁ c₁ xb u0 Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hxb3 : 3 ≤ xb) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hbf0_inv : 4 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
      (5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∨ (xb = 4 ∧ 1 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF)))
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cf, 3 ≤ z.deg)) ∧
      s5ItemO it ≤ Dm)
    (hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ cf, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < (cf[0]'(s5_lt0_len hcfl hM3)).deg → (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ xb + 1))
    (hDm_ub : Dm ≤ 3 + u0 ∨ (Dm = 3 ∧ ∃ w ∈ bf, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : ∃ y ∈ cf, Dm ≤ s5ItemO y)
    (hCap0_pair : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hCap0 := hCap0_pair.1
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  swap
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all (by clear * - hbf0_inv; omega) hcf_all hcf0
      (fun _ ⟨hb3, _⟩ => by clear * - hb3 hbf0_inv; omega) hs1 hs2 hsum_f hsrc hsrb hsr hd
  rcases hlow with ⟨hMt1, hMpq⟩
  have hbpw := hbflex.imp (fun {a b} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ b.deg))
  have hcpw := hcflex.imp (fun {a b} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ b.deg))
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => by have := hbf_ge it hit; clear * - this hxb3; omega
  have hb3 : ∀ it ∈ bf, 3 ≤ it.deg := fun it hit => by have := hbf_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hbf0_3 : 3 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := by clear * - hbf0_inv; omega
  have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (Nat.zero_lt_succ j) hi
  have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (Nat.zero_lt_succ j) hi
  have hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0_inv; omega
  have hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it := fun it hit =>
    s5Item_dF_eq_u1_add_O it (fun op hop => (hcf_ops it hit op hop).1)
  have hDm_ex : Dm ≤ s5ItemsDF cf := by
    have h1 := s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hcf_ops it hit op hop).1) hDm_O_ex; clear * - h1; omega
  have hc1_ge2_of_b0ge5 : 5 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg → 2 ≤ c₁ := fun h5 => by
    have hsb : 3 * M + 2 ≤ (bf.map S5Item.deg).sum := by
      cases h : bf with
      | nil => simp [h] at hbfl; clear * - hbfl hM3; omega
      | cons a tl =>
        simp only [List.map_cons, List.sum_cons]
        have htl : 3 * tl.length ≤ (tl.map S5Item.deg).sum := by
          have := list_length_mul_le_sum (L := tl.map S5Item.deg) (a := 3)
            (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact hb3 it (by rw [h]; simp [hit]))
          simpa [mul_comm] using this
        have ha5 : 5 ≤ a.deg := by simpa [h] using h5
        have htll : tl.length = M - 1 := by simp [h] at hbfl; clear * - hbfl hM3; omega
        clear * - htl ha5 htll hM3; omega
    clear * - hsb hs1 hsrc; omega
  -- Fast path: if any w ∈ bf has Dm - 2 ≤ w.dF, s5_F3A_terminal_Dmge3_bswap closes immediately!
  by_cases hbw_ex : ∃ w ∈ bf, Dm - 2 ≤ w.dF
  · rcases hbw_ex with ⟨wb, hwb_in, hwb_df⟩
    rcases hmax_u0 with ⟨wu0, hwu0_in, hwu0_3, hwu0_u1, hwu0_lt⟩
    have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
      have := hb3 z hz; clear * - this h2; omega
    have hbf_gap' : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0_len hbfl hM3)).dF < it.dF →
        (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg := fun it hit _ hgt => by
      have hne : it.ops ≠ [] := by intro h; simp [S5Item.dF, s5OpsDF, h] at hgt
      have h1 := hbf_gap it hit hne; have h2 := hc2 _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM3 hcfl; omega))
      clear * - h1 h2; omega
    have hcf_gap' : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < it.dF ∨
        (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0_len hcfl hM3)).dF < it.dF)) →
        (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg := fun it _ hit3 _ => by
      have h1 := hcf_le _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
      have h2 := hbf_ge _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM3 hbfl; omega))
      clear * - h1 h2 hit3; omega
    have hDm_ex_b : (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF) ∨
        (∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
          (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
            (3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
              (4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧ ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF) ∨
              ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) ∨
        (∃ B_hi C_hi : ℕ, Dm ≤ 2 + B_hi + C_hi ∧
          (∀ y ∈ cf, C_hi ≤ y.u1) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg) ∧
          (∃ y ∈ cf, Dm ≤ s5ItemO y) ∧
          (B_hi ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
            ∃ w ∈ bf, 3 ≤ w.deg ∧ B_hi ≤ w.dF ∧
              (4 ≤ w.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) := by
      right; left; refine ⟨wb, hwb_in, ?_⟩
      rcases hbf0_inv.2 with h5 | ⟨hxb4, _⟩
      · right; right; exact ⟨hb3 wb hwb_in, hwb_df, Or.inr (Or.inr ⟨hb3, by have := hc1_ge2_of_b0ge5 h5; clear * - this hb1; omega⟩)⟩
      · right; left; exact ⟨by have := hbf_ge wb hwb_in; clear * - this hxb4; omega, hwb_df⟩
    -- Pick argmax_{3 <= deg} u1 in cf for hcf_dom_ex
    have hS3_ne : (Finset.univ.filter (fun i : Fin M => 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)).Nonempty :=
      ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcf0⟩⟩
    rcases Finset.exists_max_image _ (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).u1) hS3_ne with
      ⟨iu, hiu_m, hiu_max⟩
    have hiu3 : 3 ≤ (cf[iu.val]'(by clear * - iu hcfl; omega)).deg := (Finset.mem_filter.mp hiu_m).2
    have hiu_ge : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (cf[iu.val]'(by clear * - iu hcfl; omega)).u1 := fun it hit h3 => by
      rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩
      exact hiu_max ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
    have hiu_ge_u0 : u0 ≤ (cf[iu.val]'(by clear * - iu hcfl; omega)).u1 := le_trans hwu0_u1 (hiu_ge wu0 hwu0_in hwu0_3)
    have hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
        (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1) := fun it hit => by
      left; refine ⟨cf[iu.val]'(by clear * - iu hcfl; omega), List.getElem_mem _, hiu3, ?_⟩
      have hsp1 := hc_sp it hit; have hsp2 := hc_sp _ (List.getElem_mem (l := cf) (n := iu.val) (by clear * - iu hcfl; omega))
      by_cases h3 : 3 ≤ it.deg
      · have hu := hiu_ge it hit h3
        have hO : s5ItemO it ≤ Dm := by
          by_cases h0 : s5ItemO it = 0; · rw [h0]; exact Nat.zero_le _
          · exact (hc_O it hit (by clear * - h0; omega)).2.2
        clear * - hsp1 hsp2 hu hO; omega
      · have h2 : it.deg = 2 := by have := hc2 it hit; clear * - this h3; omega
        have hO0 : s5ItemO it = 0 := by by_contra h; have := (hc_O it hit (by clear * - h; omega)).1; clear * - this h2; omega
        have hu := hcf_d2_u1 it hit h2; clear * - hsp1 hsp2 hO0 hu hiu_ge_u0 hDm3; omega
    have hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
        (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
        (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1) := fun z hz h2 => by
      have hO0 : s5ItemO z = 0 := by by_contra h; have := (hc_O z hz (by clear * - h; omega)).1; clear * - this h2; omega
      have hspz := hc_sp z hz; have hz_le := hcf_d2_u1 z hz h2
      by_cases hge : z.dF ≤ wu0.dF
      · exact Or.inr (Or.inl ⟨wu0, hwu0_in, hwu0_3, hge⟩)
      · have hspw := hc_sp wu0 hwu0_in
        have hwu0_O0 : s5ItemO wu0 = 0 := by clear * - hspz hO0 hz_le hge hspw hwu0_u1; omega
        rcases hDm_O_ex with ⟨y, hy_in, hy_Dm⟩
        have hspy := hc_sp y hy_in
        have hy_3 : 3 ≤ y.deg := (hc_O y hy_in (by clear * - hy_Dm hDm3; omega)).1
        rcases List.getElem_of_mem hz with ⟨iz, hiz, hiz_eq⟩
        rcases List.getElem_of_mem hwu0_in with ⟨iw0, hiw0, hiw0_eq⟩
        rcases List.getElem_of_mem hy_in with ⟨iy, hiy, hiy_eq⟩
        let fz : Fin M := ⟨iz, by clear * - hiz hcfl; omega⟩
        let fw : Fin M := ⟨iw0, by clear * - hiw0 hcfl; omega⟩
        let fy : Fin M := ⟨iy, by clear * - hiy hcfl; omega⟩
        have hne_zw : fz ≠ fw := fun h => by
          have hv := congrArg Fin.val h; dsimp only [fz, fw] at hv
          have heq : z = wu0 := by rw [← hiz_eq, ← hiw0_eq]; congr 1
          rw [heq] at h2; clear * - h2 hwu0_3; omega
        have hne_zy : fz ≠ fy := fun h => by
          have hv := congrArg Fin.val h; dsimp only [fz, fy] at hv
          have heq : z = y := by rw [← hiz_eq, ← hiy_eq]; congr 1
          rw [heq] at h2; clear * - h2 hy_3; omega
        have hne_wy : fw ≠ fy := fun h => by
          have hv := congrArg Fin.val h; dsimp only [fw, fy] at hv
          have heq : wu0 = y := by rw [← hiw0_eq, ← hiy_eq]; congr 1
          rw [heq] at hwu0_O0; clear * - hwu0_O0 hy_Dm hDm3; omega
        have hsum3 : z.dF + wu0.dF + y.dF ≤ s5ItemsDF cf := by
          have h1 : s5ItemsDF cf = ∑ r : Fin M, (cf[r.val]'(by clear * - r hcfl; omega)).dF := by
            dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro r hr _; simp
          rw [h1]
          have hsub := Finset.sum_le_sum_of_subset (f := fun r : Fin M => (cf[r.val]'(by clear * - r hcfl; omega)).dF)
            (Finset.subset_univ ({fz, fw, fy} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne_zw, hne_zy]), Finset.sum_pair hne_wy] at hsub
          dsimp only [fz, fw, fy] at hsub; rw [hiz_eq, hiw0_eq, hiy_eq] at hsub; clear * - hsub; omega
        exact Or.inr (Or.inr ⟨hO0, by clear * - hsum3 hspz hO0 hz_le hge hspw hwu0_u1 hspy hy_Dm; omega⟩)
    exact s5_F3A_terminal_Dmge3_bswap hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0_3 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap' hDm_ex_b
      hCap0_pair hCap_df hDm_ex hcf_dom_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
  · -- Main path: ∀ w ∈ bf, w.dF < Dm - 2!
    have hbf_lt : ∀ w ∈ bf, w.dF < Dm - 2 := fun w hw => by by_contra h; exact hbw_ex ⟨w, hw, by clear * - h; omega⟩
    have hDm_le_u0 : Dm ≤ 3 + u0 := by
      rcases hDm_ub with h | ⟨h3, w, hw_in, _, hw1⟩
      · exact h
      · exfalso; have := hbf_lt w hw_in; clear * - this h3 hw1; omega
    -- Choose iw maximizing (u1, dF) among 3 <= deg in cf (via score = u1 * (s5ItemsDF cf + 1) + dF)
    let B_sc := s5ItemsDF cf + 1
    have hS3_ne : (Finset.univ.filter (fun i : Fin M => 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)).Nonempty :=
      ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcf0⟩⟩
    rcases Finset.exists_max_image _ (fun i : Fin M =>
        (cf[i.val]'(by clear * - i hcfl; omega)).u1 * B_sc + (cf[i.val]'(by clear * - i hcfl; omega)).dF) hS3_ne with
      ⟨iw, hiw_m, hiw_max⟩
    have hiw3 : 3 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).deg := (Finset.mem_filter.mp hiw_m).2
    have hiw_u1_max : ∀ it ∈ cf, 3 ≤ it.deg → it.u1 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 ∧
        (it.u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 → it.dF ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).dF) := fun it hit h3 => by
      rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩
      have hsc := hiw_max ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
      dsimp only at hsc
      have hd1 : (cf[j]'hj).dF < B_sc := by have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := cf) (n := j) hj)); dsimp only [B_sc, s5ItemsDF]; clear * - h1; omega
      have hd2 : (cf[iw.val]'(by clear * - iw hcfl; omega)).dF < B_sc := by have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := cf) (n := iw.val) (by clear * - iw hcfl; omega))); dsimp only [B_sc, s5ItemsDF]; clear * - h1; omega
      constructor
      · by_contra hgt
        have h1 : ((cf[iw.val]'(by clear * - iw hcfl; omega)).u1 + 1) * B_sc ≤ (cf[j]'hj).u1 * B_sc :=
          Nat.mul_le_mul_right B_sc (by clear * - hgt; omega)
        rw [Nat.add_mul, one_mul] at h1; clear * - h1 hsc hd2; omega
      · intro heq; rw [heq] at hsc; clear * - hsc; omega
    rcases hmax_u0 with ⟨wu0, hwu0_in, hwu0_3, hwu0_u1, hwu0_lt⟩
    have hiw_ge_u0 : u0 ≤ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 := le_trans hwu0_u1 (hiw_u1_max wu0 hwu0_in hwu0_3).1
    -- Helper: close once we have c_sw (with c_sw[0] having u0 <= c_sw[0].u1 and max u1), and a valid allocation with hDm_hub and hcost_leB
    have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
      have := hb3 z hz; clear * - this h2; omega
    -- Case A vs Case B selection of c_sw
    -- Let iw_use = 0 if (cf[0].u1 = cf[iw].u1 ∧ 5 ≤ cf[0].deg) else iw.val
    -- Both cases share the same closure helper on (c_sw, alloc); factor the allocation and hcost_leB closure.
    have hclose_on : ∀ (c_sw : List S5Item) (hcswl : c_sw.length = M) (hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item))
        (hcsw0_3 : 3 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
        (hcsw0_u1 : (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1)
        (hmax_df_or_c0ge5 : (∀ it ∈ c_sw, 3 ≤ it.deg → it.u1 = (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 →
            it.dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF) ∨
          (c_sw = cf ∧ 5 ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg))
        (hsw_ub : c_sw ≠ cf → (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 = u0 → (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ xb + 1)
        (hu_sw : c_sw = cf ∨ ∃ u : Fin (M - 1), c_sw = cf.swap 0 (u.val + 1) ∧ 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg),
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
      intro c_sw hcswl hcswms hcsw0_3 hcsw0_u1 hmax_df_or_c0ge5 hsw_ub hu_sw
      have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
      have hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf := by dsimp only [s5ItemsCMs]; rw [← Multiset.map_coe, hcswms, Multiset.map_coe]
      have hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
      have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
      have hms_df : s5ItemsDF c_sw = s5ItemsDF cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
      have hms_ds : s5ItemsDS c_sw = s5ItemsDS cf := congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
      have hms_u1 : s5ItemsU1 c_sw = s5ItemsU1 cf := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcswms
      have hcsw_sum : (c_sw.map S5Item.deg).sum = (cf.map S5Item.deg).sum := by
        simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcswms
      have hna3' : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
        rintro ⟨h1, _⟩; exact hna3 ⟨h1, fun it hit => by have := h1 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)); clear * - this hbf0_inv; omega, by omega, by omega, by omega⟩
      have hO_dom : ∀ u : Fin (M - 1),
          ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
            ((c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 ∧
              s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 ∧
              2 * (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1)) ∧
          (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
            s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤
              s5ItemO (c_sw[0]'(s5_lt0_len hcswl hM3)) +
              (max (Dm - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1) - (Dm - 2)) + Dm) := fun u => by
        have hmem := hcsw_sub _ (List.getElem_mem (l := c_sw) (n := u.val + 1) (by clear * - u hcswl; omega))
        have hmem0 := hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega))
        have hspu := hc_sp _ hmem; have hsp0 := hc_sp _ hmem0
        have hOu : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) ≤ Dm := by
          by_cases h0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0; · rw [h0]; exact Nat.zero_le _
          · exact (hc_O _ hmem (by clear * - h0; omega)).2.2
        refine ⟨Or.inl ?_, Or.inr (by clear * - hOu; omega)⟩
        by_cases h3 : 3 ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg
        · have hu1 := (hiw_u1_max _ hmem h3).1; rw [← hcsw0_u1] at hu1; clear * - hspu hsp0 hu1 hOu; omega
        · have h2 : (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg = 2 := by have := hc2 _ hmem; clear * - this h3; omega
          have hO0 : s5ItemO (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)) = 0 := by
            by_contra h; have := (hc_O _ hmem (by clear * - h; omega)).1; clear * - this h2; omega
          have hu1 := hcf_d2_u1 _ hmem h2; clear * - hspu hsp0 hO0 hu1 hiw_ge_u0 hcsw0_u1 hDm3; omega
      -- Helper: finish from ANY valid allocation (with optional c_sw' permutation of c_sw.tail preserving c_sw'[0] = c_sw[0])
      -- First produce the base allocation (d00, ds, de, js, je, di, ebi, eci, eb0, ec0) with:
      --   (a) d00 + ds + de = 0 → balanced di;
      --   (b) 0 < d00 + ds + de → XOR + (if need eb0+ec0 >= 1 then boosted eb0+ec0 >= 1 and (2 <= eb0+ec0 ∨ ∃ u1≠u2, ...))
      have hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
          (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
            (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) :=
        ⟨hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
      -- Obtain an initial valid allocation on (bf, c_sw)
      rcases s5_dirty2_close_init_alloc hM3 hb1 hc1 hxb3 bf cf c_sw hbfl hcfl hcswl hbpw hcpw
          hbf_ge hb2 hc2 hbf0_3 hcf0 hs1 hs2 hsrc hsrb hsr hcswms hcsw_sub hcsw_sum hsw_ub hu_sw hsr_c with
        ⟨d00, ds, de, eb0, ec0, js, je, di, ebi, eci, hdil, hebl, hecl,
         hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hM4_info⟩
      by_cases hdp0 : d00 + ds + de = 0
      · exact s5_dirty2_close_hdp0 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hxb3 hDm3 bf cf c_sw hbfl hcfl hcswl
          hbflex hbf_all hcf_all hbf_ge hbf0_inv hcf_le hbf_op1 hcf_ops hc_O hcf_d2_u1 hCap0_pair hCap_df
          hs1 hs2 hsum_f hub_b hub_c hd hb2 hb3 hc2 hb_dom hna3 hc_sp hDm_ex hc1_ge2_of_b0ge5 hbf_lt
          hDm_le_u0 iw hiw_u1_max hiw_ge_u0 hbf_d2 hcswms hcsw0_3 hcsw0_u1 hmax_df_or_c0ge5 hcsw_sub
          hms_c hms_be hms_ce hms_df hms_ds hms_u1 hcsw_sum hna3' hO_dom
          d00 ds de eb0 ec0 js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hxor hM4_info hdp0
      · exact s5_dirty2_close_hdp_pos hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hxb3 hDm3 bf cf c_sw hbfl hcfl hcswl
          hbf_all hcf_all hbf_ge hbf0_inv hcf_le hbf_op1 hcf_ops hc_O hcf_d2_u1 hCap0_pair hCap_df
          hs1 hs2 hsum_f hub_b hub_c hd hb2 hb3 hc2 hb_dom hna3 hc_sp hDm_ex hc1_ge2_of_b0ge5 hbf_lt
          hDm_le_u0 iw hiw_u1_max hiw_ge_u0 hbf_d2 hcswms hcsw0_3 hcsw0_u1 hmax_df_or_c0ge5 hcsw_sub
          hms_c hms_be hms_ce hms_df hms_ds hms_u1 hcsw_sum hna3' hO_dom
          d00 ds de eb0 ec0 js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hxor hM4_info hsrc hsrb hc_dom hdp0
    -- Dispatch Case A vs Case B into hclose_on!
    by_cases hcaseA : (cf[0]'(s5_lt0_len hcfl hM3)).u1 = (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 ∧
        5 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg
    · exact hclose_on cf hcfl rfl hcf0 hcaseA.1 (Or.inr ⟨rfl, hcaseA.2⟩) (fun h => absurd rfl h) (Or.inl rfl)
    · by_cases hiw0 : iw.val = 0
      · have heq0 : (cf[0]'(s5_lt0_len hcfl hM3)) = cf[iw.val]'(by clear * - iw hcfl; omega) := by congr 1; exact hiw0.symm
        exact hclose_on cf hcfl rfl hcf0 (congrArg S5Item.u1 heq0)
          (Or.inl fun it hit h3 heq => by rw [heq0] at heq ⊢; exact (hiw_u1_max it hit h3).2 heq)
          (fun h => absurd rfl h) (Or.inl rfl)
      · let u_sw : Fin (M - 1) := ⟨iw.val - 1, by clear * - iw hiw0; omega⟩
        have hu_eq : u_sw.val + 1 = iw.val := by dsimp only [u_sw]; clear * - hiw0; omega
        let c_sw := cf.swap 0 (u_sw.val + 1)
        have hcswl : c_sw.length = M := by simp [c_sw, hcfl]
        have hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm cf 0 (u_sw.val + 1))
        have hcsw0 : c_sw[0]'(s5_lt0_len hcswl hM3) = cf[iw.val]'(by clear * - iw hcfl; omega) := by
          dsimp only [c_sw]; rw [List.getElem_swap_left (by rw [List.length_swap]; clear * - hM3 hcfl; omega), dif_pos (by rw [hu_eq]; clear * - iw hcfl; omega)]; simp only [hu_eq]
        refine hclose_on c_sw hcswl hcswms (by rw [hcsw0]; exact hiw3) (congrArg S5Item.u1 hcsw0)
          (Or.inl fun it hit h3 heq => by
            rw [hcsw0] at heq ⊢; exact (hiw_u1_max it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)) h3).2 heq)
          (fun _ hu0_eq => ?_) (Or.inr ⟨u_sw, rfl, by simpa [hu_eq] using hiw3⟩)
        rw [hcsw0] at hu0_eq
        by_cases hc0_le1 : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ xb + 1
        · exact hc0_le1
        · have hc0_eq2 : (cf[0]'(s5_lt0_len hcfl hM3)).deg = xb + 2 := by
            have := hcf_le _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega)); clear * - this hc0_le1; omega
          have hne_u1 : (cf[0]'(s5_lt0_len hcfl hM3)).u1 ≠ (cf[iw.val]'(by clear * - iw hcfl; omega)).u1 :=
            fun h => hcaseA ⟨h, by clear * - hc0_eq2 hxb3; omega⟩
          have hlt_deg : wu0.deg < (cf[0]'(s5_lt0_len hcfl hM3)).deg := by
            by_contra hge
            have heq_deg : wu0.deg = xb + 2 := by
              have := hc_dom wu0 hwu0_in; clear * - this hge hc0_eq2; omega
            have hO0_c0 : s5ItemO (cf[0]'(s5_lt0_len hcfl hM3)) = 0 := by
              by_contra hp; have := (hc_O _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega)) (by clear * - hp; omega)).2.1
              rcases this with h4 | ⟨hxb4, h5, _, _⟩
              · clear * - hc0_eq2 hxb3 h4; omega
              · clear * - hc0_eq2 hxb4 h5; omega
            have hO0_wu : s5ItemO wu0 = 0 := by
              by_contra hp; have := (hc_O wu0 hwu0_in (by clear * - hp; omega)).2.1
              rcases this with h4 | ⟨hxb4, h5, _, _⟩
              · clear * - heq_deg hxb3 h4; omega
              · clear * - heq_deg hxb4 h5; omega
            have hdf_le : wu0.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := by
              rcases List.getElem_of_mem hwu0_in with ⟨j, hj, rfl⟩
              cases j with
              | zero => exact le_rfl
              | succ m =>
                have hlex := list_pairwise_getElem hcflex (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hj
                dsimp only [s5LexItems] at hlex; clear * - hlex heq_deg hc0_eq2; omega
            have hsp0 := hc_sp _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
            have hspw := hc_sp wu0 hwu0_in
            have hc0_le_iw := (hiw_u1_max _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega)) hcf0).1
            exact hne_u1 (by clear * - hsp0 hspw hO0_c0 hO0_wu hdf_le hwu0_u1 hu0_eq hc0_le_iw; omega)
          exact hwu0_lt hlt_deg




end

theorem main : H1 → H2 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
  intro hH1 hH2 n p q t sr b₁ c₁ xb u0 Dm B C a O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hxb3 hDm3 hBC hb0_4 hb0_5 hc0 hlex hbgap hcO hd2u1 hmaxu0
    hDmub hDmO hCap0 hCapPair hCapdf hs1 hs2 hsumf hsrc hubb hubc hstop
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
    rw [hcf_get i.val i.isLt]; exact s5OpsDF_map_dummyOpF (O i) (fun x hx => (hBC i).2.2.2 x hx |>.1)
  have hcf_u1 : ∀ i : Fin (n + 3), (cf[i.val]'(by rw [hcfl]; exact i.isLt)).u1 = (O i).count 1 := fun i => by
    rw [hcf_get i.val i.isLt]; exact s5ItemU1_map_dummyOpF (O i) (fun x hx => (hBC i).2.2.2 x hx |>.1)
  have hcf_O : ∀ i : Fin (n + 3), s5ItemO (cf[i.val]'(by rw [hcfl]; exact i.isLt)) = ((O i).filter (2 ≤ ·)).sum := fun i => by
    rw [hcf_get i.val i.isLt]; exact s5ItemO_map_dummyOpF (O i) (fun x hx => (hBC i).2.2.2 x hx |>.1)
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
    have hi' : i < n + 3 := hbfl ▸ hi
    rw [hbf_get i hi']
    exact ⟨le_trans (by clear * - hxb3; omega) (hBC ⟨i, hi'⟩).1, s5OpsValid_replicate_attachC2 _⟩
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    have hi' : i < n + 3 := hcfl ▸ hi
    rw [hcf_get i hi']
    exact ⟨(hBC ⟨i, hi'⟩).2.1, s5OpsValid_map_dummyOpF (O ⟨i, hi'⟩) (fun x hx => (hBC ⟨i, hi'⟩).2.2.2 x hx |>.1)⟩
  have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    have hi' : i < n + 3 := hbfl ▸ hi
    rw [hbf_get i hi'] at hop; simp only [List.mem_replicate] at hop; rw [hop.2]; rfl
  have hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    have hi' : i < n + 3 := hcfl ▸ hi
    rw [hcf_get i hi'] at hop
    rcases List.mem_map.mp hop with ⟨x, hx, rfl⟩
    have h1 := (hBC ⟨i, hi'⟩).2.2.2 x hx
    rw [s5OpDF_dummyOpF x h1.1]; exact h1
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
    have h1 := s5DcapAll_add_one_eq bf cf (by omega) hbfl hcfl (by rw [hbf_get 0 (by omega)]; exact Nat.le_of_succ_le hb0_4) (by rw [hcf_get 0 (by omega)]; exact hc0)
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp only [List.length_map, List.length_zip, hbfl, hcfl, min_self, List.length_ofFn]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, bf, cf]
    rw [h2] at h1; clear * - h1; omega
  have hcert := s5_dirty2_close_dmge3_alloc (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (by omega) hp2 hpq hq3 hqt hb1 hc1 hxb3 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all
    (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; rw [hbf_get i (hbfl ▸ hi)]; exact (hBC ⟨i, hbfl ▸ hi⟩).1)
    ⟨by rw [hbf_get 0 (by omega)]; exact hb0_4, by
      rcases hb0_5 with h5 | ⟨h4, ha0⟩
      · exact Or.inl (by rw [hbf_get 0 (by omega)]; exact h5)
      · exact Or.inr ⟨h4, by rw [hbf_dF ⟨0, by omega⟩]; exact ha0⟩⟩
    (by rw [hcf_get 0 (by omega)]; exact hc0)
    (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; rw [hcf_get i (hcfl ▸ hi)]; exact (hBC ⟨i, hcfl ▸ hi⟩).2.2.1)
    hbf_op1 hcf_ops
    (fun it hit hne => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      have hi' : i < n + 3 := hbfl ▸ hi
      have hpos : 0 < a ⟨i, hi'⟩ := by
        by_contra h0; push Not at h0
        have ha0 : a ⟨i, hi'⟩ = 0 := by omega
        rw [hbf_get i hi', ha0] at hne; exact hne rfl
      rw [hbf_get 0 (by omega), hbf_get i hi']; exact hbgap ⟨i, hi'⟩ hpos)
    (fun it hit hvp => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      have hi' : i < n + 3 := hcfl ▸ hi
      rw [hcf_O ⟨i, hi'⟩] at hvp ⊢
      have h := hcO ⟨i, hi'⟩ hvp
      rw [hcf_get i hi']; refine ⟨h.1, ?_, h.2.2⟩
      rcases h.2.1 with h4 | ⟨h4, h5, h2, hall3⟩
      · exact Or.inl h4
      · exact Or.inr ⟨h4, h5, h2, fun z hz => by rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩; rw [hcf_get j (hcfl ▸ hj)]; exact hall3 ⟨j, hcfl ▸ hj⟩⟩)
    (fun z hz h2 => by
      rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
      have hi' : i < n + 3 := hcfl ▸ hi
      rw [hcf_u1 ⟨i, hi'⟩]; exact hd2u1 ⟨i, hi'⟩ (by rw [hcf_get i hi'] at h2; exact h2))
    (by
      rcases hmaxu0 with ⟨i, hi3, hiu1, hlt⟩
      refine ⟨cf[i.val]'(by rw [hcfl]; exact i.isLt), List.getElem_mem _, ?_, ?_, ?_⟩
      · rw [hcf_get i.val i.isLt]; exact hi3
      · rw [hcf_u1 i]; exact hiu1
      · rw [hcf_get i.val i.isLt, hcf_get 0 (by omega)]; exact hlt)
    (by
      rcases hDmub with h | ⟨h3, i, hi3, hia⟩
      · exact Or.inl h
      · exact Or.inr ⟨h3, bf[i.val]'(by rw [hbfl]; exact i.isLt), List.getElem_mem _, by rw [hbf_get i.val i.isLt]; exact hi3, by rw [hbf_dF i]; exact hia⟩)
    (by
      rcases hDmO with ⟨i, hiD⟩
      exact ⟨cf[i.val]'(by rw [hcfl]; exact i.isLt), List.getElem_mem _, by rw [hcf_O i]; exact hiD⟩)
    ⟨by rw [hbf_DF_sum, hcf_U1_sum]; exact hCap0, fun ib hib ic hic => by
      rcases List.getElem_of_mem hib with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hic with ⟨j, hj, rfl⟩
      rw [hbf_DF_sum, hcf_U1_sum, hbf_dF ⟨i, hbfl ▸ hi⟩, hcf_u1 ⟨j, hcfl ▸ hj⟩]
      have hcp := hCapPair ⟨i, hbfl ▸ hi⟩ ⟨j, hcfl ▸ hj⟩; clear * - hcp; omega⟩
    (by rw [hbf_DF_sum, hcf_DF_sum]; exact hCapdf)
    (by rw [hbf_map_deg]; exact hs1) (by rw [hbf_map_deg, hcf_map_deg]; exact hs2)
    (by rw [hbf_DF_sum, hcf_DF_sum]; exact hsumf)
    hsrc (by clear * - hubb; omega) (by rw [hbf_DF_sum]; exact hubb) (by rw [hcf_U1_sum]; exact hubc)
    (by rw [hdc_eq]; exact hstop) rfl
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
      exact (List.map_congr_left (fun x hx => s5OpDF_dummyOpF x ((hBC (σ i)).2.2.2 x hx).1)).trans (List.map_id _)
    rw [hmap] at h2; exact ⟨h1, h2⟩
  · intro x
    rcases hpt' x with ⟨h1, h2, h3, h4⟩
    rw [hbf_get (π x.succ).val (π x.succ).isLt] at h1
    rw [hcf_get (σ x.succ).val (σ x.succ).isLt] at h2
    exact ⟨h1, h2, h3, h4⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
