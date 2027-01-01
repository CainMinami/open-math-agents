import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H4.R1.H3 (fam3_O1) Universal Reduction

Reduces the F3-A Family III O1 branch (Modes 0-4) to HI (H1), THETA (H2), DM2 (H3), and H_FAM3_DM3_CERT (H4).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points


private inductive S5Op
  | pairW (x y : ℕ) (wsub csub : List S5Op)
  | attachC (x : ℕ) (csub : List S5Op)
  | pairC (x y : ℕ) (wsub csub : List S5Op)
  | attachW (x : ℕ) (wsub : List S5Op)

private noncomputable instance instDecEqS5Op : DecidableEq S5Op := Classical.decEq S5Op

private def S5Op.isW : S5Op → Bool
  | .pairW _ _ _ _ => true
  | .attachC _ _ => true
  | .pairC _ _ _ _ => false
  | .attachW _ _ => false


mutual
  private def s5OpNodes : S5Op → ℕ
    | .pairW _ _ ws cs => 1 + s5OpsNodes ws + s5OpsNodes cs
    | .attachC _ cs => 1 + s5OpsNodes cs
    | .pairC _ _ ws cs => 1 + s5OpsNodes ws + s5OpsNodes cs
    | .attachW _ ws => 1 + s5OpsNodes ws

  private def s5OpsNodes : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpNodes op + s5OpsNodes rest
end


mutual
  private def s5OpValid : S5Op → Prop
    | .pairW x y ws cs => 2 ≤ x ∧ x < y ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachC x cs => 2 ≤ x ∧ s5OpsValid false cs
    | .pairC x y ws cs => 2 ≤ y ∧ y < x ∧ s5OpsValid true ws ∧ s5OpsValid false cs
    | .attachW x ws => 2 ≤ x ∧ s5OpsValid true ws

  private def s5OpsValid (side : Bool) : List S5Op → Prop
    | [] => True
    | op :: rest => op.isW = side ∧ s5OpValid op ∧ s5OpsValid side rest
end


mutual
  private def s5OpDF : S5Op → ℕ
    | .pairW _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachC _ cs => 1 + s5OpsDF cs
    | .pairC _ _ ws cs => 2 + s5OpsDF ws + s5OpsDF cs
    | .attachW _ ws => 1 + s5OpsDF ws

  private def s5OpsDF : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDF op + s5OpsDF rest
end


mutual
  private def s5OpDS : S5Op → ℕ
    | .pairW _ y ws cs => (y - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachC x cs => (x - 1) + s5OpsDS cs
    | .pairC x _ ws cs => (x - 2) + s5OpsDS ws + s5OpsDS cs
    | .attachW x ws => (x - 1) + s5OpsDS ws

  private def s5OpsDS : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDS op + s5OpsDS rest
end


mutual
  private def s5OpDBW : S5Op → ℕ
    | .pairW x y _ _ => y - x
    | .attachC x _ => x
    | .pairC _ _ _ _ => 0
    | .attachW _ _ => 0

  private def s5OpsDBW : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBW op + s5OpsDBW rest
end


mutual
  private def s5OpDBC : S5Op → ℕ
    | .pairW _ _ _ _ => 0
    | .attachC _ _ => 0
    | .pairC x y _ _ => x - y
    | .attachW x _ => x

  private def s5OpsDBC : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDBC op + s5OpsDBC rest
end


mutual
  private def s5OpDAdd : S5Op → ℕ
    | .pairW _ y ws cs => y + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachC x cs => x + s5OpsDAdd cs
    | .pairC x _ ws cs => x + s5OpsDAdd ws + s5OpsDAdd cs
    | .attachW x ws => x + s5OpsDAdd ws

  private def s5OpsDAdd : List S5Op → ℕ
    | [] => 0
    | op :: rest => s5OpDAdd op + s5OpsDAdd rest
end


mutual
  private def s5OpBExt : S5Op → Multiset ℕ
    | .pairW x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachC _ cs => s5OpsBExt cs
    | .pairC x _ ws cs => (x + s5OpsDBW ws) ::ₘ (s5OpsBExt ws + s5OpsBExt cs)
    | .attachW x ws => (x + s5OpsDBW ws) ::ₘ s5OpsBExt ws

  private def s5OpsBExt : List S5Op → Multiset ℕ
    | [] => 0
    | op :: rest => s5OpBExt op + s5OpsBExt rest
end


mutual
  private def s5OpCExt : S5Op → Multiset ℕ
    | .pairW _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachC x cs => (x + s5OpsDBC cs) ::ₘ s5OpsCExt cs
    | .pairC _ y ws cs => (y + s5OpsDBC cs) ::ₘ (s5OpsCExt ws + s5OpsCExt cs)
    | .attachW _ ws => s5OpsCExt ws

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


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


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


private lemma s5_pk_step_pairC_host {M c₁ b₁ sr jb hc jc : ℕ}
    (b_cur c_in : List S5Item)
    (hM4 : 4 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M) (hjc_ne : jc ≠ hc)
    (hb_keep3 : ∃ kb, ∃ hkbM : kb < M, kb ≠ jb ∧ 3 ≤ (b_cur[kb]'(hblen.symm ▸ hkbM)).deg)
    (hc_keep3 : 3 ≤ (c_in[hc]'(hclen.symm ▸ hhcM)).deg -
        ((b_cur[jb]'(hblen.symm ▸ hjbM)).deg - (c_in[jc]'(hclen.symm ▸ hjcM)).deg) ∨
      ∃ kc, ∃ hkcM : kc < M, kc ≠ hc ∧ kc ≠ jc ∧ 3 ≤ (c_in[kc]'(hclen.symm ▸ hkcM)).deg)
    (hlt : (c_in[jc]'(hclen.symm ▸ hjcM)).deg < (b_cur[jb]'(hblen.symm ▸ hjbM)).deg)
    (he : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg - (c_in[jc]'(hclen.symm ▸ hjcM)).deg ≤
      (c_in[hc]'(hclen.symm ▸ hhcM)).deg - 2)
    (hsr_ge : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg - 2 ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
    let c0 := c_in[hc]'(hclen.symm ▸ hhcM)
    let cj := c_in[jc]'(hclen.symm ▸ hjcM)
    let bj := b_cur[jb]'(hblen.symm ▸ hjbM)
    let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
    ∃ (b_next c_next : List S5Item) (hbn : b_next.length = M - 1) (hcn : c_next.length = M - 1),
      List.Pairwise s5LexItems b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
      (3 ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbn hM4)).deg) ∧
      List.Pairwise s5LexItems c_next ∧ (∀ it ∈ c_next, it.valid false) ∧
      (3 ≤ (c_next[0]'(s5g_lt0_sub1_ge4 hcn hM4)).deg) ∧
      c0' ∈ c_next ∧
      (bj ::ₘ (b_next : Multiset S5Item)) = (b_cur : Multiset S5Item) ∧
      (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) = (c0' ::ₘ (c_in : Multiset S5Item)) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - (bj.deg - 2)) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
      (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ := by
  intro c0 cj bj op c0'
  have hy2 : 2 ≤ cj.deg := (hc_all cj (List.getElem_mem _)).1
  have hc0_2 : 2 ≤ c0.deg := (hc_all c0 (List.getElem_mem _)).1
  have hx3 : 3 ≤ bj.deg := by dsimp only [bj, cj] at hy2 ⊢; clear * - hy2 hlt; omega
  have hc0'_val : c0'.valid false :=
    ⟨by dsimp only [c0', c0, bj, cj] at hc0_2 ⊢; clear * - he hc0_2; omega, rfl,
      ⟨hy2, hlt, (hb_all bj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
      (hc_all c0 (List.getElem_mem _)).2⟩
  rcases listPopAt_props b_cur (j := jb) (by clear * - hjbM hblen; omega) with ⟨hbpl, hbpms⟩
  let b_next := s5SortItems (listPopAt b_cur jb)
  rcases s5SortItems_props (listPopAt b_cur jb) with ⟨hbnl, hbnms, hbnpw⟩
  have hbnlex := s5SortItems_pairwise_lex (listPopAt b_cur jb)
  change b_next.length = _ at hbnl
  have hbn_len : b_next.length = M - 1 := by clear * - hbnl hbpl hblen; omega
  have hbn_eq : (bj ::ₘ (b_next : Multiset S5Item)) = (b_cur : Multiset S5Item) := by
    rw [hbnms]; simpa [← Multiset.cons_coe] using hbpms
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
    have hm : it ∈ (bj ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; exact hb_all it (Multiset.mem_coe.mp hm)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (cj ::ₘ c0 ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hc0'_val; exact hc_all it (Multiset.mem_coe.mp hcur)
  have hbn0 : 3 ≤ (b_next[0]'(by clear * - hbn_len hM4; omega)).deg := by
    have hne : b_next ≠ [] := by intro h; rw [h] at hbn_len; simp at hbn_len; clear * - hbn_len hM4; omega
    rw [← List.head_eq_getElem_zero hne]; rcases hb_keep3 with ⟨kb, hkbM, hkb_ne, hkb3⟩
    have hbk_in : b_cur[kb]'(by clear * - hkbM hblen; omega) ∈ b_next := Multiset.mem_coe.mp (by
      rw [hbnms]; apply Multiset.mem_coe.mpr; dsimp only [listPopAt]
      by_cases hlt_k : kb < jb
      · apply List.mem_append_left; exact List.mem_iff_getElem.mpr ⟨kb, by simp [hblen]; clear * - hkbM hlt_k; omega, by simp⟩
      · apply List.mem_append_right; exact List.mem_iff_getElem.mpr ⟨kb - (jb + 1), by simp [hblen]; clear * - hkbM hlt_k hkb_ne; omega,
          by simp only [List.getElem_drop]; congr 1; clear * - hlt_k hkb_ne; omega⟩)
    rcases list_head_rel_of_pairwise hbnpw hne hbk_in with heq | hrel
    · rw [← heq]; exact hkb3
    · exact le_trans hkb3 hrel
  have hcn0 : 3 ≤ (c_next[0]'(by clear * - hcn_len hM4; omega)).deg := by
    have hne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; clear * - hcn_len hM4; omega
    rw [← List.head_eq_getElem_zero hne]
    rcases hc_keep3 with h03 | ⟨kc, hkcM, hkc_hc, hkc_jc, hkc3⟩
    · rcases list_head_rel_of_pairwise hcnpw hne hc0'_in with heq | hrel
      · rw [← heq]; exact h03
      · exact le_trans h03 hrel
    · have hkc_in : c_in[kc]'(by clear * - hkcM hclen; omega) ∈ c_next := Multiset.mem_coe.mp (hcnms ▸ Multiset.mem_coe.mpr
        (list_set_pop_mem_other c_in (by clear * - hhcM hclen; omega) (by clear * - hjcM hclen; omega)
          (by clear * - hkcM hclen; omega) hkc_hc hkc_jc c0'))
      rcases list_head_rel_of_pairwise hcnpw hne hkc_in with heq | hrel
      · rw [← heq]; exact hkc3
      · exact le_trans hkc3 hrel
  have hb_dsum : (b_next.map S5Item.deg).sum + bj.deg = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [bj] at h1 ⊢; clear * - h1; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + bj.deg = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, c0'] at h1
    dsimp only [c0, bj, cj] at h1 ⊢; clear * - h1 he hlt; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hc0'_dF : c0'.dF = 2 + bj.dF + cj.dF + c0.dF := by simp only [c0', op, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hc0'_ds : c0'.ds = (bj.deg - 2) + bj.ds + cj.ds + c0.ds := by simp only [c0', op, S5Item.ds, s5OpsDS, s5OpDS]
  refine ⟨b_next, c_next, hbn_len, hcn_len, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
    hc0'_in, hbn_eq, hcn_eq,
    by dsimp only [bj] at hb_dsum hx3 ⊢; clear * - hb_dsum hsum1 hsr_ge hx3 hM4; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS, bj] at hds_b hds_c hc0'_ds ⊢; clear * - hds_b hds_c hc0'_ds hsr_ge; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hc0'_dF hM4; omega,
    by clear * - hsrc hx3 hM4; omega, by clear * - hsrb hx3 hM4; omega⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have hb'_eq : c0'.bExt = (bj.deg + bj.dbw) ::ₘ (bj.bExt + cj.bExt) + c0.bExt := by
      simp only [c0', op, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h3
    have h23' := add_left_cancel (show (bj.bExt + cj.bExt + c0.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (bj.bExt + cj.bExt + c0.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {bj.deg + bj.dbw}) by
      dsimp only [s5ItemsBExt] at *; calc _ = (bj.bExt + (b_next.map S5Item.bExt).sum) + (cj.bExt + (c0.bExt + (c_next.map S5Item.bExt).sum)) := by abel
        _ = (b_cur.map S5Item.bExt).sum + (({bj.deg + bj.dbw} + (bj.bExt + cj.bExt) + c0.bExt) + (c_in.map S5Item.bExt).sum) := by rw [h2, h3]
        _ = _ := by abel)
    have h1' : s5ItemsWMs b_next + {bj.deg + bj.dbw} = s5ItemsWMs b_cur := by
      dsimp only [s5ItemsWMs]; rw [add_comm, Multiset.singleton_add]; exact h1
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {bj.deg + bj.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {bj.deg + bj.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : c0'.deg + c0'.dbc = c0.deg + c0.dbc := by
      simp only [c0', op, S5Item.dbc, s5OpsDBC, s5OpDBC]; dsimp only [c0, bj, cj]; clear * - he hlt; omega
    rw [h0eq] at h1
    have h1' : s5ItemsCMs c_next + {cj.deg + cj.dbc} = s5ItemsCMs c_in := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      simpa [s5ItemsCMs, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (c0.deg + c0.dbc)).mp h1s
    have hc'_eq : c0'.cExt = (cj.deg + cj.dbc) ::ₘ (bj.cExt + cj.cExt) + c0.cExt := by
      simp only [c0', op, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt]
    rw [hc'_eq, ← Multiset.singleton_add] at h3
    have h23' := add_left_cancel (show (bj.cExt + cj.cExt + c0.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (bj.cExt + cj.cExt + c0.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) by
      dsimp only [s5ItemsCExt] at *; calc _ = (bj.cExt + (b_next.map S5Item.cExt).sum) + (cj.cExt + (c0.cExt + (c_next.map S5Item.cExt).sum)) := by abel
        _ = (b_cur.map S5Item.cExt).sum + (({cj.deg + cj.dbc} + (bj.cExt + cj.cExt) + c0.cExt) + (c_in.map S5Item.cExt).sum) := by rw [h2, h3]
        _ = _ := by abel)
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {cj.deg + cj.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']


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


private lemma s5Lex_to_deg_pw {L : List S5Item} (h : List.Pairwise s5LexItems L) :
    List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
  h.imp (fun hab => by dsimp only [s5LexItems] at hab; omega)


private lemma s5ItemO_cons_of_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemO ⟨d, op :: ops⟩ = s5OpDF op + s5ItemO ⟨d, ops⟩ := by
  simp [s5ItemO, h2]


private lemma s5_F3A_pairC_step_inv {M b₁ sr Dm jb hc jc : ℕ}
    (b c bn cn : List S5Item) (hM4 : 4 ≤ M)
    (hbl : b.length = M) (hcl : c.length = M)
    (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M)
    (hjb3 : 3 ≤ (b[jb]'(by clear * - hjbM hbl; omega)).deg)
    (hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr)
    (hDm1 : 1 ≤ Dm)
    (hb1op : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hcj_op1 : ∀ op ∈ ((c)[jc]'(by clear * - hjcM hcl; omega)).ops, s5OpDF op = 1)
    (hbd2 : ∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1)
    (hb_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ w.dF)
    (hubb : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hDm3_in : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hbn_eq : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hcn_eq : (((c)[jc]'(by clear * - hjcM hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'(by clear * - hjcM hcl; omega)).deg),
        S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg ((c)[jc]'(by clear * - hjcM hcl; omega)).deg
          (b[jb]'(by clear * - hjbM hbl; omega)).ops ((c)[jc]'(by clear * - hjcM hcl; omega)).ops ::
          ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
    (hc0'_in : ⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'(by clear * - hjcM hcl; omega)).deg),
        S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg ((c)[jc]'(by clear * - hjcM hcl; omega)).deg
          (b[jb]'(by clear * - hjbM hbl; omega)).ops ((c)[jc]'(by clear * - hjcM hcl; omega)).ops ::
          ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ∈ cn) :
    let bj := b[jb]'(by clear * - hjbM hbl; omega)
    let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
    let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
    let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
    let Dm1 := max Dm (2 + bj.u1 + cj.u1)
    (∀ it ∈ bn, it ∈ b) ∧
    (∀ it ∈ cn, it = c0' ∨ it ∈ c) ∧
    s5OpDF op = 2 + bj.u1 + cj.u1 ∧
    s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 ∧
    c0'.u1 = c0.u1 ∧
    (∀ it ∈ bn, ∀ q ∈ it.ops, s5OpDF q = 1) ∧
    (∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ Dm1) ∧
    (∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1) ∧
    3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ ∧
    (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg ∧
    (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
    (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) := by
  intro bj cj c0 op c0' Dm1
  have _ := hbnlex; have _ := hcnlex; have _ := hDm1
  have hbpw := s5Lex_to_deg_pw hblex
  have hcpw := s5Lex_to_deg_pw hclex
  have hbj_u1 : bj.dF = bj.u1 :=
    (s5Item_u1_only_O0 bj (hb1op _ (List.getElem_mem _))).2.symm
  have hcj_u1 : cj.dF = cj.u1 :=
    (s5Item_u1_only_O0 cj hcj_op1).2.symm
  have hop_df : s5OpDF op = 2 + bj.u1 + cj.u1 := by
    simp only [op, s5OpDF]; change 2 + bj.dF + cj.dF = 2 + bj.u1 + cj.u1; rw [hbj_u1, hcj_u1]
  have hc0'_O : s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 := by
    have hge2 : 2 ≤ s5OpDF op := by clear * - hop_df; omega
    have h1 := s5ItemO_cons_of_ge2 (c0.deg - (bj.deg - cj.deg)) op c0.ops hge2
    change s5ItemO ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩ = 2 + bj.u1 + cj.u1 + s5ItemO c0
    rw [h1, hop_df]; rfl
  have hc0'_u1 : c0'.u1 = c0.u1 := by
    have h1 : s5OpDF op ≠ 1 := by clear * - hop_df; omega
    simp [c0', S5Item.u1, s5ItemU1, h1]
  have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
    have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
  have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
    have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hc_in
    · exact Or.inl rfl
    · exact Or.inr (Multiset.mem_coe.mp hc_in)
  refine ⟨hbn_sub, hcn_mem, hop_df, hc0'_O, hc0'_u1,
    fun it hit => hb1op it (hbn_sub it hit),
    fun it hit q hq => by
      rcases hcn_mem it hit with rfl | hin
      · rcases List.mem_cons.mp hq with rfl | hrest
        · exact ⟨by clear * - hop_df; omega, le_trans (by clear * - hop_df; omega) (le_max_right _ _)⟩
        · have := hcops c0 (List.getElem_mem _) q hrest; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩
      · have := hcops it hin q hq; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩,
    fun z hz hzd2 => by
      rcases hbd2 z (hbn_sub z hz) hzd2 with h0 | ⟨w, hwer, hzw⟩
      · exact Or.inl h0
      · by_cases hwbj : w = bj
        · right; subst hwbj; rcases hb_rep with ⟨w', hw'_in, hw'3, hw'df⟩
          change bj.dF ≤ w'.dF at hw'df
          have hne : w' ≠ z := fun h => by rw [h] at hw'3; clear * - hw'3 hzd2; omega
          exact ⟨w', (List.mem_erase_of_ne hne).mpr hw'_in, by clear * - hzw hw'df; omega⟩
        · right; refine ⟨w, ?_, hzw⟩
          change 3 ≤ bj.deg at hjb3
          have hne_bz : bj ≠ z := fun h => by rw [← h] at hzd2; clear * - hzd2 hjb3; omega
          have hms : (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) = ((b.erase z : List S5Item) : Multiset S5Item) := by
            have h1 := congrArg (fun ms : Multiset S5Item => ms.erase z) hbn_eq
            rw [Multiset.erase_cons_tail _ hne_bz, Multiset.coe_erase, Multiset.coe_erase] at h1; exact h1
          have hwm : w ∈ (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) := by rw [hms]; exact Multiset.mem_coe.mpr hwer
          rcases Multiset.mem_cons.mp hwm with rfl | hw'; exact absurd rfl hwbj; exact Multiset.mem_coe.mp hw',
    by
      change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_eq
      change 3 ≤ bj.deg at hjb3; change bj.deg - 2 ≤ sr at hsr_ge
      have hdf_b := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hbn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdf_b
      dsimp only [s5ItemsDF] at hubb ⊢; clear * - hubb hdf_b hjb3 hsr_ge; omega,
    by
      rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
      rw [← heq]; by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbl; omega) (by clear * - hM4 hbl; omega),
    by
      rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
      · rw [h]; dsimp only [c0']
        have hle : c0.deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
          cases hc with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hhcM hcl; omega)
        clear * - hle; omega
      · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
        rw [← heq]; cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi,
    fun h3 => by
      dsimp only [Dm1] at h3 ⊢
      by_cases hle : Dm ≤ 2 + bj.u1 + cj.u1
      · exact ⟨c0', hc0'_in, by rw [hc0'_O, max_eq_right hle]; omega⟩
      · have hmax : max Dm (2 + bj.u1 + cj.u1) = Dm := max_eq_left (by clear * - hle; omega)
        rcases hDm3_in (by clear * - h3 hmax; omega) with ⟨y, hy_in, hy_O⟩
        by_cases hyc0 : y = c0
        · subst hyc0; exact ⟨c0', hc0'_in, by rw [hc0'_O, hmax]; clear * - hy_O; omega⟩
        · have hne_cj : y ≠ cj := fun h => by
            rw [h] at hy_O; have := (s5Item_u1_only_O0 cj hcj_op1).1; clear * - this hy_O h3 hmax; omega
          have hy_cn : y ∈ cn := by
            have hcnt := congrArg (fun ms : Multiset S5Item => ms.count y) hcn_eq
            change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count y =
              (c0' ::ₘ (c : Multiset S5Item)).count y at hcnt
            simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
            rw [if_neg hne_cj, if_neg hyc0] at hcnt
            have hpos : 0 < c.count y := List.count_pos_iff.mpr hy_in
            exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
          exact ⟨y, hy_cn, by rw [hmax]; exact hy_O⟩⟩


private lemma s5h_getElem_deg_le_zero {L : List S5Item}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) {i : ℕ} (hi : i < L.length) (h0 : 0 < L.length) :
    (L[i]'hi).deg ≤ (L[0]'h0).deg := by
  cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hpw (Nat.zero_lt_succ m) hi


private lemma s5h_getElem_deg_le_of_le {L : List S5Item}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) {i j : ℕ} (hij : i ≤ j) (hi : i < L.length) (hj : j < L.length) :
    (L[j]'hj).deg ≤ (L[i]'hi).deg := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact list_pairwise_ge_getElem hpw hlt hj


private lemma s5_fam3_AB_sums {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
    (hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁) :
    (∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) =
      (M : ℤ) + (sr : ℤ) + (c₁ : ℤ) - 2 * (s5DcapAll b c : ℤ) - 1) ∧
    (∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) =
      (M : ℤ) + (sr : ℤ) + (b₁ : ℤ) - 2 * (s5DcapAll b c : ℤ) - 1) ∧
    ((∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg -
        ((c)[i.val]'(by clear * - i hcl; omega)).deg)) + s5DcapAll b c = sr + c₁) ∧
    ((∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg -
        (b[i.val]'(by clear * - i hbl; omega)).deg)) + s5DcapAll b c = sr + b₁) := by
  have hsb : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)) = 1 + sr + c₁ := by
    have h1 : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)) + 2 * M = (b.map S5Item.deg).sum := by
      have hof : (b.map S5Item.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
      rw [hof, show 2 * M = ∑ _ : Fin M, 2 by simp [mul_comm], ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); omega
    clear * - h1 hs1; omega
  have hsc : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = 1 + sr + b₁ := by
    have h1 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) + 2 * M = (c.map S5Item.deg).sum := by
      have hof : (c.map S5Item.deg).sum = ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
      rw [hof, show 2 * M = ∑ _ : Fin M, 2 by simp [mul_comm], ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      have := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
    clear * - h1 hs1 hs2; omega
  have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
      (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
    have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 hc0
    rw [hdc, ← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hbl, hcl])
    intro i hi _; simp
  have hsb_z : (∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)) = (1 : ℤ) + sr + c₁ := by
    have h := congrArg (Nat.cast (R := ℤ)) hsb
    push_cast at h
    rw [← h]; apply Finset.sum_congr rfl; intro i _
    have := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); omega
  have hsc_z : (∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2)) = (1 : ℤ) + sr + b₁ := by
    have h := congrArg (Nat.cast (R := ℤ)) hsc
    push_cast at h
    rw [← h]; apply Finset.sum_congr rfl; intro i _
    have := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
  have hzip_z : (∑ i : Fin M, min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
      ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2)) = (s5DcapAll b c : ℤ) + 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) hzip
    push_cast at h
    rw [← h]; apply Finset.sum_congr rfl; intro i _
    have h1 := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
    have h2 := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
  have h1z : (∑ _ : Fin M, (1 : ℤ)) = (M : ℤ) := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsb_z, hzip_z, h1z]; omega
  · rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsc_z, hzip_z, h1z]; omega
  · have hpt : ∀ i : Fin M,
        ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) +
        min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) =
        (b[i.val]'(by clear * - i hbl; omega)).deg - 2 := fun i => by
      have h1 := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      have h2 := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, hzip, hsb] at hs; clear * - hs; omega
  · have hpt : ∀ i : Fin M,
        (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) +
        min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) =
        ((c)[i.val]'(by clear * - i hcl; omega)).deg - 2 := fun i => by
      have h1 := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      have h2 := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, hzip, hsc] at hs; clear * - hs; omega


private lemma s5_fam3_exists_pos_int {M : ℕ} (f : Fin M → ℤ)
    (hpos : (0 : ℤ) < ∑ i : Fin M, f i) : ∃ i : Fin M, (1 : ℤ) ≤ f i := by
  by_contra hno; push Not at hno
  have hle : ∑ i : Fin M, f i ≤ ∑ _ : Fin M, (0 : ℤ) :=
    Finset.sum_le_sum (fun i _ => by have := hno i; omega)
  simp at hle; omega


private lemma s5_fam3_filter_len_eq_sum {M : ℕ} (L : List S5Item) (hL : L.length = M)
    (P : S5Item → Prop) [DecidablePred P] :
    (L.filter (fun z => decide (P z))).length =
      ∑ i : Fin M, if P (L[i.val]'(by rw [hL]; exact i.isLt)) then (1 : ℕ) else 0 := by
  have h1 : ∀ l : List S5Item, (l.filter (fun z => decide (P z))).length =
      (l.map (fun z => if P z then (1 : ℕ) else 0)).sum := by
    intro l; induction l with | nil => simp | cons a r ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
      split_ifs <;> simp [ih, add_comm]
  rw [h1, ← List.sum_ofFn]; congr 1
  apply List.ext_getElem (by simp [hL]); intro i hi _; simp


private lemma s5_fam3_count_eq_filter (L : List S5Item) (x : S5Item) :
    L.count x = (L.filter (fun z => decide (z = x))).length := by
  rw [List.count_eq_length_filter]; congr 1


private lemma s5_fam3_pw_getElem {α : Type*} {R : α → α → Prop} {L : List α}
    (hpw : List.Pairwise R L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    R (L[i]'(lt_trans hij hj)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (lt_trans hij hj) hj hij


private lemma s5_fam3_itemO_cons_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemO ⟨d, op :: ops⟩ = s5ItemO ⟨d, ops⟩ + s5OpDF op := by
  simp only [s5ItemO, List.filter_cons, decide_eq_true_eq, if_pos h2, List.map_cons, List.sum_cons]; omega


private lemma s5_fam3_itemU1_cons_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemU1 ⟨d, op :: ops⟩ = s5ItemU1 ⟨d, ops⟩ := by
  simp only [s5ItemU1, List.filter_cons, decide_eq_true_eq, if_neg (show ¬ (s5OpDF op = 1) by omega)]


private lemma s5_fam3_coe_append_singleton {α : Type*} (L : List α) (x : α) :
    ((L ++ [x] : List α) : Multiset α) = x ::ₘ (L : Multiset α) := by
  rw [← Multiset.coe_add, add_comm]; rfl


private lemma s5_fam3_sorted_perm_eq {l1 l2 : List ℕ}
    (hp1 : List.Pairwise (· ≥ ·) l1) (hp2 : List.Pairwise (· ≥ ·) l2) (hp : l1.Perm l2) :
    l1 = l2 :=
  hp.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hp1 hp2


private lemma s5_fam3_getElem_deg_eq (L : List S5Item) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (h : i = j) : (L[i]'hi).deg = (L[j]'hj).deg := by subst h; rfl


private lemma s5_fam3_set_eq_take_cons_drop {α : Type*} :
    ∀ (l : List α) (n : ℕ) (a : α), n < l.length →
      l.set n a = l.take n ++ a :: l.drop (n + 1) := by
  intro l; induction l with
  | nil => intro _ _ h; simp at h
  | cons x r ih =>
    intro n a h
    cases n with
    | zero => rfl
    | succ m =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      congr 1; exact ih m a (by simp at h; omega)


private lemma s5_fam3_exists_two_idx {M : ℕ} (L : List S5Item) (hL : L.length = M)
    (P : S5Item → Prop) [DecidablePred P]
    (h2 : 2 ≤ (L.filter (fun z => decide (P z))).length) :
    ∃ i j : Fin M, i ≠ j ∧ P (L[i.val]'(by clear * - i hL; omega)) ∧ P (L[j.val]'(by clear * - j hL; omega)) := by
  let S : Finset (Fin M) := Finset.univ.filter (fun i => P (L[i.val]'(by clear * - i hL; omega)))
  have hcard : S.card = (L.filter (fun z => decide (P z))).length := by
    rw [s5_fam3_filter_len_eq_sum L hL P, Finset.card_filter]
  have hlt : 1 < S.card := by omega
  rcases Finset.one_lt_card.mp hlt with ⟨i, hi, j, hj, hne⟩
  exact ⟨i, j, hne, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩


private lemma s5_fam3_zip_sub_le_perm :
    ∀ (x y z : List ℕ), x.length = y.length → List.Pairwise (· ≥ ·) x → List.Pairwise (· ≥ ·) y →
      y.Perm z → (List.zipWith (· - ·) y x).sum ≤ (List.zipWith (· - ·) z x).sum := by
  intro x; induction x with
  | nil => intro y z hxy _ _ hp; simp
  | cons a xr ih =>
    intro y z hxy hpx hpy hp
    rcases y with _ | ⟨b, yr⟩; · simp at hxy
    have hxy' : xr.length = yr.length := by simp at hxy; exact hxy
    have hpx' := List.pairwise_cons.mp hpx
    have hpy' := List.pairwise_cons.mp hpy
    have hb_mem : b ∈ z := hp.subset (by simp)
    rcases List.append_of_mem hb_mem with ⟨z1, z2, rfl⟩
    cases z1 with
    | nil =>
      simp only [List.nil_append, List.zipWith_cons_cons, List.sum_cons] at hp ⊢
      have hp' : yr.Perm z2 := hp.cons_inv
      have hih := ih yr z2 hxy' hpx'.2 hpy'.2 hp'
      clear * - hih; omega
    | cons c z1r =>
      -- Swap `c` (at head of `z`) with `b` (inside `z1r ++ b :: z2`)!
      have hlen_z : (c :: (z1r ++ b :: z2)).length = (b :: yr).length := hp.length_eq.symm
      have hlen_tail : (z1r ++ b :: z2).length = xr.length := by
        simp only [List.length_cons, List.length_append] at hlen_z hxy' ⊢; clear * - hlen_z hxy'; omega
      have hpos_x : z1r.length < xr.length := by
        simp only [List.length_append, List.length_cons] at hlen_tail; clear * - hlen_tail; omega
      have hax : a ≥ xr[z1r.length]'hpos_x := hpx'.1 _ (List.getElem_mem _)
      have hbc : b ≥ c := by
        have hc_mem : c ∈ b :: yr := hp.symm.subset (by simp)
        rcases List.mem_cons.mp hc_mem with rfl | hcr
        · exact le_rfl
        · exact hpy'.1 c hcr
      -- Compare zipWith sums on `(c :: z1r ++ b :: z2)` vs `(b :: z1r ++ c :: z2)`:
      have hswap_le : (List.zipWith (· - ·) (b :: (z1r ++ c :: z2)) (a :: xr)).sum ≤
          (List.zipWith (· - ·) (c :: (z1r ++ b :: z2)) (a :: xr)).sum := by
        simp only [List.zipWith_cons_cons, List.sum_cons]
        have hsplit : ∀ (u : List ℕ) (v1 v2 : List ℕ) (m1 m2 : ℕ) (h : (v1 ++ m1 :: v2).length = u.length),
            (List.zipWith (· - ·) (v1 ++ m1 :: v2) u).sum + (m2 - u[v1.length]'(by simp only [List.length_append, List.length_cons] at h; omega)) =
            (List.zipWith (· - ·) (v1 ++ m2 :: v2) u).sum + (m1 - u[v1.length]'(by simp only [List.length_append, List.length_cons] at h; omega)) := by
          intro u; induction u with
          | nil => intro v1 _ _ _ h; simp at h
          | cons u0 ur ihu =>
            intro v1 v2 m1 m2 h
            cases v1 with
            | nil => simp only [List.nil_append, List.zipWith_cons_cons, List.sum_cons, List.length_nil, List.getElem_cons_zero]; omega
            | cons v0 vr =>
              simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, List.length_cons, List.getElem_cons_succ]
              have h' : (vr ++ m1 :: v2).length = ur.length := by
                simp only [List.length_cons, List.length_append] at h ⊢; clear * - h; omega
              have := ihu vr v2 m1 m2 h'; clear * - this; omega
        have hs := hsplit xr z1r z2 c b (by simp only [List.length_append, List.length_cons] at hlen_tail ⊢; exact hlen_tail)
        clear * - hs hax hbc; omega
      have hp_sw : yr.Perm (z1r ++ c :: z2) := by
        have h1 : (b :: yr).Perm (b :: (z1r ++ c :: z2)) := by
          refine hp.trans ?_
          have h2 : (c :: (z1r ++ b :: z2)).Perm (c :: b :: (z1r ++ z2)) :=
            List.Perm.cons c List.perm_middle
          have h3 : (c :: b :: (z1r ++ z2)).Perm (b :: c :: (z1r ++ z2)) := List.Perm.swap b c _
          have h4 : (b :: c :: (z1r ++ z2)).Perm (b :: (z1r ++ c :: z2)) :=
            List.Perm.cons b List.perm_middle.symm
          exact h2.trans (h3.trans h4)
        exact h1.cons_inv
      have hih := ih yr (z1r ++ c :: z2) hxy' hpx'.2 hpy'.2 hp_sw
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons] at hswap_le ⊢
      clear * - hih hswap_le; omega


private lemma s5_fam3_perm_sub_le {N : ℕ} (b c : List S5Item) (hbl : b.length = N) (hcl : c.length = N)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (f : Fin N → ℕ)
    (hf_ms : (List.ofFn f : Multiset ℕ) = (c.map S5Item.deg : Multiset ℕ)) :
    (∑ i : Fin N, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) ≤
      ∑ i : Fin N, (f i - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
  have hbpw : List.Pairwise (· ≥ ·) (b.map S5Item.deg) :=
    (List.pairwise_map.mpr (hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))))
  have hcpw : List.Pairwise (· ≥ ·) (c.map S5Item.deg) :=
    (List.pairwise_map.mpr (hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))))
  have hperm : (c.map S5Item.deg).Perm (List.ofFn f) := Multiset.coe_eq_coe.mp hf_ms.symm
  have hle := s5_fam3_zip_sub_le_perm (b.map S5Item.deg) (c.map S5Item.deg) (List.ofFn f)
    (by simp [hbl, hcl]) hbpw hcpw hperm
  have h1 : (List.zipWith (· - ·) (c.map S5Item.deg) (b.map S5Item.deg)).sum =
      ∑ i : Fin N, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  have h2 : (List.zipWith (· - ·) (List.ofFn f) (b.map S5Item.deg)).sum =
      ∑ i : Fin N, (f i - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
  rw [h1, h2] at hle; exact hle


private lemma s5_fam3_dc_ge_M {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hb0 : 4 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hover : s5DcapAll b c < sr) :
    M ≤ s5DcapAll b c ∧ 4 ≤ b₁ ∧ 4 ≤ c₁ ∧ s5ItemsDF b + 4 ≤ b₁ ∧
    (∀ jb kb : Fin M, kb ≠ jb →
      (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF →
      2 * (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1) ≤ b₁ + 1) := by
  have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0; omega) (by clear * - hc0; omega)
  have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
      (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
    rw [hdc, ← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  have hM_le : M ≤ s5DcapAll b c := by
    have hpt : ∀ i : Fin M, (if i.val = 0 then 2 else 1) ≤
        min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
      by_cases h0 : i.val = 0
      · rw [if_pos h0]; simp only [h0]; clear * - hb0 hc0; omega
      · rw [if_neg h0]; have h1 := hb3 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have h2 := hc3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    have hval : (∑ i : Fin M, if i.val = 0 then 2 else 1) = M + 1 := by
      have h1 : ∀ i : Fin M, (if i.val = 0 then 2 else 1) = 1 + if (⟨0, by clear * - hM4; omega⟩ : Fin M) = i then 1 else 0 := fun i => by
        by_cases h : i.val = 0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
        · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq]; simp
    rw [hval, hzip] at hs; clear * - hs; omega
  have hDb4 : s5ItemsDF b + 4 ≤ b₁ := by clear * - hM_le hover hub_b; omega
  refine ⟨hM_le, by clear * - hM_le hover hsrb; omega, by clear * - hM_le hover hsrc; omega, hDb4, fun jb kb hne hle => ?_⟩
  have hpair : (b[jb.val]'(by clear * - jb hbl; omega)).dF + (b[kb.val]'(by clear * - kb hbl; omega)).dF ≤ s5ItemsDF b := by
    have hfn : s5ItemsDF b = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).dF := by
      dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
    rw [hfn]
    have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => (b[i.val]'(by clear * - i hbl; omega)).dF)
      (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
    rw [Finset.sum_pair hne.symm] at hsub; exact hsub
  have hu1 : (b[jb.val]'(by clear * - jb hbl; omega)).u1 = (b[jb.val]'(by clear * - jb hbl; omega)).dF :=
    (s5Item_u1_only_O0 _ (hb_op1 _ (List.getElem_mem _))).2
  rw [hu1]; clear * - hpair hle hDb4; omega


private lemma s5_fam3_cap_dichotomy {M sr b₁ c₁ xb yc K : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hxb3 : 3 ≤ xb) (hyc3 : 3 ≤ yc) (hyx : yc ≤ xb)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg) (hc_rng : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ xb + yc)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) (hub_cK : 3 + sr + K ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hex_lt : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc))) < sr - s5DcapAll b c) :
    (xb = 3 ∧ yc = 3) ∨
    (xb = 4 ∧ yc = 3 ∧ 6 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
      (sr - s5DcapAll b c) + 3 + K ≤ (c.filter (fun z => decide (z.deg = 3))).length ∧
      2 ≤ (b.filter (fun z => decide (z.deg = 4))).length ∧
      c₁ + 1 ≤ M) ∨
    (xb = 5 ∧ yc = 3 ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 8 ∧
      (sr - s5DcapAll b c) + 3 + K ≤ 2 * (c.filter (fun z => decide (z.deg = 3))).length ∧
      s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 5))).length ∧
      13 ≤ b₁ + c₁ ∧
      ∃ i2 : Fin M, (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 5 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 8) ∨
    (xb = 6 ∧ yc = 4 ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 10 ∧
      (sr - s5DcapAll b c) + 3 + K ≤ (c.filter (fun z => decide (z.deg = 4))).length ∧
      2 ≤ (b.filter (fun z => decide (z.deg = 6))).length ∧
      c₁ + 1 ≤ M + (c.filter (fun z => decide (z.deg = 4))).length) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := (hc_rng it hit).1; clear * - this hyc3; omega
  rcases s5_fam3_AB_sums b c hM4 hbl hcl hb2 hc2
      (by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb3; omega)
      (by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).1; clear * - this hyc3; omega)
      hs1 hs2 with ⟨hAsum, hBsum, hSsum, _⟩
  let bcap : Fin M → ℕ := fun i => min (b[i.val]'(by clear * - i hbl; omega)).deg (xb + yc)
  have hcap_split : ∀ i : Fin M,
      ((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 =
      (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) +
        (((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc) : ℕ) : ℤ) := fun i => by
    have hci := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2
    dsimp only [bcap]; clear * - hci; omega
  have hAcap_ge : ((sr - s5DcapAll b c : ℕ) : ℤ) + 3 + (K : ℤ) ≤
      ∑ i : Fin M, (((bcap i : ℤ) - 2) -
        2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
    have hsp := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hcap_split i)
    rw [hAsum, Finset.sum_add_distrib] at hsp
    have hex_z : (∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc) : ℕ) : ℤ)) =
        ((∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc)) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hex_z] at hsp; clear * - hsp hub_cK hover hex_lt; omega
  have hBcap_ge : (4 : ℤ) + (s5ItemsDF b : ℤ) ≤
      ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
    have hEq : ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) =
        ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
      apply Finset.sum_congr rfl; intro i _
      have hci := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2
      dsimp only [bcap]; clear * - hci; omega
    rw [hEq, hBsum]; clear * - hub_b hover; omega
  rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hAcap_ge) with ⟨i1, hi1⟩
  have hBpos : (0 : ℤ) < ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
      2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
    clear * - hBcap_ge; omega
  rcases s5_fam3_exists_pos_int _ hBpos with ⟨i2, hi2⟩
  have hbx1 : xb ≤ bcap i1 ∧ bcap i1 ≤ xb + yc := by
    have := hb_ge _ (List.getElem_mem (l := b) (n := i1.val) (by clear * - i1 hbl; omega)); dsimp only [bcap]; omega
  have hbx2 : xb ≤ bcap i2 ∧ bcap i2 ≤ xb + yc := by
    have := hb_ge _ (List.getElem_mem (l := b) (n := i2.val) (by clear * - i2 hbl; omega)); dsimp only [bcap]; omega
  have hcy1 := hc_rng _ (List.getElem_mem (l := c) (n := i1.val) (by clear * - i1 hcl; omega))
  have hcy2 := hc_rng _ (List.getElem_mem (l := c) (n := i2.val) (by clear * - i2 hcl; omega))
  have hmono : (bcap i2 ≤ bcap i1 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg ≤ ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg) ∨
      (bcap i1 ≤ bcap i2 ∧ ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg) := by
    by_cases hle : i1.val ≤ i2.val
    · left; refine ⟨?_, s5h_getElem_deg_le_of_le hcpw hle (by clear * - i1 hcl; omega) (by clear * - i2 hcl; omega)⟩
      have := s5h_getElem_deg_le_of_le hbpw hle (by clear * - i1 hbl; omega) (by clear * - i2 hbl; omega)
      dsimp only [bcap]; omega
    · right; refine ⟨?_, s5h_getElem_deg_le_of_le hcpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hcl; omega) (by clear * - i1 hcl; omega)⟩
      have := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i1 hbl; omega)
      dsimp only [bcap]; omega
  have hi1_lin : ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg < bcap i1 ∧
      2 * ((c)[i1.val]'(by clear * - i1 hcl; omega)).deg ≤ bcap i1 + 2 := by
    clear * - hxb3 hyc3 hbx1 hcy1 hi1; omega
  have hi2_lin : bcap i2 < ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg ∧
      2 * bcap i2 ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg + 2 := by
    clear * - hxb3 hyc3 hbx2 hcy2 hi2; omega
  have hcases : (xb = 3 ∧ yc = 3) ∨
      (xb = 4 ∧ yc = 3 ∧ bcap i2 = 4 ∧ 6 ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg) ∨
      (xb = 5 ∧ yc = 3 ∧ bcap i2 = 5 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 8) ∨
      (xb = 6 ∧ yc = 4 ∧ bcap i2 = 6 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 10) := by
    rcases hmono with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> (clear * - hxb3 hyc3 hyx hbx1 hbx2 hcy1 hcy2 hi1_lin hi2_lin hm1 hm2; omega)
  have hc0_ge : ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg :=
    s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
  rcases hcases with h33 | ⟨hxb4, hyc3', hbi2, hci2⟩ | ⟨hxb5, hyc3', hbi2, hci2⟩ | ⟨hxb6, hyc4, hbi2, hci2⟩
  · exact Or.inl h33
  · right; left
    refine ⟨hxb4, hyc3', by clear * - hci2 hc0_ge; omega, ?_, ?_, ?_⟩
    · have hptA : ∀ i : Fin M,
          (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          dsimp only [bcap] at *; clear * - hxb4 hyc3' hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at *; clear * - hxb4 hyc3' hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
      have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) =
          ((c.filter (fun z => decide (z.deg = 3))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hAcap_ge hs; omega
    · have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then (2 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb4 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then (2 : ℤ) else 0) =
          2 * ((b.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 4)]; push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      rw [hcnt] at hs; clear * - hBcap_ge hs; omega
    · have hptS : ∀ i : Fin M,
          ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤
          ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc)) + 1 := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          clear * - hxb4 hyc3' hbi hci hge hci2; omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at hbi2; clear * - hxb4 hyc3' hbi hci hleb hbi2; omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptS i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
      clear * - hs hSsum hex_lt hover; omega
  · right; right; left
    have h58_cnt : 4 ≤ (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℕ) else 0) := by
      have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb5 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcast : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℤ) else 0) =
          ((∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℕ) else 0 : ℕ) : ℤ) := by
        push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcast] at hs; clear * - hBcap_ge hs; omega
    have h13 : 13 ≤ b₁ + c₁ := by
      have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl
        (by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb5; omega)
        (by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).1; clear * - this hyc3'; omega)
      have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
        rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
      have hpt : ∀ i : Fin M, (1 + if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then 2 else 0) ≤
          min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        clear * - hxb5 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hzip] at hs
      have h2 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then 2 else 0) =
          2 * ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℕ) else 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      rw [h2] at hs; clear * - hs h58_cnt hover hub_b hub_cK; omega
    refine ⟨hxb5, hyc3', by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2; clear * - hxb5 hyc3' hci2 hc0_ge this; omega, ?_, ?_, h13, i2, ?_, hci2⟩
    · have hptA : ∀ i : Fin M,
          (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (2 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          dsimp only [bcap] at *; clear * - hxb5 hyc3' hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at *; clear * - hxb5 hyc3' hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
      have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (2 : ℤ) else 0) =
          2 * ((c.filter (fun z => decide (z.deg = 3))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]; push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
      rw [hcnt] at hs; clear * - hAcap_ge hs; omega
    · have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb5 hyc3' hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 then (1 : ℤ) else 0) =
          ((b.filter (fun z => decide (z.deg = 5))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 5)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hBcap_ge hs; omega
    · dsimp only [bcap] at hbi2; clear * - hbi2 hxb5 hyc3'; omega
  · right; right; right
    refine ⟨hxb6, hyc4, by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2; clear * - hxb6 hyc4 hci2 hc0_ge this; omega, ?_, ?_, ?_⟩
    · have hptA : ∀ i : Fin M,
          (((bcap i : ℤ) - 2) - 2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          dsimp only [bcap] at *; clear * - hxb6 hyc4 hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at *; clear * - hxb6 hyc4 hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
      have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) =
          ((c.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hAcap_ge hs; omega
    · have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min ((bcap i : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 6 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        dsimp only [bcap]; clear * - hxb6 hyc4 hbi hci; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
      have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 6 then (1 : ℤ) else 0) =
          ((b.filter (fun z => decide (z.deg = 6))).length : ℤ) := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 6)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      rw [hcnt] at hs; clear * - hBcap_ge hs; omega
    · have hptS : ∀ i : Fin M,
          ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤
          ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc)) + 1 +
            (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then 1 else 0) := fun i => by
        have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          clear * - hxb6 hyc4 hbi hci hge hci2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          dsimp only [bcap] at hbi2; clear * - hxb6 hyc4 hbi hci hleb hbi2; split_ifs <;> omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptS i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4)] at hs
      clear * - hs hSsum hex_lt hover; omega


private lemma s5_fam3_cap_dichotomy_c {M sr b₁ c₁ xb yc : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hxb3 : 3 ≤ xb) (hyc3 : 3 ≤ yc) (hyx : yc ≤ xb)
    (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + yc) (hc_ge : ∀ it ∈ c, yc ≤ it.deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hex_le : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc))) ≤ sr - s5DcapAll b c) :
    (xb = 3 ∧ yc = 3) ∨
    (yc < xb ∧ (sr - s5DcapAll b c) + c₁ ≤ M + (c.filter (fun z => decide (z.deg = yc))).length * (xb - yc - 1)) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := hc_ge it hit; clear * - this hyc3; omega
  rcases s5_fam3_AB_sums b c hM4 hbl hcl hb2 hc2
      (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; clear * - this hxb3; omega)
      (by have := hc_ge _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hyc3; omega)
      hs1 hs2 with ⟨hAsum, hBsum, hSsum, _⟩
  let ccap : Fin M → ℕ := fun i => min ((c)[i.val]'(by clear * - i hcl; omega)).deg (xb + yc)
  have hAcap_ge : (4 : ℤ) ≤ ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
      2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) := by
    have hEq : ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) =
        ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
      apply Finset.sum_congr rfl; intro i _
      have hbi := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).2
      dsimp only [ccap]; omega
    rw [hEq, hAsum]; omega
  have hBcap_ge : (3 : ℤ) ≤ ∑ i : Fin M, (((ccap i : ℤ) - 2) -
      2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) := by
    have hsp : ∀ i : Fin M,
        ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
          2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                  ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) =
        (((ccap i : ℤ) - 2) - 2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) +
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc) : ℕ) : ℤ) := fun i => by
      have hbi := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).2
      dsimp only [ccap]; omega
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsp i)
    rw [hBsum, Finset.sum_add_distrib] at hsum
    have hex_z : (∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc) : ℕ) : ℤ)) =
        ((∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc)) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hex_z] at hsum; clear * - hsum hub_b hover hex_le; omega
  rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hAcap_ge) with ⟨i1, hi1⟩
  rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hBcap_ge) with ⟨i2, hi2⟩
  have hbx1 := hb_rng _ (List.getElem_mem (l := b) (n := i1.val) (by clear * - i1 hbl; omega))
  have hbx2 := hb_rng _ (List.getElem_mem (l := b) (n := i2.val) (by clear * - i2 hbl; omega))
  have hcy1 : yc ≤ ccap i1 ∧ ccap i1 ≤ xb + yc := by
    have := hc_ge _ (List.getElem_mem (l := c) (n := i1.val) (by clear * - i1 hcl; omega)); dsimp only [ccap]; omega
  have hcy2 : yc ≤ ccap i2 ∧ ccap i2 ≤ xb + yc := by
    have := hc_ge _ (List.getElem_mem (l := c) (n := i2.val) (by clear * - i2 hcl; omega)); dsimp only [ccap]; omega
  have hmono : ((b[i2.val]'(by clear * - i2 hbl; omega)).deg ≤ (b[i1.val]'(by clear * - i1 hbl; omega)).deg ∧ ccap i2 ≤ ccap i1) ∨
      ((b[i1.val]'(by clear * - i1 hbl; omega)).deg ≤ (b[i2.val]'(by clear * - i2 hbl; omega)).deg ∧ ccap i1 ≤ ccap i2) := by
    by_cases hle : i1.val ≤ i2.val
    · left; refine ⟨s5h_getElem_deg_le_of_le hbpw hle (by clear * - i1 hbl; omega) (by clear * - i2 hbl; omega), ?_⟩
      have := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i1 hcl; omega) (by clear * - i2 hcl; omega)
      dsimp only [ccap]; omega
    · right; refine ⟨s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i1 hbl; omega), ?_⟩
      have := s5h_getElem_deg_le_of_le hcpw (i := i2.val) (j := i1.val) (by clear * - hle; omega) (by clear * - i2 hcl; omega) (by clear * - i1 hcl; omega)
      dsimp only [ccap]; omega
  have hi1_lin : ccap i1 < (b[i1.val]'(by clear * - i1 hbl; omega)).deg ∧
      2 * ccap i1 ≤ (b[i1.val]'(by clear * - i1 hbl; omega)).deg + 2 := by
    clear * - hxb3 hyc3 hbx1 hcy1 hi1; omega
  have hi2_lin : (b[i2.val]'(by clear * - i2 hbl; omega)).deg < ccap i2 ∧
      2 * (b[i2.val]'(by clear * - i2 hbl; omega)).deg ≤ ccap i2 + 2 := by
    clear * - hxb3 hyc3 hbx2 hcy2 hi2; omega
  have hcases : (xb = 3 ∧ yc = 3) ∨
      (yc < xb ∧ (b[i2.val]'(by clear * - i2 hbl; omega)).deg = xb ∧
        ((xb = 4 ∧ yc = 3 ∧ 6 ≤ ccap i2) ∨ (xb = 5 ∧ yc = 3 ∧ ccap i2 = 8) ∨ (xb = 6 ∧ yc = 4 ∧ ccap i2 = 10))) := by
    rcases hmono with ⟨hm1, hm2⟩ | ⟨hm1, hm2⟩ <;> (clear * - hxb3 hyc3 hyx hbx1 hbx2 hcy1 hcy2 hi1_lin hi2_lin hm1 hm2; omega)
  rcases hcases with h33 | ⟨hylt, hbi2, h456⟩
  · exact Or.inl h33
  · right; refine ⟨hylt, ?_⟩
    have hpt : ∀ i : Fin M,
        ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤
        1 + (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then xb - yc - 1 else 0) := fun i => by
      have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      have hci := hc_ge _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
      by_cases hle : i.val ≤ i2.val
      · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
        dsimp only [ccap] at h456
        rcases h456 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          (clear * - h1 h2 h3 hbi hci hge; split_ifs <;> omega)
      · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
        rcases h456 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
          (clear * - h1 h2 h3 hbi hci hleb hbi2; split_ifs <;> omega)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then xb - yc - 1 else 0) =
        (c.filter (fun z => decide (z.deg = yc))).length * (xb - yc - 1) := by
      rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = yc), Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
    rw [hcnt] at hs; clear * - hs hSsum hover; omega


private lemma s5_fam3_clean_cm_step {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (_hb1 : 4 ≤ b₁) (_hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hb0_4 : 4 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0_4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (jb kb : Fin M) (hkb_ne : kb ≠ jb)
    (hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF)
    (hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [])
    (hlt : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[jb.val]'(by clear * - jb hbl; omega)).deg)
    (hc0'_ge : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg + 1 ≤
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg -
      ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg))
    (hjb_box : (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) :
    let bj := b[jb.val]'(by clear * - jb hbl; omega)
    let cj := (c)[M - 1]'(by clear * - hM4 hcl; omega)
    let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
    let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
    let Dm1 := max Dm (2 + bj.u1)
    ∃ (bn cn : List S5Item) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, it ∈ b) ∧ (∀ it ∈ cn, it = c0' ∨ it ∈ c) ∧
      c0' ∈ cn ∧
      (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) ∧
      (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (∀ it ∈ bn, ∀ q ∈ it.ops, s5OpDF q = 1) ∧
      (∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ Dm1) ∧
      (∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
        (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + (cn[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∧
      (∀ it ∈ cn, it.ops ≠ [] →
        (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (3 ≤ Dm1 → (2 * Dm1 ≤ b₁ + 1 ∨ Dm1 = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      (sr - (bj.deg - 2)) + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧ (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ ∧
      3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + (sr - (bj.deg - 2)) + s5ItemsU1 cn ≤ (M - 1) + c₁ ∧
      (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ c0.deg ∧
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg ∧
      cj.deg ≤ (cn[M - 2]'(by clear * - hM4 hcnl; omega)).deg ∧
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
  intro bj cj c0 op c0' Dm1
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  rcases s5_fam3_dc_ge_M b c hM4 hbl hcl hb3 hc3 hb0_4 hc0_4 hb_op1 hsrc hsrb hub_b hover with
    ⟨hM_le, _, _, _, h2op_bd⟩
  have hsr_ge : bj.deg - 2 ≤ sr := by
    have h1 := hb3 _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
    have h2 := hc3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
    have h3 := hc3 _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))
    have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0_4; omega) (by clear * - hc0_4; omega)
    have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
        (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
      rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    have hsum_b := s5_fam3_AB_sums b c hM4 hbl hcl
      (fun it hit => by have := hb3 it hit; omega) (fun it hit => by have := hc3 it hit; omega)
      (by clear * - hb0_4; omega) (by clear * - hc0_4; omega) hs1 hs2
    have hbj_le_b0 : bj.deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg :=
      s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega)
    have hbj_le_c0 : bj.deg ≤ c0.deg := by dsimp only [bj, c0]; clear * - hlt hc0'_ge h2; omega
    have h0_le : bj.deg - 2 ≤ min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (c0.deg - 2) := by
      clear * - hbj_le_b0 hbj_le_c0; omega
    have h0_mem : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (c0.deg - 2) ≤ s5DcapAll b c + 1 := by
      rw [← hzip]
      exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
    clear * - h0_le h0_mem hover; omega
  have hcj3 : 3 ≤ cj.deg := hc3 _ (List.getElem_mem _)
  have hc0'_4 : 4 ≤ c0'.deg := by dsimp only [c0', c0, bj, cj] at *; clear * - hc0'_ge hcj3; omega
  rcases s5_pk_step_pairC_host (hc := 0) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all jb.isLt (by clear * - hM4; omega) (by clear * - hM4; omega)
      (by clear * - hM4; omega)
      ⟨kb.val, kb.isLt, fun h => hkb_ne (Fin.ext h), hb3 _ (List.getElem_mem (l := b) (n := kb.val) (by clear * - kb hbl; omega))⟩
      (Or.inl (by dsimp only [c0', c0, bj, cj] at hc0'_4; clear * - hc0'_4; omega)) hlt
      (by dsimp only [c0', c0, bj, cj] at hc0'_4; clear * - hc0'_4; omega) hsr_ge hs1 hs2 hsrc hsrb with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
     hbn_ms, hcn_ms, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn⟩
  have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
    by_cases heq : b[kb.val]'(by clear * - kb hbl; omega) = bj
    · have hle2 : 2 ≤ (b.filter (fun z => decide (z = bj))).length := by
        rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z = bj)]
        have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if b[i.val]'(by clear * - i hbl; omega) = bj then (1 : ℕ) else 0)
          (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
        rw [Finset.sum_pair hkb_ne.symm] at hsub; simp only [bj, heq, ↓reduceIte] at hsub; exact hsub
      rw [← s5_fam3_count_eq_filter] at hle2
      have hcnt := congrArg (fun m : Multiset S5Item => m.count bj) hbn_ms
      dsimp only [bj] at hcnt
      simp only [Multiset.count_cons_self, Multiset.coe_count] at hcnt
      rw [heq]; exact List.count_pos_iff.mp (by dsimp only [bj] at hle2 ⊢; clear * - hcnt hle2; omega)
    · dsimp only [bj] at heq
      have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
      simp only [Multiset.count_cons_of_ne heq, Multiset.coe_count] at hcnt
      exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
  have hcj_u1 : cj.u1 = 0 := by simp [cj, S5Item.u1, s5ItemU1, hcm_cl]
  have hinv := s5_F3A_pairC_step_inv b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
    jb.isLt (by clear * - hM4; omega) (by clear * - hM4; omega)
    (by dsimp only [cj] at hcj3; clear * - hlt hcj3; omega) hsr_ge hDm1
    hb_op1 hc_ops (fun q hq => by simp [hcm_cl] at hq)
    (fun z hz h2 => by exfalso; have := hb3 z hz; clear * - this h2; omega)
    ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, hb3 _ (List.getElem_mem _), hjb_df⟩
    hub_b hDm_O hbn_ms hcn_ms hc0'_in
  rcases hinv with ⟨hbn_sub, hcn_mem, hop_df, hc0'_O, hc0'_u1, hbn_op1, hcn_ops_Dm, _, hub_bn, _, hcn0_le, hDm1_O_raw⟩
  have hDm_eq : max Dm (2 + bj.u1 + cj.u1) = Dm1 := by dsimp only [Dm1]; rw [hcj_u1, add_zero]
  rw [hDm_eq] at hcn_ops_Dm hDm1_O_raw
  have hbn3 : ∀ it ∈ bn, 3 ≤ it.deg := fun it hit => hb3 it (hbn_sub it hit)
  have hcn3 : ∀ it ∈ cn, 3 ≤ it.deg := fun it hit => by
    rcases hcn_mem it hit with rfl | hin
    · dsimp only [c0', c0, bj, cj] at hc0'_4 ⊢; clear * - hc0'_4; omega
    · exact hc3 it hin
  have hbn_last : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg := by
    have hin := hbn_sub _ (List.getElem_mem (l := bn) (n := M - 2) (by clear * - hM4 hbnl; omega))
    rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
    rw [← heq]; exact s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega)
  have hcn_last : cj.deg ≤ (cn[M - 2]'(by clear * - hM4 hcnl; omega)).deg := by
    rcases hcn_mem _ (List.getElem_mem (l := cn) (n := M - 2) (by clear * - hM4 hcnl; omega)) with heq | hin
    · rw [heq]; dsimp only [cj]; clear * - hc0'_ge; omega
    · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
      rw [← heq]; exact s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcl hM4; omega) hi (by clear * - hM4 hcl; omega)
  have hbn0_le : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
    rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
    rw [← heq]; exact s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)
  have hbn_gap : ∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + (cn[M - 2]'(by clear * - hM4 hcnl; omega)).deg := fun it hit h3 hlt_df => by
    have hit_b := hbn_sub it hit
    by_cases hb0_in : b[0]'(by clear * - hM4 hbl; omega) ∈ bn
    · rcases List.getElem_of_mem hb0_in with ⟨j, hj, heq⟩
      have h0eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = (b[0]'(by clear * - hM4 hbl; omega)).deg := by
        have hle := s5h_getElem_deg_le_zero (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) hj (by clear * - hM4 hbnl; omega)
        rw [heq] at hle; exact le_antisymm hbn0_le hle
      have h0df_le : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
        cases j with
        | zero => rw [heq]
        | succ m =>
          have hlex := s5_fam3_pw_getElem hbnlex (i := 0) (j := m + 1) (by omega) hj
          dsimp only [s5LexItems] at hlex; rw [heq] at hlex; clear * - hlex h0eq; omega
      have h1 := hb_gap it hit_b h3 (by clear * - h0df_le hlt_df; omega)
      dsimp only [cj] at hcn_last; clear * - h1 h0eq hcn_last; omega
    · have hb0_eq_bj : b[0]'(by clear * - hM4 hbl; omega) = bj := by
        by_contra hne
        dsimp only [bj] at hne
        have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
        simp only [Multiset.count_cons_of_ne hne, Multiset.coe_count] at hcnt
        exact hb0_in (List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _)))
      have hbj_eq_b0 : bj.deg = (b[0]'(by clear * - hM4 hbl; omega)).deg := congrArg S5Item.deg hb0_eq_bj.symm
      have hit_ge : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg := by
        rcases List.getElem_of_mem hit_b with ⟨i, hi, rfl⟩
        exact s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega)
      dsimp only [bj, cj] at hbj_eq_b0 hcn_last; clear * - hbn0_le hbj_eq_b0 hjb_box hit_ge hcn_last; omega
  have hcn_gap : ∀ it ∈ cn, it.ops ≠ [] →
      (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg := fun it hit hne => by
    rcases hcn_mem it hit with rfl | hin
    · dsimp only [c0']; clear * - hcn0_le hjb_box hbn_last hc0'_ge hlt; omega
    · have h1 := hc_gap it hin hne; clear * - h1 hcn0_le hbn_last; omega
  have hcn_u1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
    have h := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
    dsimp only [s5ItemsU1]; dsimp only [S5Item.u1] at hcj_u1 hc0'_u1; rw [hcj_u1, zero_add, hc0'_u1] at h; clear * - h; omega
  have hub_cn_u1 : 3 + (sr - (bj.deg - 2)) + s5ItemsU1 cn ≤ (M - 1) + c₁ := by
    dsimp only [bj, cj] at hlt hcj3 hsr_ge ⊢; clear * - hub_c_u1 hcn_u1_le hlt hcj3 hsr_ge hM4; omega
  have hDm_inv' : 3 ≤ Dm1 → (2 * Dm1 ≤ b₁ + 1 ∨ Dm1 = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
    by_cases hle : 2 + bj.u1 ≤ Dm
    · have hEq : Dm1 = Dm := by dsimp only [Dm1]; clear * - hle; omega
      rw [hEq]
      rcases hDm_inv (by clear * - h3 hEq; omega) with ⟨hbd, w, hwin, hw3, hwdf⟩
      refine ⟨hbd, ?_⟩
      by_cases hwbj : w = bj
      · exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, hb3 _ (List.getElem_mem _), by rw [hwbj] at hwdf; dsimp only [bj] at hwdf; clear * - hwdf hjb_df; omega⟩
      · dsimp only [bj] at hwbj
        have hw_bn : w ∈ bn := by
          have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
          simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
          exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr hwin)
        exact ⟨w, hw_bn, hw3, hwdf⟩
    · have hEq : Dm1 = 2 + bj.u1 := by dsimp only [Dm1]; clear * - hle; omega
      have hbj_df_u1 : bj.u1 = bj.dF := (s5Item_u1_only_O0 bj (hb_op1 bj (List.getElem_mem _))).2
      rw [hEq]
      exact ⟨Or.inl (h2op_bd jb kb hkb_ne hjb_df), b[kb.val]'(by clear * - kb hbl; omega), hkb_in,
        hb3 _ (List.getElem_mem _), by dsimp only [bj] at hbj_df_u1 ⊢; clear * - hjb_df hbj_df_u1; omega⟩
  have hDm_O' : 3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y := hDm1_O_raw
  have hcn_df_pos : 1 ≤ s5ItemsDF cn := by
    have hle : c0'.dF ≤ s5ItemsDF cn := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hc0'_in)
    have : 2 ≤ c0'.dF := by dsimp only [c0', S5Item.dF, s5OpsDF]; rw [hop_df]; omega
    clear * - hle this; omega
  exact ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn_sub, hcn_mem, hc0'_in, hbn_ms, hcn_ms,
    hbn3, hcn3, hbn_op1, hcn_ops_Dm,
    hbn_gap, hcn_gap, hDm_inv', hDm_O', hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq,
    hsrcn, hsrbn, hub_bn, hub_cn_u1, hcn0_le, hbn_last, hcn_last, hbn0_le⟩


private lemma s5_fam3_53_T_drop {M sr b₁ c₁ : ℕ} (b c bn cn : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (_hclex : List.Pairwise s5LexItems c)
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hb5 : ∀ it ∈ b, 5 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbn5 : ∀ it ∈ bn, 5 ≤ it.deg) (hcn3 : ∀ it ∈ cn, 3 ≤ it.deg)
    (hbm1_5 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 5)
    (hcm1_3 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3)
    (hc0_8 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 8)
    (i2 : Fin M) (hi2_lt : i2.val < M - 1)
    (h58_i2 : (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 5 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 8)
    (hbn_ms : (b[M - 1]'(by clear * - hM4 hbl; omega) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg),
        S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
          (b[M - 1]'(by clear * - hM4 hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops ::
        ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hs1n : (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + c₁)
    (hs2n : (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁)
    (hover : s5DcapAll b c < sr)
    (hover' : s5DcapAll bn cn < sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) :
    ((sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) - s5DcapAll bn cn) + 2 ≤ sr - s5DcapAll b c := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let bj := b[M - 1]'(by clear * - hM4 hbl; omega)
  let cj := (c)[M - 1]'(by clear * - hM4 hcl; omega)
  let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
  have hTsum := (s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have := hb5 it hit; omega)
    (fun it hit => by have := hc3 it hit; omega)
    (by have := hb5 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); omega)
    (hc3 _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))) hs1 hs2).2.2.2
  have hbn_deg_eq : ∀ i : Fin (M - 1),
      (bn[i.val]'(by clear * - i hbnl; omega)).deg = (b[i.val]'(by clear * - i hbl; omega)).deg := fun i => by
    have hperm : (bn.map S5Item.deg).Perm ((b.take (M - 1)).map S5Item.deg) := by
      have h1 := congrArg (Multiset.map S5Item.deg) hbn_ms
      simp only [Multiset.map_cons, Multiset.map_coe] at h1
      have hb_sp : b = b.take (M - 1) ++ [bj] := by
        have := List.take_append_drop (M - 1) b
        have hdrop : b.drop (M - 1) = [bj] := by
          apply List.ext_getElem (by simp [hbl]; clear * - hM4; omega)
          intro j hj _; have hj0 : j = 0 := by simp [hbl] at hj; clear * - hj hM4; omega
          subst hj0; simp [bj]
        rw [hdrop] at this; exact this.symm
      have h2 : (b.map S5Item.deg : Multiset ℕ) = bj.deg ::ₘ ((b.take (M - 1)).map S5Item.deg : Multiset ℕ) := by
        conv_lhs => rw [hb_sp, List.map_append, List.map_singleton]
        exact s5_fam3_coe_append_singleton _ _
      rw [h2] at h1; exact Multiset.coe_eq_coe.mp ((Multiset.cons_inj_right _).mp h1)
    have hpw1 : List.Pairwise (· ≥ ·) (bn.map S5Item.deg) :=
      List.pairwise_map.mpr (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg)))
    have hpw2 : List.Pairwise (· ≥ ·) ((b.take (M - 1)).map S5Item.deg) :=
      List.pairwise_map.mpr (hbpw.sublist (List.take_sublist _ _))
    have heq_l : bn.map S5Item.deg = (b.take (M - 1)).map S5Item.deg := s5_fam3_sorted_perm_eq hpw1 hpw2 hperm
    have hget : (bn.map S5Item.deg)[i.val]'(by simp [hbnl]) =
        ((b.take (M - 1)).map S5Item.deg)[i.val]'(by simp [hbl]) := by simp [heq_l]
    simp only [List.getElem_map, List.getElem_take] at hget; exact hget
  let f : Fin (M - 1) → ℕ := fun i =>
    if i.val = i2.val then 6 else ((c)[i.val]'(by clear * - i hcl; omega)).deg
  have hf_ms : (List.ofFn f : Multiset ℕ) = (cn.map S5Item.deg : Multiset ℕ) := by
    have h1 := congrArg (Multiset.map S5Item.deg) hcn_ms
    have h6 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) = 6 := by
      clear * - hc0_8 hbm1_5 hcm1_3; omega
    simp only [Multiset.map_cons, Multiset.map_coe, h6] at h1
    have hc_sp : (c.map S5Item.deg : Multiset ℕ) =
        cj.deg ::ₘ ((c.take (M - 1)).map S5Item.deg : Multiset ℕ) := by
      have hdrop : c.drop (M - 1) = [cj] := by
        apply List.ext_getElem (by simp [hcl]; clear * - hM4; omega)
        intro j hj _; have hj0 : j = 0 := by simp [hcl] at hj; clear * - hj hM4; omega
        subst hj0; simp [cj]
      conv_lhs => rw [← List.take_append_drop (M - 1) c, hdrop, List.map_append, List.map_singleton]
      exact s5_fam3_coe_append_singleton _ _
    dsimp only [cj, c0] at hc_sp ⊢
    rw [hc_sp] at h1
    have h2 : c0.deg ::ₘ (cn.map S5Item.deg : Multiset ℕ) =
        6 ::ₘ ((c.take (M - 1)).map S5Item.deg : Multiset ℕ) := by
      have h1' : cj.deg ::ₘ c0.deg ::ₘ (cn.map S5Item.deg : Multiset ℕ) =
          cj.deg ::ₘ 6 ::ₘ ((c.take (M - 1)).map S5Item.deg : Multiset ℕ) := by
        dsimp only [cj, c0]; rw [h1]; exact Multiset.cons_swap 6 _ _
      exact (Multiset.cons_inj_right _).mp h1'
    have htake_eq : ((c.take (M - 1)).map S5Item.deg : Multiset ℕ) =
        (List.ofFn (fun i : Fin (M - 1) => ((c)[i.val]'(by clear * - i hcl; omega)).deg) : Multiset ℕ) := by
      congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
    have hof_swap : 6 ::ₘ (List.ofFn (fun i : Fin (M - 1) => ((c)[i.val]'(by clear * - i hcl; omega)).deg) : Multiset ℕ) =
        c0.deg ::ₘ (List.ofFn f : Multiset ℕ) := by
      have hpt_set : List.ofFn (fun i : Fin (M - 1) => ((c)[i.val]'(by clear * - i hcl; omega)).deg) =
          ((List.ofFn f).set i2.val 8) := by
        apply List.ext_getElem (by simp); intro j hj _
        by_cases hji : j = i2.val
        · subst hji; simp [h58_i2.2]
        · rw [List.getElem_ofFn, List.getElem_set_of_ne (Ne.symm hji), List.getElem_ofFn]; dsimp only [f]; rw [if_neg hji]
      have hfi2 : (List.ofFn f)[i2.val]'(by simp; exact hi2_lt) = 6 := by simp [f]
      have hperm_set : (6 :: (List.ofFn f).set i2.val 8).Perm (8 :: List.ofFn f) := by
        have hlen : i2.val < (List.ofFn f).length := by simp; exact hi2_lt
        have hs1_set := s5_fam3_set_eq_take_cons_drop (List.ofFn f) i2.val 8 hlen
        have hs2_set := List.take_append_drop i2.val (List.ofFn f)
        have hdrop : (List.ofFn f).drop i2.val = 6 :: (List.ofFn f).drop (i2.val + 1) := by
          rw [← hfi2]; exact List.drop_eq_getElem_cons hlen
        rw [hdrop] at hs2_set
        rw [hs1_set]; conv_rhs => rw [← hs2_set]
        exact (List.Perm.cons 6 List.perm_middle).trans
          ((List.Perm.swap 8 6 _).trans (List.Perm.cons 8 List.perm_middle.symm))
      rw [hpt_set, show c0.deg = 8 from hc0_8]; exact Multiset.coe_eq_coe.mpr hperm_set
    rw [htake_eq, hof_swap] at h2; exact ((Multiset.cons_inj_right _).mp h2).symm
  have hT_le := s5_fam3_perm_sub_le bn cn hbnl hcnl hbnlex hcnlex f hf_ms
  have hsum_drop : (∑ i : Fin (M - 1), (f i - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + 2 =
      ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
    have hM_split : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) =
        (∑ i : Fin (M - 1), (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) +
        (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg) := by
      rw [← List.sum_ofFn, ← List.sum_ofFn]
      have hcat : List.ofFn (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) =
          List.ofFn (fun i : Fin (M - 1) => ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ++
          [((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg] := by
        apply List.ext_getElem (by simp; clear * - hM4; omega)
        intro j hj _; by_cases hltj : j < M - 1
        · simp [List.getElem_append_left, hltj]
        · have hjeq : j = M - 1 := by simp at hj; clear * - hj hltj hM4; omega
          subst hjeq; simp [List.getElem_append_right]
      rw [hcat, List.sum_append, List.sum_singleton]
    rw [hM_split, show ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 0 by clear * - hcm1_3 hbm1_5; omega, add_zero]
    have hpt : ∀ i : Fin (M - 1),
        (f i - (bn[i.val]'(by clear * - i hbnl; omega)).deg) + (if i = ⟨i2.val, hi2_lt⟩ then 2 else 0) =
        ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg := fun i => by
      rw [hbn_deg_eq i]; dsimp only [f]
      by_cases hi : i.val = i2.val
      · have hfi : i = ⟨i2.val, hi2_lt⟩ := Fin.ext hi
        rw [if_pos hi, if_pos hfi]; simp only [hi, h58_i2.1, h58_i2.2]
      · have hfi : i ≠ ⟨i2.val, hi2_lt⟩ := fun h => hi (congrArg Fin.val h)
        rw [if_neg hi, if_neg hfi]; omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hs; simp only [Finset.mem_univ, ↓reduceIte] at hs; exact hs
  have hTn : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) +
      s5DcapAll bn cn = (sr - (bj.deg - 2)) + b₁ := by
    have hsc : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) = 1 + (sr - (bj.deg - 2)) + b₁ := by
      have h1 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) + 2 * (M - 1) = (cn.map S5Item.deg).sum := by
        have hof : (cn.map S5Item.deg).sum = ∑ i : Fin (M - 1), ((cn)[i.val]'(by clear * - i hcnl; omega)).deg := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro i hi _; simp
        rw [hof, show 2 * (M - 1) = ∑ _ : Fin (M - 1), 2 by simp [mul_comm], ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        have := hcn3 _ (List.getElem_mem (l := cn) (n := i.val) (by clear * - i hcnl; omega)); clear * - this; omega
      dsimp only [bj]; clear * - h1 hs1n hs2n; omega
    have hdc := s5DcapAll_add_one_eq bn cn (by clear * - hM4; omega) hbnl hcnl
      (by have := hbn5 _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)); clear * - this; omega)
      (hcn3 _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)))
    have hzip : (∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2)
        (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) = s5DcapAll bn cn + 1 := by
      rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
    have hpt : ∀ i : Fin (M - 1),
        (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg) +
        min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2) =
        ((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2 := fun i => by
      have h1 := hbn5 _ (List.getElem_mem (l := bn) (n := i.val) (by clear * - i hbnl; omega))
      have h2 := hcn3 _ (List.getElem_mem (l := cn) (n := i.val) (by clear * - i hcnl; omega))
      clear * - h1 h2; omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, hzip, hsc] at hs; clear * - hs; omega
  dsimp only [bj] at hTn; clear * - hT_le hsum_drop hTsum hTn hover hover'; omega


private lemma s5_F3A_ge5_fam3_53_loop :
    ∀ (k : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item),
      M ≤ k → (hM3 : 3 ≤ M) → 4 ≤ b₁ → 4 ≤ c₁ → 13 ≤ b₁ + c₁ → 1 ≤ Dm →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 5 ≤ it.deg) → (∀ it ∈ c, 3 ≤ it.deg ∧ it.deg ≤ 8) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg) →
      (∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM3 hbl; omega)).dF < it.dF →
        (b[0]'(by clear * - hM3 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM3 hcl; omega)).deg) →
      (∀ it ∈ c, it.ops ≠ [] →
        ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (3 ≤ Dm →
        (∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
        (Dm = 3 ∧ ∀ w ∈ b, w.dF = 0)) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ → 3 + sr + s5ItemsU1 c ≤ M + c₁ →
      (s5DcapAll b c < sr →
        (sr - s5DcapAll b c) + 3 + s5ItemsU1 c ≤ 2 * (c.filter (fun z => decide (z.deg = 3))).length) →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 5 ≤ it.deg) ∧ (∀ it ∈ cf, 3 ≤ it.deg ∧ it.deg ≤ 8) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg) ∧
        (∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hbf3; omega)).dF < it.dF →
          (bf[0]'(by clear * - hbf3; omega)).deg ≤ it.deg + (cf[bf.length - 1]'(by clear * - hbf3 hcf_l; omega)).deg) ∧
        (∀ it ∈ cf, it.ops ≠ [] →
          (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ≤ it.deg + (bf[bf.length - 1]'(by clear * - hbf3; omega)).deg) ∧
        (3 ≤ Dmf →
          (∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∨
          (Dmf = 3 ∧ ∀ w ∈ bf, w.dF = 0)) ∧
        (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
        srf ≤ s5DcapAll bf cf := by
  intro k; induction k with
  | zero => intro M _ _ _ _ b _ hMk hM3; exfalso; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 h13 hDm1 hbl hcl hblex hclex hb_all hc_all
      hb5 hc_rng hb_op1 hc_ops hc_O4 hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b hub_c_u1 h53_inv
    by_cases hle_dc : sr ≤ s5DcapAll b c
    · exact ⟨b, c, sr, Dm, by rw [hbl]; exact hM3, by rw [hbl, hcl], by rw [hbl], hDm1,
        hblex, hclex, hb_all, hc_all, hb5, hc_rng, hb_op1, hc_ops, hc_O4,
        fun it hit h3 hlt => by simpa only [hbl] using hb_gap it hit h3 hlt,
        fun it hit hne => by simpa only [hbl] using hc_gap it hit hne,
        hDm_inv, hDm_O, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, hle_dc⟩
    · have hover : s5DcapAll b c < sr := by clear * - hle_dc; omega
      by_cases hM3eq : M = 3
      · exfalso
        have hbl3 : b.length = 3 := by clear * - hbl hM3eq; omega
        have hcl3 : c.length = 3 := by clear * - hcl hM3eq; omega
        rcases b with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩ <;> simp at hbl3
        rcases c with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | _⟩⟩⟩ <;> simp at hcl3
        have hx0 := hb5 x0 (by simp); have hx1 := hb5 x1 (by simp); have hx2 := hb5 x2 (by simp)
        have hy0 := hc_rng y0 (by simp); have hy1 := hc_rng y1 (by simp); have hy2 := hc_rng y2 (by simp)
        have hdc : s5DcapAll [x0, x1, x2] [y0, y1, y2] =
            min (x0.deg - 3) (y0.deg - 3) + min (x1.deg - 2) (y1.deg - 2) + min (x2.deg - 2) (y2.deg - 2) := by
          simp [s5DcapAll, s5DcapInt, add_assoc]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs1 hs2
        rw [hdc] at hover; clear * - hx0 hx1 hx2 hy0 hy1 hy2 hb1 hc1 h13 hs1 hs2 hsrc hsrb hover hM3eq; omega
      · have hM4 : 4 ≤ M := by clear * - hM3 hM3eq; omega
        have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
        have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
        have hk3_bd := h53_inv hover
        have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb5 it hit; omega
        have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := (hc_rng it hit).1; omega
        rcases s5_fam3_AB_sums b c hM4 hbl hcl hb2 hc2
            (by have := hb5 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); omega)
            (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).1
            hs1 hs2 with ⟨_, hBsum, _, hTsum⟩
        have hptB : ∀ i : Fin M,
            ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
              2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                      ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
            (if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℤ) else 0) := fun i => by
          have hbi := hb5 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
          have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
          clear * - hbi hci; split_ifs <;> omega
        have hBpos : (4 : ℤ) + (s5ItemsDF b : ℤ) ≤
            ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
              2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                      ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
          rw [hBsum]; omega
        rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hBpos) with ⟨i2, hi2⟩
        have h58_i2 : (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 5 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 8 := by
          have := hptB i2; split_ifs at this with h; exact h; omega
        have hc0_8 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 8 := by
          have hle := s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
          have h8 := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2
          clear * - hle h58_i2 h8; omega
        have hb5_cnt : s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 5))).length := by
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
          have hle5 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 5 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 8 then (1 : ℤ) else 0) ≤
              ((b.filter (fun z => decide (z.deg = 5))).length : ℤ) := by
            rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 5)]; push_cast
            exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
          clear * - hBpos hs hle5; omega
        have hbm1_5 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 5 := by
          have h5 := hb5 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
          have hle := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := M - 1) (by clear * - i2 hM4; omega) (by clear * - i2 hbl; omega) (by clear * - hM4 hbl; omega)
          clear * - h5 hle h58_i2; omega
        have hbm1_cl : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := by
          by_contra hne
          have h1 : 1 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).dF := by
            cases hop : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops with
            | nil => exact absurd hop hne
            | cons q qr =>
              have hq := hb_op1 _ (List.getElem_mem _) q (by rw [hop]; simp)
              simp [S5Item.dF, s5OpsDF, hop, hq]
          have hall_ge : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = 5 →
              1 ≤ (b[i.val]'(by clear * - i hbl; omega)).dF := fun i hi5 => by
            by_cases heq : i.val = M - 1
            · simp only [heq]; exact h1
            · have hlex := s5_fam3_pw_getElem hblex (i := i.val) (j := M - 1) (by clear * - i heq hM4; omega) (by clear * - hM4 hbl; omega)
              dsimp only [s5LexItems] at hlex; clear * - hlex hi5 hbm1_5 h1; omega
          have hsum_ge : (b.filter (fun z => decide (z.deg = 5))).length ≤ s5ItemsDF b := by
            rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 5)]
            have hfn : s5ItemsDF b = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).dF := by
              dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
            rw [hfn]; exact Finset.sum_le_sum (fun i _ => by split_ifs with h; exact hall_ge i h; exact Nat.zero_le _)
          clear * - hsum_ge hb5_cnt; omega
        have hk3_ge2 : 2 ≤ (c.filter (fun z => decide (z.deg = 3))).length := by clear * - hk3_bd hover; omega
        have hcm1_3 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3 := by
          rcases s5_fam3_exists_two_idx c hcl (fun z => z.deg = 3) hk3_ge2 with ⟨j, _, _, hj3, _⟩
          have h3 := (hc_rng _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))).1
          have hle := s5h_getElem_deg_le_of_le hcpw (i := j.val) (j := M - 1) (by clear * - j hM4; omega) (by clear * - j hcl; omega) (by clear * - hM4 hcl; omega)
          clear * - h3 hle hj3; omega
        have hi2_lt : i2.val < M - 1 := by
          by_contra hge
          have heq : i2.val = M - 1 := by clear * - i2 hge hM4; omega
          have := h58_i2.2; simp only [heq] at this; clear * - this hcm1_3; omega
        have hcm1_O0 : s5ItemO ((c)[M - 1]'(by clear * - hM4 hcl; omega)) = 0 := by
          by_contra hpos; have := hc_O4 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)) (by clear * - hpos; omega); clear * - this hcm1_3; omega
        have hcm1_u1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 := by clear * - hgt; omega
          have hcm1_df : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 := by
            have hsp := s5Item_dF_eq_u1_add_O ((c)[M - 1]'(by clear * - hM4 hcl; omega))
              (fun q hq => (hc_ops _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)) q hq).1)
            clear * - hsp hcm1_O0; omega
          have hall_u1 : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 →
              2 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).u1 := fun i hi3 => by
            have hiO0 : s5ItemO ((c)[i.val]'(by clear * - i hcl; omega)) = 0 := by
              by_contra hpos; have := hc_O4 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)) (by omega); clear * - this hi3; omega
            have hi_df : ((c)[i.val]'(by clear * - i hcl; omega)).dF = ((c)[i.val]'(by clear * - i hcl; omega)).u1 := by
              have hsp := s5Item_dF_eq_u1_add_O ((c)[i.val]'(by clear * - i hcl; omega))
                (fun q hq => (hc_ops _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)) q hq).1)
              clear * - hsp hiO0; omega
            by_cases heq : i.val = M - 1
            · simp only [heq]; exact h2
            · have hlex := s5_fam3_pw_getElem hclex (i := i.val) (j := M - 1) (by clear * - i heq hM4; omega) (by clear * - hM4 hcl; omega)
              dsimp only [s5LexItems] at hlex; clear * - hlex hi3 hcm1_3 h2 hcm1_df hi_df; omega
          have hsum_ge : 2 * (c.filter (fun z => decide (z.deg = 3))).length ≤ s5ItemsU1 c := by
            rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3), Finset.mul_sum]
            have hfn : s5ItemsU1 c = ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).u1 := by
              dsimp only [s5ItemsU1, S5Item.u1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
            rw [hfn]; exact Finset.sum_le_sum (fun i _ => by split_ifs with h; simpa using hall_u1 i h; simp)
          clear * - hsum_ge hk3_bd hover; omega
        have hsr_ge : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2 ≤ sr := by
          rcases s5_fam3_dc_ge_M b c hM4 hbl hcl (fun it hit => by have := hb5 it hit; omega)
              (fun it hit => (hc_rng it hit).1)
              (by have := hb5 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); omega)
              (by clear * - hc0_8; omega)
              hb_op1 hsrc hsrb hub_b hover with ⟨hMle, _, _, _, _⟩
          clear * - hbm1_5 hMle hM4 hover; omega
        rcases s5_pk_step_pairC_host (jb := M - 1) (hc := 0) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all (by clear * - hM4; omega) (by clear * - hM4; omega) (by clear * - hM4; omega)
            (by clear * - hM4; omega)
            ⟨0, by clear * - hM4; omega, by clear * - hM4; omega, by have := hb5 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); omega⟩
            (Or.inl (by clear * - hc0_8 hbm1_5 hcm1_3; omega)) (by clear * - hbm1_5 hcm1_3; omega)
            (by clear * - hc0_8 hbm1_5 hcm1_3; omega) hsr_ge hs1 hs2 hsrc hsrb with
          ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
           hbn_ms, hcn_ms, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn⟩
        let bj := b[M - 1]'(by clear * - hM4 hbl; omega)
        let cj := (c)[M - 1]'(by clear * - hM4 hcl; omega)
        let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
        let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
        let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
        have hc0'_deg : c0'.deg = 6 := by dsimp only [c0', c0, bj, cj]; clear * - hc0_8 hbm1_5 hcm1_3; omega
        have hbj_df0 : bj.dF = 0 := by simp [bj, S5Item.dF, s5OpsDF, hbm1_cl]
        have hbj_u10 : bj.u1 = 0 := by simp [bj, S5Item.u1, s5ItemU1, hbm1_cl]
        have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
          have hcnt := congrArg (fun m : Multiset S5Item => m.count it) hbn_ms
          simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
          exact List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hit; split_ifs at hcnt <;> omega)
        have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
          by_cases heq : it = c0'; exact Or.inl heq
          right; dsimp only [c0', c0, bj, cj, op] at heq
          have hcnt := congrArg (fun m : Multiset S5Item => m.count it) hcn_ms
          simp only [Multiset.count_cons_of_ne heq, Multiset.count_cons, Multiset.coe_count] at hcnt
          exact List.count_pos_iff.mp (by have := List.count_pos_iff.mpr hit; split_ifs at hcnt <;> omega)
        have hop_df : s5OpDF op = 2 + cj.u1 := by
          have hcj_df : s5OpsDF cj.ops = cj.u1 := by
            have hsp := s5Item_dF_eq_u1_add_O cj (fun p hp => (hc_ops _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)) p hp).1)
            dsimp only [S5Item.dF, cj] at hsp ⊢; clear * - hsp hcm1_O0; omega
          dsimp only [op, s5OpDF, bj]; rw [hbm1_cl, show s5OpsDF [] = 0 from rfl, add_zero, hcj_df]
        have hc0'_O : s5ItemO c0' = s5ItemO c0 + s5OpDF op := by
          dsimp only [c0']; exact s5_fam3_itemO_cons_ge2 _ op c0.ops (by rw [hop_df]; omega)
        have hc0'_u1 : c0'.u1 = c0.u1 := by
          dsimp only [c0', S5Item.u1]; exact s5_fam3_itemU1_cons_ge2 _ op c0.ops (by rw [hop_df]; omega)
        let Dm1 := max Dm (2 + cj.u1)
        have hDm1_1 : 1 ≤ Dm1 := by dsimp only [Dm1]; clear * - hDm1; omega
        have hbn_df_eq : s5ItemsDF bn = s5ItemsDF b := by
          have h := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_ms
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
          dsimp only [s5ItemsDF]; dsimp only [bj] at hbj_df0; rw [hbj_df0, zero_add] at h; exact h
        have hcn_u1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
          have h := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
          dsimp only [s5ItemsU1]; dsimp only [S5Item.u1, c0', c0, bj, cj, op] at hc0'_u1; rw [hc0'_u1] at h; clear * - h; omega
        have hcn_ops : ∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ Dm1 := fun it hit q hq => by
          rcases hcn_mem it hit with rfl | hin
          · rcases List.mem_cons.mp hq with rfl | hr
            · dsimp only [Dm1]; rw [hop_df]; clear * -; omega
            · have := hc_ops _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)) q hr; dsimp only [Dm1]; clear * - this; omega
          · have := hc_ops it hin q hq; dsimp only [Dm1]; clear * - this; omega
        have hDm1_inv : 3 ≤ Dm1 →
            (∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF) ∨
            (Dm1 = 3 ∧ ∀ w ∈ bn, w.dF = 0) := fun h3 => by
          by_cases hle : 2 + cj.u1 ≤ Dm
          · have hEq : Dm1 = Dm := by dsimp only [Dm1]; clear * - hle; omega
            rw [hEq]
            rcases hDm_inv (by clear * - h3 hEq; omega) with ⟨w, hwin, hw3, hwdf⟩ | ⟨hDm3, hcl_all⟩
            · left; refine ⟨w, ?_, hw3, hwdf⟩
              have hne : w ≠ bj := fun h => by rw [h, hbj_df0] at hwdf; clear * - h3 hEq hwdf; omega
              dsimp only [bj] at hne
              have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
              simp only [Multiset.count_cons_of_ne hne, Multiset.coe_count] at hcnt
              exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr hwin)
            · right; exact ⟨hDm3, fun w hw => hcl_all w (hbn_sub w hw)⟩
          · have hEq : Dm1 = 3 := by dsimp only [Dm1, cj] at hle h3 ⊢; clear * - hle hcm1_u1 h3; omega
            rw [hEq]
            by_cases hex : ∃ w ∈ bn, 1 ≤ w.dF
            · rcases hex with ⟨w, hwin, hw1⟩
              exact Or.inl ⟨w, hwin, by have := hb5 w (hbn_sub w hwin); omega, hw1⟩
            · push Not at hex; exact Or.inr ⟨rfl, fun w hw => by have := hex w hw; omega⟩
        have hDm1_O : 3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y := fun h3 => by
          by_cases hle : 2 + cj.u1 ≤ Dm
          · have hEq : Dm1 = Dm := by dsimp only [Dm1]; clear * - hle; omega
            rcases hDm_O (by clear * - h3 hEq; omega) with ⟨y, hyin, hyO⟩
            by_cases hy0 : y = c0
            · exact ⟨c0', hc0'_in, by rw [hc0'_O, ← hy0, hEq]; clear * - hyO; omega⟩
            · have hyj : y ≠ cj := fun h => by rw [h] at hyO; dsimp only [cj] at hyO; clear * - hyO hcm1_O0 h3 hEq; omega
              by_cases hy0' : y = c0'
              · exact ⟨c0', hc0'_in, by rw [← hy0', hEq]; exact hyO⟩
              · have hy_cn : y ∈ cn := by
                  dsimp only [cj, c0, c0', bj, op] at hyj hy0 hy0'
                  have hcnt := congrArg (fun m : Multiset S5Item => m.count y) hcn_ms
                  simp only [Multiset.count_cons_of_ne hyj, Multiset.count_cons_of_ne hy0, Multiset.count_cons_of_ne hy0', Multiset.coe_count] at hcnt
                  exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr hyin)
                exact ⟨y, hy_cn, by rw [hEq]; exact hyO⟩
          · have hEq : Dm1 = 2 + cj.u1 := by dsimp only [Dm1]; clear * - hle; omega
            exact ⟨c0', hc0'_in, by rw [hc0'_O, hEq, hop_df]; omega⟩
        have hcn_last : 3 ≤ (cn[M - 2]'(by clear * - hM4 hcnl; omega)).deg := by
          rcases hcn_mem _ (List.getElem_mem (l := cn) (n := M - 2) (by clear * - hM4 hcnl; omega)) with heq | hin
          · rw [heq, hc0'_deg]; omega
          · exact (hc_rng _ hin).1
        have hbn_last : 5 ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg := hb5 _ (hbn_sub _ (List.getElem_mem _))
        have hbn_gap : ∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
            (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + (cn[M - 2]'(by clear * - hM4 hcnl; omega)).deg := fun it hit h3 hlt => by
          have hb0_in : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
            by_cases heq : b[0]'(by clear * - hM4 hbl; omega) = bj
            · have h2 : 2 ≤ (b.filter (fun z => decide (z = bj))).length := by
                rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z = bj)]
                have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if b[i.val]'(by clear * - i hbl; omega) = bj then (1 : ℕ) else 0)
                  (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨M - 1, by clear * - hM4; omega⟩} : Finset (Fin M)))
                rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp at this; clear * - this hM4; omega)] at hsub
                simp only [heq, bj, ↓reduceIte] at hsub; exact hsub
              rw [← s5_fam3_count_eq_filter] at h2
              have hcnt := congrArg (fun m : Multiset S5Item => m.count bj) hbn_ms
              dsimp only [bj] at hcnt h2
              simp only [Multiset.count_cons_self, Multiset.coe_count] at hcnt
              rw [heq]; exact List.count_pos_iff.mp (by dsimp only [bj]; clear * - hcnt h2; omega)
            · dsimp only [bj] at heq
              have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
              simp only [Multiset.count_cons_of_ne heq, Multiset.coe_count] at hcnt
              exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
          have hbn0_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = (b[0]'(by clear * - hM4 hbl; omega)).deg := by
            have h1 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
              rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
              rw [← heq]; exact s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)
            have h2 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
              rcases List.getElem_of_mem hb0_in with ⟨j, hj, heq⟩
              rw [← heq]; exact s5h_getElem_deg_le_zero (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) hj (by clear * - hM4 hbnl; omega)
            exact le_antisymm h1 h2
          have h0df : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
            rcases List.getElem_of_mem hb0_in with ⟨j, hj, heq⟩
            cases j with
            | zero => rw [heq]
            | succ m =>
              have hlex := s5_fam3_pw_getElem hbnlex (i := 0) (j := m + 1) (by omega) hj
              dsimp only [s5LexItems] at hlex; rw [heq] at hlex; clear * - hlex hbn0_eq; omega
          have h1 := hb_gap it (hbn_sub it hit) h3 (by clear * - h0df hlt; omega)
          clear * - h1 hbn0_eq hcm1_3 hcn_last; omega
        have hcn_gap : ∀ it ∈ cn, it.ops ≠ [] →
            (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg := fun it hit hne => by
          have hcn0_8 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 8 := by
            rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with heq | hin
            · rw [heq, hc0'_deg]; omega
            · exact (hc_rng _ hin).2
          have hit3 : 3 ≤ it.deg := by
            rcases hcn_mem it hit with rfl | hin; rw [hc0'_deg]; omega; exact (hc_rng it hin).1
          clear * - hcn0_8 hit3 hbn_last; omega
        have h53_next : s5DcapAll bn cn < sr - (bj.deg - 2) →
            ((sr - (bj.deg - 2)) - s5DcapAll bn cn) + 3 + s5ItemsU1 cn ≤
              2 * (cn.filter (fun z => decide (z.deg = 3))).length := fun hover' => by
          have hdrop := s5_fam3_53_T_drop b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
            hb5 (fun it hit => (hc_rng it hit).1) (fun it hit => hb5 it (hbn_sub it hit))
            (fun it hit => by rcases hcn_mem it hit with rfl | hin; rw [hc0'_deg]; omega; exact (hc_rng it hin).1)
            hbm1_5 hcm1_3 hc0_8 i2 hi2_lt h58_i2 hbn_ms hcn_ms hs1 hs2 hs1n hs2n hover hover'
          have hk3_eq : (cn.filter (fun z => decide (z.deg = 3))).length + 1 =
              (c.filter (fun z => decide (z.deg = 3))).length := by
            have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 3)).card) hcn_ms
            simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
              hcm1_3, hc0_8, hbm1_5, ↓reduceIte,
              if_neg (show ¬ (8 = 3) by decide), if_neg (show ¬ (8 - (5 - 3) = 3) by decide),
              Multiset.card_singleton, Multiset.card_zero] at h
            clear * - h; omega
          dsimp only [bj]; clear * - hdrop hk3_bd hk3_eq hcn_u1_le; omega
        rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 h13 hDm1_1 hbnl hcnl
            hbnlex hcnlex hbn_all hcn_all (fun it hit => hb5 it (hbn_sub it hit))
            (fun it hit => by rcases hcn_mem it hit with rfl | hin; rw [hc0'_deg]; omega; exact hc_rng it hin)
            (fun it hit => hb_op1 it (hbn_sub it hit)) hcn_ops
            (fun it hit hO => by rcases hcn_mem it hit with rfl | hin; rw [hc0'_deg]; omega; exact hc_O4 it hin hO)
            hbn_gap hcn_gap hDm1_inv hDm1_O hs1n hs2n hsrcn hsrbn
            (by rw [hbn_df_eq]; rw [hbm1_5] at hsr_ge ⊢; clear * - hub_b hsr_ge hM4; omega)
            (by rw [hbm1_5] at hsr_ge ⊢; clear * - hub_c_u1 hcn_u1_le hsr_ge hM4; omega)
            h53_next with
          ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf5, hcf_rng,
           hbf_op1, hcf_ops, hcf_O4, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
           hsrcf, hsrbf, hub_bf, hsr_lef⟩
        exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
          hbflex, hcflex, hbf_all, hcf_all, hbf5, hcf_rng, hbf_op1, hcf_ops, hcf_O4, hbf_gap, hcf_gap,
          hDm_invf, hDm_Of, hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
          by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hsr_lef⟩


private lemma s5_F3A_ge5_fam3_46_loop :
    ∀ (k : ℕ) {M sr b₁ c₁ Dm xb yc : ℕ} (b c : List S5Item),
      M ≤ k → (hM3 : 3 ≤ M) → 4 ≤ b₁ → 4 ≤ c₁ → 1 ≤ Dm →
      ((xb = 4 ∧ yc = 3) ∨ (xb = 6 ∧ yc = 4)) →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + yc) →
      (∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ xb + yc) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM3 hbl; omega)).dF < it.dF →
        (b[0]'(by clear * - hM3 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM3 hcl; omega)).deg) →
      (∀ it ∈ c, it.ops ≠ [] →
        ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (1 ≤ s5ItemsDF c ∨ 5 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁ →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 3 ≤ it.deg) ∧ (∀ it ∈ cf, 3 ≤ it.deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hbf3; omega)).dF < it.dF →
          (bf[0]'(by clear * - hbf3; omega)).deg ≤ it.deg + (cf[bf.length - 1]'(by clear * - hbf3 hcf_l; omega)).deg) ∧
        (∀ it ∈ cf, it.ops ≠ [] →
          (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ≤ it.deg + (bf[bf.length - 1]'(by clear * - hbf3; omega)).deg) ∧
        (3 ≤ Dmf → (2 * Dmf ≤ b₁ + 1 ∨ Dmf = 3) ∧ ∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
        (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
        (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k; induction k with
  | zero => intro M _ _ _ _ _ _ b _ hMk hM3; exfalso; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm xb yc b c hMk hM3 hb1 hc1 hDm1 h46 hbl hcl hblex hclex hb_all hc_all
      hb_rng hc_rng hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hcdf5 hs1 hs2 hsrc hsrb hub_b hub_cO
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, Dm, by rw [hbl]; exact hM3, by rw [hbl, hcl], by rw [hbl], hDm1,
        hblex, hclex, hb_all, hc_all, fun it hit => by have := (hb_rng it hit).1; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega,
        fun it hit => by have := (hc_rng it hit).1; rcases h46 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega,
        hb_op1, hc_ops, fun it hit h3 hlt => by simpa only [hbl] using hb_gap it hit h3 hlt,
        fun it hit hne => by simpa only [hbl] using hc_gap it hit hne,
        hDm_inv, hDm_O, by simpa only [hbl] using hcdf5, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hex0 : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc))) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).2; omega
      have hdich := s5_fam3_cap_dichotomy (xb := xb) (yc := yc) (K := s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length)
        b c hM4 hbl hcl hblex hclex
        (by rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) (by rcases h46 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
        (by rcases h46 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) (fun it hit => (hb_rng it hit).1) hc_rng
        hs1 hs2 hub_b (by clear * - hub_cO; omega) hover (by rw [hex0]; clear * - hover; omega)
      -- Both (4, 3) and (6, 4) give: k_yc >= sr - dc + 3 + U1_c + kO >= 4 + U1_c + kO, k_xb >= 2, and c[0] >= xb + 2!
      have hcore : xb + 2 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
          4 + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ (c.filter (fun z => decide (z.deg = yc))).length ∧
          2 ≤ (b.filter (fun z => decide (z.deg = xb))).length := by
        rcases hdich with ⟨h1, h2⟩ | ⟨h1, h2, hc6, hk3, hb4, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, hc10, hk4, hb6, _⟩
        · exfalso; rcases h46 with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
        · exact ⟨by clear * - h1 hc6; omega, by rw [h2]; clear * - hk3 hover; omega, by rw [h1]; exact hb4⟩
        · exfalso; rcases h46 with ⟨a, _⟩ | ⟨a, _⟩ <;> omega
        · exact ⟨by clear * - h1 hc10; omega, by rw [h2]; clear * - hk4 hover; omega, by rw [h1]; exact hb6⟩
      rcases hcore with ⟨hc0_ge, hkyc_bd, hkxb_bd⟩
      have hcm1_yc : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = yc := by
        rcases s5_fam3_exists_two_idx c hcl (fun z => z.deg = yc) (by clear * - hkyc_bd; omega) with ⟨j, _, _, hj, _⟩
        have h1 := (hc_rng _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))).1
        have hle := s5h_getElem_deg_le_of_le hcpw (i := j.val) (j := M - 1) (by clear * - j hM4; omega) (by clear * - j hcl; omega) (by clear * - hM4 hcl; omega)
        clear * - h1 hle hj; omega
      have hbm1_xb : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb := by
        rcases s5_fam3_exists_two_idx b hbl (fun z => z.deg = xb) hkxb_bd with ⟨j, _, _, hj, _⟩
        have h1 := (hb_rng _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))).1
        have hle := s5h_getElem_deg_le_of_le hbpw (i := j.val) (j := M - 1) (by clear * - j hM4; omega) (by clear * - j hbl; omega) (by clear * - hM4 hbl; omega)
        clear * - h1 hle hj; omega
      have hbm2_xb : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg = xb := by
        rcases s5_fam3_exists_two_idx b hbl (fun z => z.deg = xb) hkxb_bd with ⟨i, j, hij, hi, hj⟩
        have h1 := (hb_rng _ (List.getElem_mem (l := b) (n := M - 2) (by clear * - hM4 hbl; omega))).1
        have hmin : min i.val j.val ≤ M - 2 := by
          have : i.val ≠ j.val := fun h => hij (Fin.ext h); clear * - i j this hM4; omega
        by_cases hle : i.val ≤ j.val
        · have hle2 := s5h_getElem_deg_le_of_le hbpw (i := i.val) (j := M - 2) (by clear * - hmin hle; omega) (by clear * - i hbl; omega) (by clear * - hM4 hbl; omega)
          clear * - h1 hle2 hi; omega
        · have hle2 := s5h_getElem_deg_le_of_le hbpw (i := j.val) (j := M - 2) (by clear * - hmin hle; omega) (by clear * - j hbl; omega) (by clear * - hM4 hbl; omega)
          clear * - h1 hle2 hj; omega
      have hcm1_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
        by_contra hne
        have h1 : 1 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF := by
          cases hop : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops with
          | nil => exact absurd hop hne
          | cons q qr =>
            have hq := (hc_ops _ (List.getElem_mem _) q (by rw [hop]; simp)).1
            simp [S5Item.dF, s5OpsDF, hop]; omega
        have hall_dirty : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc →
            1 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).u1 ∨ 0 < s5ItemO ((c)[i.val]'(by clear * - i hcl; omega)) := fun i hiy => by
          have hdf : 1 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).dF := by
            by_cases heq : i.val = M - 1
            · simp only [heq]; exact h1
            · have hlex := s5_fam3_pw_getElem hclex (i := i.val) (j := M - 1) (by clear * - i heq hM4; omega) (by clear * - hM4 hcl; omega)
              dsimp only [s5LexItems] at hlex; clear * - hlex hiy hcm1_yc h1; omega
          have hsp := s5Item_dF_eq_u1_add_O ((c)[i.val]'(by clear * - i hcl; omega))
            (fun q hq => (hc_ops _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)) q hq).1)
          clear * - hsp hdf; omega
        have hsum_ge : (c.filter (fun z => decide (z.deg = yc))).length ≤
            s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = yc), s5_fam3_filter_len_eq_sum c hcl (fun z => 0 < s5ItemO z)]
          have hfn : s5ItemsU1 c = ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).u1 := by
            dsimp only [s5ItemsU1, S5Item.u1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
          rw [hfn, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum (fun i _ => by
            split_ifs with h1' h2'
            · omega
            · rcases hall_dirty i h1' with hu | hO; omega; exact absurd hO h2'
            · omega
            · omega)
        clear * - hsum_ge hkyc_bd; omega
      let jb : Fin M := if (b[M - 1]'(by clear * - hM4 hbl; omega)).dF ≤ (b[M - 2]'(by clear * - hM4 hbl; omega)).dF
        then ⟨M - 1, by clear * - hM4; omega⟩ else ⟨M - 2, by clear * - hM4; omega⟩
      let kb : Fin M := if (b[M - 1]'(by clear * - hM4 hbl; omega)).dF ≤ (b[M - 2]'(by clear * - hM4 hbl; omega)).dF
        then ⟨M - 2, by clear * - hM4; omega⟩ else ⟨M - 1, by clear * - hM4; omega⟩
      have hkb_ne : kb ≠ jb := by
        dsimp only [jb, kb]; split_ifs <;> intro h <;> (have := congrArg Fin.val h; simp at this; clear * - this hM4; omega)
      have hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
        dsimp only [jb, kb]; split_ifs with h; exact h; dsimp at h ⊢; clear * - h; omega
      have hjb_xb : (b[jb.val]'(by clear * - jb hbl; omega)).deg = xb := by
        dsimp only [jb]; split_ifs; exact hbm1_xb; exact hbm2_xb
      rcases s5_fam3_clean_cm_step b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all
          (fun it hit => by have := (hb_rng it hit).1; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
          (fun it hit => by have := (hc_rng it hit).1; rcases h46 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
          (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
          (by clear * - hc0_ge h46; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
          hb_op1 hc_ops
          hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) hover jb kb hkb_ne hjb_df hcm1_cl
          (by rw [hcm1_yc, hjb_xb]; rcases h46 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (by rw [hcm1_yc, hjb_xb]; clear * - hc0_ge h46; rcases h46 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
          (by rw [hjb_xb, hbm1_xb, hcm1_yc]; rcases h46 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn_sub, hcn_mem, hc0'_in, hbn_ms, hcn_ms,
         _, _, hbn_op1, hcn_ops, hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n,
         hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cn, _, _, _, _⟩
      have hc0'_rng : yc + 1 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg -
          ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) ∧
          ((c)[0]'(by clear * - hM4 hcl; omega)).deg -
          ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) ≤ xb + yc := by
        have hc0_le := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2
        rw [hjb_xb, hcm1_yc]; clear * - hc0_ge hc0_le h46; rcases h46 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hcn_kO_le : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤
          (c.filter (fun z => decide (0 < s5ItemO z))).length + 1 := by
        have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 0 < s5ItemO z)).card) hcn_ms
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
          if_neg (show ¬ (0 < s5ItemO ((c)[M - 1]'(by clear * - hM4 hcl; omega))) by simp [s5ItemO, hcm1_cl]),
          Multiset.card_zero] at h
        split_ifs at h <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h; omega)
      have hcn_u1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
        have h := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
        have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 = 0 := by simp [S5Item.u1, s5ItemU1, hcm1_cl]
        have hop_ge2 : 2 ≤ s5OpDF (S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
            (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops) := by
          simp [s5OpDF]; omega
        have h2 : s5ItemU1 ⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg),
            S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
              (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops :: ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩ =
            s5ItemU1 ((c)[0]'(by clear * - hM4 hcl; omega)) :=
          s5_fam3_itemU1_cons_ge2 _ _ _ hop_ge2
        dsimp only [s5ItemsU1]; dsimp only [S5Item.u1] at h1; rw [h1, zero_add, h2] at h; clear * - h; omega
      have hsr_ge2 : 2 ≤ (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 := by rw [hjb_xb]; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hsr_sub : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := by
        have h1 : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ s5DcapAll b c + 1 := by
          have := s5_fam3_dc_ge_M b c hM4 hbl hcl (fun it hit => by have := (hb_rng it hit).1; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
            (fun it hit => by have := (hc_rng it hit).1; rcases h46 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega)
            (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega)
            (by clear * - hc0_ge h46; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega) hb_op1 hsrc hsrb hub_b hover
          rw [hjb_xb]; rcases h46 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (clear * - this hM4 h1; omega)
        clear * - h1 hover; omega
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 (by omega) h46 hbnl hcnl
          hbnlex hcnlex hbn_all hcn_all (fun it hit => hb_rng it (hbn_sub it hit))
          (fun it hit => by
            rcases hcn_mem it hit with rfl | hin
            · dsimp only; exact ⟨by clear * - hc0'_rng; omega, hc0'_rng.2⟩
            · exact hc_rng it hin)
          hbn_op1 hcn_ops
          hbn_gap hcn_gap hDm1_inv hDm1_O (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn
          (by clear * - hub_cO hcn_u1_le hcn_kO_le hsr_ge2 hsr_sub hM4; omega) with
        ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
         hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
         hsrcf, hsrbf, hub_bf, hstopf⟩
      exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
        hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
        hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
        by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩


private lemma s5_fam3_O1_T_drop {M sr b₁ c₁ : ℕ} (b c bn cn : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbn3 : ∀ it ∈ bn, 3 ≤ it.deg) (hcn3 : ∀ it ∈ cn, 3 ≤ it.deg)
    (jb : Fin M) (hjb_pos : 1 ≤ jb.val)
    (hlt : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[jb.val]'(by clear * - jb hbl; omega)).deg)
    (hc0_gt : (b[0]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hbn_ms : (b[jb.val]'(by clear * - jb hbl; omega) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg),
        S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
          (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops ::
        ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hs1n : (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) + c₁)
    (hs2n : (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁)
    (hover' : s5DcapAll bn cn ≤ sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) :
    ((sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) - s5DcapAll bn cn) +
      min (((c)[0]'(by clear * - hM4 hcl; omega)).deg - (b[0]'(by clear * - hM4 hbl; omega)).deg)
          ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) ≤
      (sr - s5DcapAll b c) +
      (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg -
        max (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) := by
  let bj := (b[jb.val]'(by clear * - jb hbl; omega)).deg
  let cj := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let c0 := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  -- Exact identity: bn.map deg = (b.eraseIdx jb.val).map deg!
  have hbn_er : ∀ i : Fin (M - 1),
      (i.val < jb.val → (bn[i.val]'(by clear * - i hbnl; omega)).deg = (b[i.val]'(by clear * - i hbl hM4; omega)).deg) ∧
      (jb.val ≤ i.val → (bn[i.val]'(by clear * - i hbnl; omega)).deg = (b[i.val + 1]'(by clear * - i hbl hM4; omega)).deg) := fun i => by
    have hperm : (bn.map S5Item.deg).Perm ((b.eraseIdx jb.val).map S5Item.deg) := by
      have h1 := congrArg (Multiset.map S5Item.deg) hbn_ms
      simp only [Multiset.map_cons, Multiset.map_coe] at h1
      have h2 : (b : Multiset S5Item) = b[jb.val]'(by clear * - jb hbl; omega) ::ₘ (b.eraseIdx jb.val : Multiset S5Item) := by
        have hp : b.Perm (b[jb.val]'(by clear * - jb hbl; omega) :: b.eraseIdx jb.val) := by
          have := List.eraseIdx_eq_take_drop_succ b jb.val
          have hsp := List.take_append_drop jb.val b
          have hdrop : b.drop jb.val = b[jb.val]'(by clear * - jb hbl; omega) :: b.drop (jb.val + 1) :=
            List.drop_eq_getElem_cons (by clear * - jb hbl; omega)
          rw [this]; conv_lhs => rw [← hsp, hdrop]
          exact List.perm_middle
        exact Multiset.coe_eq_coe.mpr hp
      have h3 := congrArg (Multiset.map S5Item.deg) h2
      simp only [Multiset.map_cons, Multiset.map_coe] at h3
      rw [h3] at h1; exact Multiset.coe_eq_coe.mp ((Multiset.cons_inj_right _).mp h1)
    have hpw1 : List.Pairwise (· ≥ ·) (bn.map S5Item.deg) :=
      List.pairwise_map.mpr (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg)))
    have hpw2 : List.Pairwise (· ≥ ·) ((b.eraseIdx jb.val).map S5Item.deg) :=
      List.pairwise_map.mpr (hbpw.sublist (List.eraseIdx_sublist b jb.val))
    have heq := s5_fam3_sorted_perm_eq hpw1 hpw2 hperm
    have hler : (b.eraseIdx jb.val).length = M - 1 := by rw [List.length_eraseIdx_of_lt (by clear * - jb hbl; omega), hbl]
    have hget : (bn.map S5Item.deg)[i.val]'(by simp [hbnl]) =
        ((b.eraseIdx jb.val).map S5Item.deg)[i.val]'(by simp [hler]) := by simp [heq]
    simp only [List.getElem_map] at hget
    exact ⟨fun hlti => by rw [hget, List.getElem_eraseIdx_of_lt _ hlti],
      fun hgei => by rw [hget, List.getElem_eraseIdx_of_ge _ hgei]⟩
  let c0'deg := c0 - (bj - cj)
  let f : Fin (M - 1) → ℕ := fun i =>
    if i.val = 0 then c0'deg
    else if i.val < jb.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg
    else if i.val < M - 2 then ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg
    else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg
  -- Prove (List.ofFn f : Multiset ℕ) = (cn.map S5Item.deg : Multiset ℕ)!
  have hf_ms : (List.ofFn f : Multiset ℕ) = (cn.map S5Item.deg : Multiset ℕ) := by
    have h1 := congrArg (Multiset.map S5Item.deg) hcn_ms
    simp only [Multiset.map_cons, Multiset.map_coe] at h1
    have hc_sp : (c.map S5Item.deg : Multiset ℕ) =
        cj ::ₘ c0 ::ₘ ((c.tail.take (M - 2)).map S5Item.deg : Multiset ℕ) := by
      have hc_eq : c = ((c)[0]'(by clear * - hM4 hcl; omega)) :: (c.tail.take (M - 2) ++ [(c)[M - 1]'(by clear * - hM4 hcl; omega)]) := by
        apply List.ext_getElem (by simp [hcl]; clear * - hM4; omega)
        intro j hj _
        cases j with
        | zero => simp
        | succ m =>
          simp only [List.getElem_cons_succ]
          by_cases hm : m < M - 2
          · rw [List.getElem_append_left (by simp [hcl]; clear * - hm hM4; omega), List.getElem_take, List.getElem_tail]
          · have hmeq : m = M - 2 := by simp [hcl] at hj; clear * - hj hm hM4; omega
            rw [List.getElem_append_right (by simp [hcl]; clear * - hmeq hM4; omega)]
            have hidx0 : m - (c.tail.take (M - 2)).length = 0 := by simp [hcl]; clear * - hmeq hM4; omega
            simp only [hidx0, List.getElem_singleton]
            congr 1; clear * - hmeq hM4; omega
      conv_lhs => rw [hc_eq, List.map_cons, List.map_append, List.map_singleton]
      change c0 ::ₘ (((c.tail.take (M - 2)).map S5Item.deg ++ [cj] : List ℕ) : Multiset ℕ) = _
      rw [s5_fam3_coe_append_singleton, Multiset.cons_swap]
    rw [hc_sp] at h1
    have hcn_eq : (cn.map S5Item.deg : Multiset ℕ) = c0'deg ::ₘ ((c.tail.take (M - 2)).map S5Item.deg : Multiset ℕ) := by
      have h1' : cj ::ₘ c0 ::ₘ (cn.map S5Item.deg : Multiset ℕ) =
          cj ::ₘ c0 ::ₘ c0'deg ::ₘ ((c.tail.take (M - 2)).map S5Item.deg : Multiset ℕ) := by
        rw [h1]; rw [Multiset.cons_swap c0'deg cj, Multiset.cons_swap c0'deg c0]
      exact (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h1')
    rw [hcn_eq]
    -- Show List.ofFn f is a permutation of c0'deg :: (c.tail.take (M - 2)).map deg!
    have hof_cons : List.ofFn f = c0'deg :: List.ofFn (fun i : Fin (M - 2) => f ⟨i.val + 1, by clear * - i hM4; omega⟩) := by
      apply List.ext_getElem (by simp; clear * - hM4; omega)
      intro j hj _; cases j with
      | zero => simp [f]
      | succ m => simp
    rw [hof_cons]
    change c0'deg ::ₘ (List.ofFn (fun i : Fin (M - 2) => f ⟨i.val + 1, by clear * - i hM4; omega⟩) : Multiset ℕ) = _
    congr 1
    -- Tail of List.ofFn f has length M - 2 and is either identical to (c.tail.take (M-2)).map deg (if jb = M-1)
    -- or moves index jb-1 to the end!
    let L_tail := (c.tail.take (M - 2)).map S5Item.deg
    have hLt_len : L_tail.length = M - 2 := by simp [L_tail, hcl]; clear * - hM4; omega
    have hLt_get : ∀ i (hi : i < M - 2), L_tail[i]'(by rw [hLt_len]; exact hi) = ((c)[i + 1]'(by clear * - hi hcl hM4; omega)).deg := fun i hi => by
      simp [L_tail, List.getElem_tail]
    by_cases hjb_end : jb.val = M - 1
    · have heq : List.ofFn (fun i : Fin (M - 2) => f ⟨i.val + 1, by clear * - i hM4; omega⟩) = L_tail := by
        apply List.ext_getElem (by simp [hLt_len])
        intro j hj _; simp only [List.length_ofFn] at hj
        rw [List.getElem_ofFn, hLt_get j hj]; dsimp only [f]
        simp only [Nat.succ_ne_zero, ↓reduceIte, show j + 1 < jb.val by clear * - hj hjb_end; omega]
      rw [heq]
    · have hjb_lt : jb.val - 1 < M - 2 := by clear * - jb hjb_pos hjb_end hM4; omega
      have hperm_rot : (List.ofFn (fun i : Fin (M - 2) => f ⟨i.val + 1, by clear * - i hM4; omega⟩)).Perm L_tail := by
        have h1 : List.ofFn (fun i : Fin (M - 2) => f ⟨i.val + 1, by clear * - i hM4; omega⟩) =
            L_tail.eraseIdx (jb.val - 1) ++ [L_tail[jb.val - 1]'(by rw [hLt_len]; exact hjb_lt)] := by
          apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append, List.length_singleton, List.length_eraseIdx_of_lt (by rw [hLt_len]; exact hjb_lt)]; clear * - hLt_len hM4; omega)
          intro j hj _; simp only [List.length_ofFn] at hj
          rw [List.getElem_ofFn]; dsimp only [f]; simp only [Nat.succ_ne_zero, ↓reduceIte]
          by_cases h1 : j < jb.val - 1
          · rw [if_pos (by clear * - h1 hjb_pos; omega), List.getElem_append_left (by rw [List.length_eraseIdx_of_lt (by rw [hLt_len]; exact hjb_lt), hLt_len]; clear * - h1 hjb_lt; omega),
              List.getElem_eraseIdx_of_lt _ h1, hLt_get j hj]
          · by_cases h2 : j < M - 3
            · rw [if_neg (by clear * - h1 hjb_pos; omega), if_pos (by clear * - h2; omega),
                List.getElem_append_left (by rw [List.length_eraseIdx_of_lt (by rw [hLt_len]; exact hjb_lt), hLt_len]; clear * - h2 hM4; omega),
                List.getElem_eraseIdx_of_ge _ (by clear * - h1; omega), hLt_get (j + 1) (by clear * - h2 hM4; omega)]
            · have hjeq : j = M - 3 := by clear * - hj h2 hM4; omega
              rw [if_neg (by clear * - h1 hjb_pos; omega), if_neg (by clear * - h2; omega),
                List.getElem_append_right (by rw [List.length_eraseIdx_of_lt (by rw [hLt_len]; exact hjb_lt), hLt_len]; clear * - hjeq hM4; omega)]
              have hidx0 : j - (L_tail.eraseIdx (jb.val - 1)).length = 0 := by
                rw [List.length_eraseIdx_of_lt (by rw [hLt_len]; exact hjb_lt), hLt_len]; clear * - hjeq hM4; omega
              simp only [hidx0, List.getElem_singleton, hLt_get (jb.val - 1) hjb_lt, show jb.val - 1 + 1 = jb.val by clear * - hjb_pos; omega]
        rw [h1]
        have hsp := List.take_append_drop (jb.val - 1) L_tail
        have hdrop : L_tail.drop (jb.val - 1) = L_tail[jb.val - 1]'(by rw [hLt_len]; exact hjb_lt) :: L_tail.drop jb.val := by
          have := List.drop_eq_getElem_cons (l := L_tail) (i := jb.val - 1) (by rw [hLt_len]; exact hjb_lt)
          simpa only [show jb.val - 1 + 1 = jb.val by clear * - hjb_pos; omega] using this
        rw [List.eraseIdx_eq_take_drop_succ, show jb.val - 1 + 1 = jb.val by clear * - hjb_pos; omega]
        conv_rhs => rw [← hsp, hdrop]
        have hcomm := List.perm_append_comm (l₁ := L_tail.take (jb.val - 1) ++ L_tail.drop jb.val)
          (l₂ := [L_tail[jb.val - 1]'(by rw [hLt_len]; exact hjb_lt)])
        simp only [List.singleton_append] at hcomm
        exact hcomm.trans List.perm_middle.symm
      exact Multiset.coe_eq_coe.mpr hperm_rot
  have hT_le := s5_fam3_perm_sub_le bn cn hbnl hcnl hbnlex hcnlex f hf_ms
  -- Compute T(b, c) and T(bn, cn)
  have hT_b := (s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have := hb3 it hit; omega)
    (fun it hit => by have := hc3 it hit; omega) (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _)) hs1 hs2).2.2.2
  have hT_bn : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) +
      s5DcapAll bn cn = (sr - (bj - 2)) + b₁ := by
    have hsc : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) = 1 + (sr - (bj - 2)) + b₁ := by
      have h1 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) + 2 * (M - 1) = (cn.map S5Item.deg).sum := by
        have hof : (cn.map S5Item.deg).sum = ∑ i : Fin (M - 1), ((cn)[i.val]'(by clear * - i hcnl; omega)).deg := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro i hi _; simp
        rw [hof, show 2 * (M - 1) = ∑ _ : Fin (M - 1), 2 by simp [mul_comm], ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; have := hcn3 _ (List.getElem_mem (l := cn) (n := i.val) (by clear * - i hcnl; omega)); omega
      clear * - h1 hs1n hs2n; omega
    have hdc := s5DcapAll_add_one_eq bn cn (by clear * - hM4; omega) hbnl hcnl (hbn3 _ (List.getElem_mem _)) (hcn3 _ (List.getElem_mem _))
    have hzip : (∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2)
        (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) = s5DcapAll bn cn + 1 := by
      rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
    have hpt : ∀ i : Fin (M - 1),
        (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg) +
        min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2) =
        ((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2 := fun i => by
      have h1 := hbn3 _ (List.getElem_mem (l := bn) (n := i.val) (by clear * - i hbnl; omega))
      have h2 := hcn3 _ (List.getElem_mem (l := cn) (n := i.val) (by clear * - i hcnl; omega)); omega
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, hzip, hsc] at hs; clear * - hs; omega
  -- Compare ∑ (f i - bn[i]) with T(b, c)!
  have hcomp : (∑ i : Fin (M - 1), (f i - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + min (c0 - b0) (bj - cj) ≤
      (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) +
      (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max xb cj) := by
    let g : Fin M → ℕ := fun i => ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
    -- Rewrite ∑ i : Fin (M - 1), (f i - bn[i]) by splitting i = 0, 1 ≤ i < jb, jb ≤ i < M - 2, i = M - 2!
    by_cases hjb_end : jb.val = M - 1
    · rw [if_pos hjb_end, add_zero]
      have hpt : ∀ i : Fin (M - 1),
          (f i - (bn[i.val]'(by clear * - i hbnl; omega)).deg) +
          (if i.val = 0 then min (c0 - b0) (bj - cj) else 0) = g ⟨i.val, by clear * - i hM4; omega⟩ := fun i => by
        rw [(hbn_er i).1 (by clear * - i hjb_end; omega)]; dsimp only [f, g]
        by_cases h0 : i.val = 0
        · rw [if_pos h0, if_pos h0]; simp only [h0, c0'deg, c0, b0, bj, cj]
          clear * - hc0_gt hlt; omega
        · rw [if_neg h0, if_neg h0, if_pos (by clear * - i hjb_end; omega)]; omega
      have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpt i)
      rw [Finset.sum_add_distrib] at hs
      have h0sum : (∑ i : Fin (M - 1), if i.val = 0 then min (c0 - b0) (bj - cj) else 0) = min (c0 - b0) (bj - cj) := by
        have : ∀ i : Fin (M - 1), (if i.val = 0 then min (c0 - b0) (bj - cj) else 0) =
            if i = ⟨0, by clear * - hM4; omega⟩ then min (c0 - b0) (bj - cj) else 0 := fun i => by
          by_cases h : i.val = 0; rw [if_pos h, if_pos (Fin.ext h)]; rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he))]
        simp_rw [this, Finset.sum_ite_eq']; simp
      have hle_M : (∑ i : Fin (M - 1), g ⟨i.val, by clear * - i hM4; omega⟩) ≤ ∑ i : Fin M, g i := by
        let emb0 : Fin (M - 1) → Fin M := fun i => ⟨i.val, by clear * - i hM4; omega⟩
        have hinj : ∀ x ∈ (Finset.univ : Finset (Fin (M - 1))), ∀ y ∈ (Finset.univ : Finset (Fin (M - 1))),
            emb0 x = emb0 y → x = y := fun x _ y _ h => Fin.ext (by simpa only [emb0] using congrArg Fin.val h)
        calc ∑ i : Fin (M - 1), g (emb0 i)
            = ∑ j ∈ Finset.univ.image emb0, g j := (Finset.sum_image hinj).symm
          _ ≤ ∑ j : Fin M, g j := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [h0sum] at hs; dsimp only [g] at hs hle_M; clear * - hs hle_M; omega
    · rw [if_neg hjb_end]
      -- Bijection between Fin (M - 1) \ {0, M - 2} and Fin M \ {0, jb, M - 1}!
      let emb : Fin (M - 1) → Fin M := fun i =>
        if i.val < jb.val then ⟨i.val, by clear * - i hM4; omega⟩ else ⟨i.val + 1, by clear * - i hM4; omega⟩
      have hemb_inj : Function.Injective emb := fun x y h => by
        dsimp only [emb] at h; split_ifs at h with hx hy <;> (have := congrArg Fin.val h; simp at this; apply Fin.ext; omega)
      have hS_sub : (Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1))).image emb ⊆ Finset.univ.erase jb := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
        rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        dsimp only [emb]; split_ifs with hlti <;> intro heq <;> (have := congrArg Fin.val heq; simp at this; clear * - hlti this; omega)
      have hlast_ne : (⟨M - 1, by clear * - hM4; omega⟩ : Fin M) ∉ (Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1))).image emb := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
        have hine : i.val ≠ M - 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        dsimp only [emb] at heq; split_ifs at heq with hlti <;> (have := congrArg Fin.val heq; simp at this; clear * - i hine hlti this hM4 hjb_end; omega)
      have hsum_er : ∑ i ∈ Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1)),
          ((f i - (bn[i.val]'(by clear * - i hbnl; omega)).deg) + (if i.val = 0 then min (c0 - b0) (bj - cj) else 0)) =
          ∑ i ∈ (Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1))).image emb, g i := by
        rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
        apply Finset.sum_congr rfl; intro i hi
        have hine : i.val ≠ M - 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        by_cases h0 : i.val = 0
        · rw [(hbn_er i).1 (by clear * - h0 hjb_pos; omega)]; dsimp only [f, g, emb]
          rw [if_pos h0, if_pos h0, if_pos (by clear * - h0 hjb_pos; omega)]; simp only [h0, c0'deg, c0, b0, bj, cj]
          clear * - hc0_gt hlt; omega
        · by_cases hlti : i.val < jb.val
          · rw [(hbn_er i).1 hlti]; dsimp only [f, g, emb]
            rw [if_neg h0, if_neg h0, if_pos hlti, if_pos hlti]; simp
          · rw [(hbn_er i).2 (by clear * - hlti; omega)]; dsimp only [f, g, emb]
            rw [if_neg h0, if_neg h0, if_neg hlti, if_neg hlti, if_pos (by clear * - i hine hM4; omega)]; simp
      have h0sum : ∑ i ∈ Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1)),
          (if i.val = 0 then min (c0 - b0) (bj - cj) else 0) = min (c0 - b0) (bj - cj) := by
        have h0in : (⟨0, by clear * - hM4; omega⟩ : Fin (M - 1)) ∈ Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1)) := by
          rw [Finset.mem_erase]; refine ⟨fun h => ?_, Finset.mem_univ _⟩; have := congrArg Fin.val h; simp at this; clear * - this hM4; omega
        have : ∀ i : Fin (M - 1), (if i.val = 0 then min (c0 - b0) (bj - cj) else 0) =
            if i = ⟨0, by clear * - hM4; omega⟩ then min (c0 - b0) (bj - cj) else 0 := fun i => by
          by_cases h : i.val = 0; rw [if_pos h, if_pos (Fin.ext h)]; rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he))]
        simp_rw [this, Finset.sum_ite_eq']; rw [if_pos h0in]
      have hlast_term : f ⟨M - 2, by clear * - hM4; omega⟩ - (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg ≤
          g jb + g ⟨M - 1, by clear * - hM4; omega⟩ + (((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max xb cj) := by
        rw [(hbn_er ⟨M - 2, by clear * - hM4; omega⟩).2 (by dsimp; clear * - jb hjb_end hM4; omega)]; dsimp only [f, g, xb, cj]
        simp only [show ¬ (M - 2 = 0) by clear * - hM4; omega, show ¬ (M - 2 < jb.val) by clear * - jb hjb_end hM4; omega,
          show ¬ (M - 2 < M - 2) by omega, ↓reduceIte, show M - 2 + 1 = M - 1 by clear * - hM4; omega]
        omega
      have hsplit_lhs := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin (M - 1))))
        (f := fun i : Fin (M - 1) => f i - (bn[i.val]'(by clear * - i hbnl; omega)).deg) (Finset.mem_univ ⟨M - 2, by clear * - hM4; omega⟩)
      have hsum_img_le : (∑ i ∈ (Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1))).image emb, g i) +
          g jb + g ⟨M - 1, by clear * - hM4; omega⟩ ≤ ∑ i : Fin M, g i := by
        have hsub2 : (Finset.univ.erase (⟨M - 2, by clear * - hM4; omega⟩ : Fin (M - 1))).image emb ⊆
            (Finset.univ.erase jb).erase ⟨M - 1, by clear * - hM4; omega⟩ := by
          intro z hz; rw [Finset.mem_erase]; exact ⟨fun h => hlast_ne (h ▸ hz), hS_sub hz⟩
        have h1 := Finset.sum_le_sum_of_subset (f := g) hsub2
        have hm1_in : (⟨M - 1, by clear * - hM4; omega⟩ : Fin M) ∈ Finset.univ.erase jb := by
          rw [Finset.mem_erase]; exact ⟨fun h => hjb_end (congrArg Fin.val h).symm, Finset.mem_univ _⟩
        have h2 := Finset.add_sum_erase (s := Finset.univ.erase jb) (f := g) hm1_in
        have h3 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin M))) (f := g) (Finset.mem_univ jb)
        clear * - h1 h2 h3; omega
      rw [Finset.sum_add_distrib, h0sum] at hsum_er
      dsimp only [g] at hsum_er hsum_img_le hlast_term; dsimp only at hsplit_lhs
      clear * - hsplit_lhs hsum_er hlast_term hsum_img_le; omega
  dsimp only [bj, cj, c0, b0, xb] at hT_bn hcomp ⊢
  clear * - hT_le hcomp hT_b hT_bn hover'; omega


private def s5Fam3O1Mode {M : ℕ} (b c : List S5Item) (sr : ℕ) (hM4 : 4 ≤ M)
    (hbl : b.length = M) (hcl : c.length = M) : Prop :=
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  (xb < yc ∧ sr - s5DcapAll b c ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - b0)) ∨
  (yc < xb ∧ sr - s5DcapAll b c ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - b0)) ∨
  (4 ≤ xb ∧ xb = yc) ∨
  (xb = 3 ∧ yc = 3 ∧ 2 * (sr - s5DcapAll b c) ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 7)) ∨
  (xb = 3 ∧ yc = 3 ∧ sr - s5DcapAll b c ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6) ∧
    (sr - s5DcapAll b c) + 1 + (c.filter (fun z => decide (4 ≤ z.deg))).length ≤
      (b.filter (fun z => decide (4 ≤ z.deg))).length)


private lemma s5_fam3_O1_hex_drop_ms {M : ℕ} (c cn : List S5Item) (hM4 : 4 ≤ M)
    (hcl : c.length = M) (hcnl : cn.length = M - 1) (c0' : S5Item) (T bj_d : ℕ)
    (hc0'd : c0'.deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg - (bj_d - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg))
    (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (c0' ::ₘ (c : Multiset S5Item)))
    (hT : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ T) :
    (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - T)) +
      min (((c)[0]'(by clear * - hM4 hcl; omega)).deg - T) (bj_d - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) =
      ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - T) := by
  have h := congrArg (fun m : Multiset S5Item => (m.map (fun z => z.deg - T)).sum) hcn_ms
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hc0'd] at h
  have hcj0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - T = 0 := by clear * - hT; omega
  rw [hcj0, zero_add] at h
  have h1 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - T)) = (cn.map (fun z => z.deg - T)).sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro i hi _; simp
  have h2 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - T)) = (c.map (fun z => z.deg - T)).sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
  rw [h1, h2]; clear * - h; omega


private lemma s5_fam3_O1_step_hub_cO {M sr c₁ : ℕ} (b c cn : List S5Item) (hM4 : 4 ≤ M)
    (hbl : b.length = M) (hcl : c.length = M)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hover : s5DcapAll b c < sr)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (jb : Fin M) (hjb4 : 4 ≤ (b[jb.val]'(by clear * - jb hbl; omega)).deg)
    (hjb_le_b0 : (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0_gt : (b[0]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [])
    (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg),
        S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
          (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops :: ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item))) :
    (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr ∧
    3 + (sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) + s5ItemsU1 cn +
      (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ := by
  have hcn_kO_le : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤
      (c.filter (fun z => decide (0 < s5ItemO z))).length + 1 := by
    have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 0 < s5ItemO z)).card) hcn_ms
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      if_neg (show ¬ (0 < s5ItemO ((c)[M - 1]'(by clear * - hM4 hcl; omega))) by simp [s5ItemO, hcm_cl]),
      Multiset.card_zero] at h
    split_ifs at h <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h; omega)
  have hcn_u1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
    have h := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
    have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 = 0 := by simp [S5Item.u1, s5ItemU1, hcm_cl]
    have hge2 : 2 ≤ s5OpDF (S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
        (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops) := by simp [s5OpDF]; omega
    have h2 : s5ItemU1 ⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg),
        S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
          (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops :: ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩ =
        s5ItemU1 ((c)[0]'(by clear * - hM4 hcl; omega)) :=
      s5_fam3_itemU1_cons_ge2 _ _ _ hge2
    dsimp only [s5ItemsU1]; dsimp only [S5Item.u1] at h1; rw [h1, zero_add, h2] at h; clear * - h; omega
  have hsr_sub : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := by
    have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
    have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
      rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    have h0_mem : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ s5DcapAll b c + 1 := by
      rw [← hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
    clear * - h0_mem hjb_le_b0 hc0_gt hover; omega
  exact ⟨hsr_sub, by clear * - hub_cO hcn_u1_le hcn_kO_le hjb4 hsr_sub hM4; omega⟩


private lemma s5_fam3_O1_box_handoff {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hyx : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hbbox : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hcbox : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O4 : ∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg)
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hcdf5 : 1 ≤ s5ItemsDF c ∨ 5 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
      bf.length ≤ M ∧ 1 ≤ Dmf ∧
      List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
      (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
      (∀ it ∈ bf, 3 ≤ it.deg) ∧ (∀ it ∈ cf, 3 ≤ it.deg) ∧
      (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
      (∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hbf3; omega)).dF < it.dF →
        (bf[0]'(by clear * - hbf3; omega)).deg ≤ it.deg + (cf[bf.length - 1]'(by clear * - hbf3 hcf_l; omega)).deg) ∧
      (∀ it ∈ cf, it.ops ≠ [] →
        (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ≤ it.deg + (bf[bf.length - 1]'(by clear * - hbf3; omega)).deg) ∧
      (3 ≤ Dmf →
        (∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∨
        (Dmf = 3 ∧ (∀ w ∈ bf, w.dF = 0) ∧ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg ∧
          (∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg) ∧
          (((bf[0]'(by clear * - hbf3; omega)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧
            (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ≤ 8 ∧ 13 ≤ b₁ + c₁) ∧
          srf ≤ s5DcapAll bf cf)) ∧
      (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
      (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
      (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
      (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
      3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
      (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  have hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + yc := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega),
      by have h := s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega); clear * - h hbbox; omega⟩
  have hc_rng : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ xb + yc := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcl hM4; omega) hi (by clear * - hM4 hcl; omega),
      by have h := s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcl; omega); clear * - h hcbox; omega⟩
  have hex0 : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - (xb + yc))) = 0 :=
    Finset.sum_eq_zero (fun i _ => by have h := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).2; clear * - h; omega)
  have hdich := s5_fam3_cap_dichotomy (xb := xb) (yc := yc)
    (K := s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length)
    b c hM4 hbl hcl hblex hclex (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
    (by clear * - hyx; omega) (fun it hit => (hb_rng it hit).1) hc_rng
    hs1 hs2 hub_b (by clear * - hub_cO; omega) hover (by rw [hex0]; clear * - hover; omega)
  rcases hdich with ⟨hxb3', hyc3'⟩ | ⟨hxb4, hyc3', _, _, _, _⟩ | ⟨hxb5, hyc3', _, hk3_bd, _, h13, _⟩ | ⟨hxb6, hyc4, _, _, _, _⟩
  · exfalso; clear * - hxb3' hyc3' hyx; omega
  · rcases s5_F3A_ge5_fam3_46_loop M b c le_rfl (by clear * - hM4; omega) hb1 hc1 hDm1 (Or.inl ⟨hxb4, hyc3'⟩)
        hbl hcl hblex hclex hb_all hc_all hb_rng hc_rng hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hcdf5
        hs1 hs2 hsrc hsrb hub_b hub_cO with
      ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
       hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
       hsrcf, hsrbf, hub_bf, hstopf⟩
    exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
      hbf_op1, hcf_ops, hbf_gap, hcf_gap, fun h3 => Or.inl (hDm_invf h3).2, hDm_Of, hcdf5',
      hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hub_bf, hstopf⟩
  · rcases s5_F3A_ge5_fam3_53_loop M b c le_rfl (by clear * - hM4; omega) hb1 hc1 h13 hDm1
        hbl hcl hblex hclex hb_all hc_all
        (fun it hit => by have h := (hb_rng it hit).1; clear * - h hxb5; omega)
        (fun it hit => ⟨by have h := (hc_rng it hit).1; clear * - h hyc3'; omega,
          by have h := (hc_rng it hit).2; clear * - h hxb5 hyc3'; omega⟩)
        hb_op1 hc_ops hc_O4 hb_gap hc_gap (fun h3 => Or.inl (hDm_inv h3).2) hDm_O
        hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) (fun _ => by clear * - hk3_bd; omega) with
      ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf5, hcf_rng,
       hbf_op1, hcf_ops, hcf_O4, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
       hsrcf, hsrbf, hub_bf, hsr_le⟩
    exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all,
      fun it hit => by have h := hbf5 it hit; clear * - h; omega, fun it hit => (hcf_rng it hit).1,
      hbf_op1, hcf_ops, hbf_gap, hcf_gap,
      fun h3 => by
        rcases hDm_invf h3 with h1 | ⟨hDm3, hcl_all⟩
        · exact Or.inl h1
        · exact Or.inr ⟨hDm3, hcl_all, hbf5 _ (List.getElem_mem _), hcf_O4,
            ⟨Or.inr hbf5, (hcf_rng _ (List.getElem_mem _)).2, h13⟩, hsr_le⟩,
      hDm_Of, Or.inr (hbf5 _ (List.getElem_mem _)), hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
      hsrcf, hsrbf, hub_bf, Or.inl hsr_le⟩
  · rcases s5_F3A_ge5_fam3_46_loop M b c le_rfl (by clear * - hM4; omega) hb1 hc1 hDm1 (Or.inr ⟨hxb6, hyc4⟩)
        hbl hcl hblex hclex hb_all hc_all hb_rng hc_rng hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hcdf5
        hs1 hs2 hsrc hsrb hub_b hub_cO with
      ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
       hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
       hsrcf, hsrbf, hub_bf, hstopf⟩
    exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
      hbf_op1, hcf_ops, hbf_gap, hcf_gap, fun h3 => Or.inl (hDm_invf h3).2, hDm_Of, hcdf5',
      hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hub_bf, hstopf⟩


private lemma s5_fam3_O1_mode2_step1_gt {M' sr' b₁ c₁ xb : ℕ} (bn cn : List S5Item)
    (hM5 : 4 ≤ M') (hxb4 : 4 ≤ xb) (hbnl : bn.length = M') (hcnl : cn.length = M')
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hbn_rng : ∀ it ∈ bn, xb ≤ it.deg ∧ it.deg ≤ 2 * xb)
    (hcn_ge : ∀ it ∈ cn, xb + 1 ≤ it.deg)
    (hs1n : (bn.map S5Item.deg).sum = (2 * M' + 1) + sr' + c₁)
    (hs2n : (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁)
    (hsrcn : sr' + 3 ≤ M' + c₁) (hsrbn : sr' + 3 ≤ M' + b₁)
    (hover' : s5DcapAll bn cn < sr') :
    sr' - s5DcapAll bn cn < ∑ i : Fin M', (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (2 * xb + 1)) := by
  by_contra hle_ex
  have hbn_pw := hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcn_pw := hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  rcases s5_fam3_AB_sums bn cn hM5 hbnl hcnl
      (fun it hit => by have h := (hbn_rng it hit).1; clear * - h hxb4; omega)
      (fun it hit => by have h := hcn_ge it hit; clear * - h hxb4; omega)
      (by have h := (hbn_rng _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM5 hbnl; omega))).1; clear * - h hxb4; omega)
      (by have h := hcn_ge _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM5 hcnl; omega)); clear * - h hxb4; omega)
      hs1n hs2n with ⟨hAsum', hBsum', _, _⟩
  let ccap : Fin M' → ℕ := fun i => min ((cn)[i.val]'(by clear * - i hcnl; omega)).deg (2 * xb + 1)
  have hcc_rng : ∀ i : Fin M', xb + 1 ≤ ccap i ∧ ccap i ≤ 2 * xb + 1 := fun i => by
    have h := hcn_ge _ (List.getElem_mem (l := cn) (n := i.val) (by clear * - i hcnl; omega))
    dsimp only [ccap]; clear * - h hxb4; omega
  have hApos' : (0 : ℤ) < ∑ i : Fin M', (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2 -
      2 * min (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) := by
    have hEq : ∑ i : Fin M', (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2 -
        2 * min (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) =
        ∑ i : Fin M', (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2 -
        2 * min (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2) ((((cn)[i.val]'(by clear * - i hcnl; omega)).deg : ℤ) - 2) + 1) := by
      apply Finset.sum_congr rfl; intro i _; have h := (hbn_rng _ (List.getElem_mem (l := bn) (n := i.val) (by clear * - i hbnl; omega))).2; dsimp only [ccap]; clear * - h; omega
    rw [hEq, hAsum']; clear * - hsrcn hover'; omega
  have hBpos' : (0 : ℤ) < ∑ i : Fin M', (((ccap i : ℤ) - 2) -
      2 * min (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) := by
    have hsp : ∀ i : Fin M',
        ((((cn)[i.val]'(by clear * - i hcnl; omega)).deg : ℤ) - 2 -
          2 * min (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2) ((((cn)[i.val]'(by clear * - i hcnl; omega)).deg : ℤ) - 2) + 1) =
        (((ccap i : ℤ) - 2) - 2 * min (((bn[i.val]'(by clear * - i hbnl; omega)).deg : ℤ) - 2) ((ccap i : ℤ) - 2) + 1) +
          ((((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (2 * xb + 1) : ℕ) : ℤ) := fun i => by
      have h := (hbn_rng _ (List.getElem_mem (l := bn) (n := i.val) (by clear * - i hbnl; omega))).2; dsimp only [ccap]; clear * - h; omega
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hsp i)
    rw [hBsum', Finset.sum_add_distrib] at hsum
    have hex_z : (∑ i : Fin M', ((((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (2 * xb + 1) : ℕ) : ℤ)) =
        ((∑ i : Fin M', (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (2 * xb + 1)) : ℕ) : ℤ) := by push_cast; rfl
    rw [hex_z] at hsum; clear * - hsum hle_ex hsrbn hover'; omega
  rcases s5_fam3_exists_pos_int _ hApos' with ⟨i1, hi1⟩
  rcases s5_fam3_exists_pos_int _ hBpos' with ⟨i2, hi2⟩
  have hb1' := hbn_rng _ (List.getElem_mem (l := bn) (n := i1.val) (by clear * - i1 hbnl; omega))
  have hb2' := hbn_rng _ (List.getElem_mem (l := bn) (n := i2.val) (by clear * - i2 hbnl; omega))
  have hc1' := hcc_rng i1; have hc2' := hcc_rng i2
  by_cases hle12 : i1.val ≤ i2.val
  · have hm1 := s5h_getElem_deg_le_of_le hbn_pw hle12 (by clear * - i1 hbnl; omega) (by clear * - i2 hbnl; omega)
    have hm2 := s5h_getElem_deg_le_of_le hcn_pw hle12 (by clear * - i1 hcnl; omega) (by clear * - i2 hcnl; omega)
    dsimp only [ccap] at hi1 hi2 hc1' hc2' ⊢; clear * - hxb4 hb1' hb2' hc1' hc2' hi1 hi2 hm1 hm2; omega
  · have hm1 := s5h_getElem_deg_le_of_le hbn_pw (i := i2.val) (j := i1.val) (by clear * - hle12; omega) (by clear * - i2 hbnl; omega) (by clear * - i1 hbnl; omega)
    have hm2 := s5h_getElem_deg_le_of_le hcn_pw (i := i2.val) (j := i1.val) (by clear * - hle12; omega) (by clear * - i2 hcnl; omega) (by clear * - i1 hcnl; omega)
    dsimp only [ccap] at hi1 hi2 hc1' hc2' ⊢; clear * - hxb4 hb1' hb2' hc1' hc2' hi1 hi2 hm1 hm2; omega


private lemma s5_fam3_O1_step_m0 {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbbox : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O4 : ∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg)
    (hcm_cl_all : ∀ it ∈ c, it.deg = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg → it.ops = [])
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hxy : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hex_c : sr - s5DcapAll b c ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[0]'(by clear * - hM4 hbl; omega)).deg)) :
    ∃ (bn cn : List S5Item) (sr' Dm' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧ List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤
        (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 4 ≤ it.deg) ∧
      (∀ it ∈ cn, it.deg = ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg → it.ops = []) ∧
      (∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
        (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∧
      (∀ it ∈ cn, it.ops ≠ [] →
        ((cn)[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (3 ≤ Dm' → (2 * Dm' ≤ b₁ + 1 ∨ Dm' = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm' - 2 ≤ w.dF) ∧
      (3 ≤ Dm' → ∃ y ∈ cn, Dm' ≤ s5ItemO y) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsU1 cn + (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ ∧
      (∀ (hM5 : 4 ≤ M - 1), s5DcapAll bn cn < sr' → s5Fam3O1Mode bn cn sr' hM5 hbnl hcnl) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let c0 := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  have hxb3 : 3 ≤ xb := hb3 _ (List.getElem_mem _)
  have hyc3 : 3 ≤ yc := hc3 _ (List.getElem_mem _)
  have hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ b0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega),
           s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)⟩
  have hc_rng_lo : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ c0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcl hM4; omega) hi (by clear * - hM4 hcl; omega),
           s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcl; omega)⟩
  have hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hcm_cl_all _ (List.getElem_mem _) rfl
  rcases s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have h := hb3 it hit; clear * - h; omega)
      (fun it hit => by have h := hc3 it hit; clear * - h; omega) (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
      hs1 hs2 with ⟨hAsum, _, _, _⟩
  have hc0_gt : b0 < c0 := by
    by_contra hle
    have h0 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - b0)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by have h := (hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - h hle; omega)
    rw [h0] at hex_c; clear * - hex_c hover; omega
  have hptA : ∀ i : Fin M,
      (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
      (if yc < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then (2 : ℤ) else 0) := fun i => by
    have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
    have hci := hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
    clear * - hbi hci hbbox hxy hxb3 hyc3; split_ifs <;> omega
  have h2cnt : 2 ≤ (Finset.univ.filter (fun i : Fin M => yc < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc)).card := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
    rw [hAsum] at hs
    have hcard : (∑ i : Fin M, if yc < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then (2 : ℤ) else 0) =
        2 * ((Finset.univ.filter (fun i : Fin M => yc < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc)).card : ℤ) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; clear * -; split_ifs <;> omega
    rw [hcard] at hs; clear * - hs hub_cO hover; omega
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) h2cnt) with ⟨j1, hj1, j2, hj2, hne12⟩
  rcases (Finset.mem_filter.mp hj1).2 with ⟨hj1b, hj1c⟩
  rcases (Finset.mem_filter.mp hj2).2 with ⟨hj2b, hj2c⟩
  let jb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j1 else j2
  let kb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j2 else j1
  have hkb_ne : kb ≠ jb := by dsimp only [jb, kb]; split_ifs; exact hne12.symm; exact hne12
  have hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
    dsimp only [jb, kb]; split_ifs with h; exact h; clear * - h; omega
  have hjb_bc : yc < (b[jb.val]'(by clear * - jb hbl; omega)).deg ∧ ((c)[jb.val]'(by clear * - jb hcl; omega)).deg = yc := by
    dsimp only [jb]; split_ifs; exact ⟨hj1b, hj1c⟩; exact ⟨hj2b, hj2c⟩
  have hjb_le_b0 : (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ b0 := (hb_rng _ (List.getElem_mem _)).2
  have hjb_pos : 1 ≤ jb.val := by
    by_contra h0; have heq : jb.val = 0 := by clear * - h0; omega
    have h1 := hjb_bc.2; simp only [heq] at h1; clear * - h1 hjb_le_b0 hc0_gt hjb_bc; omega
  rcases s5_fam3_clean_cm_step b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3
      (by clear * - hjb_bc hjb_le_b0 hyc3; omega) (by clear * - hjb_bc hjb_le_b0 hc0_gt hyc3; omega)
      hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) hover
      jb kb hkb_ne hjb_df hcm_cl hjb_bc.1 (by dsimp only [yc, c0, b0] at *; clear * - hc0_gt hjb_le_b0 hjb_bc; omega)
      (by clear * - hjb_le_b0 hbbox; omega) with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, _, hcn_mem, _, hbn_ms, hcn_ms,
     hbn3, hcn3, hbn_op1, hcn_ops, hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n,
     hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, _, _, hbn_last, hcn_last, hbn0_le⟩
  have hxb_eq : (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg = xb := by
    have hne_it : b[M - 1]'(by clear * - hM4 hbl; omega) ≠ b[jb.val]'(by clear * - jb hbl; omega) := fun h => by
      have hd := congrArg S5Item.deg h; dsimp only [xb] at *; clear * - hd hjb_bc hxy; omega
    have hin : b[M - 1]'(by clear * - hM4 hbl; omega) ∈ bn := by
      have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[M - 1]'(by clear * - hM4 hbl; omega))) hbn_ms
      simp only [Multiset.count_cons_of_ne hne_it, Multiset.coe_count] at hcnt
      exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
    rcases List.getElem_of_mem hin with ⟨i, hi, hi_eq⟩
    have hle := s5h_getElem_deg_le_of_le (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hbnl hM4; omega) hi (by clear * - hM4 hbnl; omega)
    rw [hi_eq] at hle; exact le_antisymm hle hbn_last
  have hyc_eq : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = yc := by
    have hkyc2 : 2 ≤ (c.filter (fun z => decide (z.deg = yc))).length := by
      rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = yc)]
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if ((c)[i.val]'(by clear * - i hcl; omega)).deg = yc then (1 : ℕ) else 0)
        (Finset.subset_univ ({j1, j2} : Finset (Fin M)))
      rw [Finset.sum_pair hne12] at hsub; simp only [hj1c, hj2c, ↓reduceIte] at hsub; exact hsub
    have hcn_kyc : 1 ≤ (cn.filter (fun z => decide (z.deg = yc))).length := by
      have hyeq : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = yc := rfl
      have hne1 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≠ yc := by dsimp only [c0, yc] at hc0_gt hjb_le_b0 hjb_bc ⊢; clear * - hc0_gt hjb_le_b0 hjb_bc; omega
      have hne2 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) ≠ yc := by
        dsimp only [c0, yc] at hc0_gt hjb_le_b0 hjb_bc ⊢; clear * - hc0_gt hjb_le_b0 hjb_bc; omega
      have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = yc)).card) hcn_ms
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
        if_pos hyeq, if_neg hne1, if_neg hne2, Multiset.card_singleton, Multiset.card_zero] at h
      clear * - h hkyc2; omega
    have hne_nil : cn.filter (fun z => decide (z.deg = yc)) ≠ [] := fun h => by simp [h] at hcn_kyc
    rcases List.exists_mem_of_ne_nil _ hne_nil with ⟨z, hz⟩
    rcases List.mem_filter.mp hz with ⟨hzin, hzdeg⟩; simp only [decide_eq_true_eq] at hzdeg
    rcases List.getElem_of_mem hzin with ⟨i, hi, rfl⟩
    have hle := s5h_getElem_deg_le_of_le (hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega)
    rw [hzdeg] at hle; exact le_antisymm hle hcn_last
  have hhub := (s5_fam3_O1_step_hub_cO b c cn hM4 hbl hcl hb3 hc3 hover hub_cO jb
    (by clear * - hjb_bc hyc3; omega) hjb_le_b0 hc0_gt hcm_cl hcn_ms).2
  have hdrop_ex := s5_fam3_O1_hex_drop_ms c cn hM4 hcl hcnl _ b0 (b[jb.val]'(by clear * - jb hbl; omega)).deg rfl hcn_ms (by clear * - hjb_bc hjb_le_b0; omega)
  have hex_bn0 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - b0)) ≤
      ∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[0]'(by clear * - hM4 hbnl; omega)).deg) :=
    Finset.sum_le_sum (fun i _ => by clear * - hbn0_le; omega)
  refine ⟨bn, cn, sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2), max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1),
    hbnl, hcnl, by clear * - hDm1; omega, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3,
    by clear * - hbn0_le hbbox hbn_last hcn_last; omega, hbn_op1, hcn_ops,
    fun it hit hO => by rcases hcn_mem it hit with rfl | hin; dsimp only [c0, yc] at *; clear * - hc0_gt hjb_le_b0 hjb_bc hyc3; omega; exact hc_O4 it hin hO,
    fun it hit hdeg => by
      rw [hyc_eq] at hdeg
      rcases hcn_mem it hit with rfl | hin
      · exfalso; dsimp only [c0, yc] at *; clear * - hdeg hc0_gt hjb_le_b0 hjb_bc; omega
      · exact hcm_cl_all it hin hdeg,
    hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hhub,
    fun _ hover' => Or.inl ⟨by
      rw [s5_fam3_getElem_deg_eq bn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hbnl; omega) (by clear * - hM4 hbnl; omega) (by clear * - hM4; omega),
        s5_fam3_getElem_deg_eq cn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hcnl; omega) (by clear * - hM4 hcnl; omega) (by clear * - hM4; omega),
        hxb_eq, hyc_eq]; exact hxy, ?_⟩⟩
  have hTdrop := s5_fam3_O1_T_drop b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex hb3 hc3 hbn3 hcn3
    jb hjb_pos hjb_bc.1 hc0_gt hbn_ms hcn_ms hs1 hs2 hs1n hs2n (le_of_lt hover')
  have h0 : (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max xb yc) = 0 := by
    split_ifs; rfl; rw [hjb_bc.2]; clear * -; omega
  dsimp only [xb, yc, b0] at hdrop_ex hex_c h0 hex_bn0 ⊢
  rw [h0, add_zero] at hTdrop; clear * - hTdrop hdrop_ex hex_c hex_bn0; omega


private lemma s5_fam3_O1_step_m1 {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbbox : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gt_box : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg <
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O4 : ∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg)
    (hcm_cl_all : ∀ it ∈ c, it.deg = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg → it.ops = [])
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hyx : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hex_c : sr - s5DcapAll b c ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[0]'(by clear * - hM4 hbl; omega)).deg)) :
    ∃ (bn cn : List S5Item) (sr' Dm' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧ List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤
        (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 4 ≤ it.deg) ∧
      (∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
        (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∧
      (∀ it ∈ cn, it.ops ≠ [] →
        ((cn)[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (3 ≤ Dm' → (2 * Dm' ≤ b₁ + 1 ∨ Dm' = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm' - 2 ≤ w.dF) ∧
      (3 ≤ Dm' → ∃ y ∈ cn, Dm' ≤ s5ItemO y) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsU1 cn + (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ ∧
      (((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (4 ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      ((((cn)[0]'(by clear * - hM4 hcnl; omega)).deg ≤
        (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∨
       ((∀ it ∈ cn, it.deg = ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg → it.ops = []) ∧
        (∀ (hM5 : 4 ≤ M - 1), s5DcapAll bn cn < sr' → s5Fam3O1Mode bn cn sr' hM5 hbnl hcnl))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let c0 := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  have hxb3 : 3 ≤ xb := hb3 _ (List.getElem_mem _)
  have hyc3 : 3 ≤ yc := hc3 _ (List.getElem_mem _)
  have hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ b0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega),
           s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)⟩
  have hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hcm_cl_all _ (List.getElem_mem _) rfl
  rcases s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have h := hb3 it hit; clear * - h; omega)
      (fun it hit => by have h := hc3 it hit; clear * - h; omega) (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
      hs1 hs2 with ⟨hAsum, _, _, _⟩
  have hc0_gt : b0 < c0 := by clear * - hc_gt_box hbbox; omega
  have hj1_ex : ∃ j1 : Fin M, 1 ≤ j1.val ∧ j1.val < M - 1 ∧ ((c)[j1.val]'(by clear * - j1 hcl; omega)).deg ≤ xb := by
    by_contra hno; push Not at hno
    have hA0m : (((b[0]'(by clear * - hM4 hbl; omega)).deg : ℤ) - 2 -
          2 * min (((b[0]'(by clear * - hM4 hbl; omega)).deg : ℤ) - 2) ((((c)[0]'(by clear * - hM4 hcl; omega)).deg : ℤ) - 2) + 1) +
        (((b[M - 1]'(by clear * - hM4 hbl; omega)).deg : ℤ) - 2 -
          2 * min (((b[M - 1]'(by clear * - hM4 hbl; omega)).deg : ℤ) - 2) ((((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg : ℤ) - 2) + 1) ≤ 0 := by
      have hb0_ge := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1
      dsimp only [b0, c0, xb, yc] at hc0_gt hb0_ge hxb3 hyc3 hyx ⊢; clear * - hc0_gt hb0_ge hxb3 hyc3 hyx; omega
    have hmid : ∀ i : Fin M, i ≠ ⟨0, by clear * - hM4; omega⟩ → i ≠ ⟨M - 1, by clear * - hM4; omega⟩ →
        (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
          2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤ 0 := fun i h0 hm => by
      have h1 : 1 ≤ i.val := by by_contra h; exact h0 (Fin.ext (by dsimp; clear * - h; omega))
      have h2 : i.val < M - 1 := by by_contra h; exact hm (Fin.ext (by dsimp; clear * - i h hM4; omega))
      have hci := hno i h1 h2
      have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      clear * - hci hbi hbbox hyx hxb3 hyc3; omega
    have hsum_le : (∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1)) ≤ 0 := by
      let fA : Fin M → ℤ := fun i => ((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1
      have hne0m : (⟨0, by clear * - hM4; omega⟩ : Fin M) ≠ ⟨M - 1, by clear * - hM4; omega⟩ := fun h => by
        have hv := congrArg Fin.val h; simp at hv; clear * - hv hM4; omega
      have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset (Fin M))) (f := fA) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
      have hm_in : (⟨M - 1, by clear * - hM4; omega⟩ : Fin M) ∈ Finset.univ.erase ⟨0, by clear * - hM4; omega⟩ :=
        Finset.mem_erase.mpr ⟨hne0m.symm, Finset.mem_univ _⟩
      have h2 := Finset.add_sum_erase (s := Finset.univ.erase ⟨0, by clear * - hM4; omega⟩) (f := fA) hm_in
      have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by clear * - hM4; omega⟩).erase ⟨M - 1, by clear * - hM4; omega⟩, fA i ≤ 0 :=
        Finset.sum_nonpos (fun i hi => by
          have h1' := Finset.mem_erase.mp hi; have h2' := Finset.mem_erase.mp h1'.2
          exact hmid i h2'.1 h1'.1)
      dsimp only [fA] at h1 h2 hrest; clear * - h1 h2 hrest hA0m; omega
    rw [hAsum] at hsum_le; clear * - hsum_le hub_cO hover; omega
  rcases hj1_ex with ⟨j1, hj1_pos, hj1_lt, hj1_c⟩
  let j2 : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
  have hne12 : j1 ≠ j2 := fun h => by have hv := congrArg Fin.val h; simp [j2] at hv; clear * - hv hj1_lt; omega
  let jb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j1 else j2
  let kb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j2 else j1
  have hkb_ne : kb ≠ jb := by dsimp only [jb, kb]; split_ifs; exact hne12.symm; exact hne12
  have hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
    dsimp only [jb, kb]; split_ifs with h; exact h; clear * - h; omega
  have hjb_pos : 1 ≤ jb.val := by dsimp only [jb]; split_ifs; exact hj1_pos; simp [j2]; clear * - hM4; omega
  have hjb_c : ((c)[jb.val]'(by clear * - jb hcl; omega)).deg ≤ xb := by
    dsimp only [jb]; split_ifs; exact hj1_c; dsimp only [j2]; clear * - hyx; omega
  have hjb_rng := hb_rng _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
  rcases s5_fam3_clean_cm_step b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3
      (by clear * - hjb_rng hyc3 hyx; omega) (by clear * - hc0_gt hjb_rng hyc3 hyx; omega)
      hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) hover
      jb kb hkb_ne hjb_df hcm_cl (by clear * - hjb_rng hyx; omega)
      (by dsimp only [yc, c0, b0, xb] at *; clear * - hc0_gt hjb_rng hyx; omega) (by clear * - hjb_rng hbbox; omega) with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, _, hcn_mem, _, hbn_ms, hcn_ms,
     hbn3, hcn3, hbn_op1, hcn_ops, hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n,
     hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, _, _, hbn_last, hcn_last, hbn0_le⟩
  have hyc'_le_xb : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ≤ xb := by
    have hcn_mem_le : ∃ z ∈ cn, z.deg ≤ xb := by
      have hne0 : ((c)[j1.val]'(by clear * - j1 hcl; omega)) ≠ ((c)[0]'(by clear * - hM4 hcl; omega)) := fun h => by
        have hd := congrArg S5Item.deg h; dsimp only [c0] at *; clear * - hd hj1_c hc_gt_box hyc3; omega
      by_cases hEq : ((c)[j1.val]'(by clear * - j1 hcl; omega)) = ((c)[M - 1]'(by clear * - hM4 hcl; omega))
      · have h2 : 2 ≤ (c.filter (fun z => decide (z = ((c)[M - 1]'(by clear * - hM4 hcl; omega))))).length := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z = ((c)[M - 1]'(by clear * - hM4 hcl; omega)))]
          have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if ((c)[i.val]'(by clear * - i hcl; omega)) = ((c)[M - 1]'(by clear * - hM4 hcl; omega)) then (1 : ℕ) else 0)
            (Finset.subset_univ ({j1, j2} : Finset (Fin M)))
          rw [Finset.sum_pair hne12] at hsub; simp only [hEq, j2, ↓reduceIte] at hsub; exact hsub
        rw [← s5_fam3_count_eq_filter] at h2
        have hne_m0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)) ≠ ((c)[0]'(by clear * - hM4 hcl; omega)) := hEq ▸ hne0
        have hcnt := congrArg (fun m : Multiset S5Item => m.count ((c)[M - 1]'(by clear * - hM4 hcl; omega))) hcn_ms
        simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne hne_m0, Multiset.count_cons, Multiset.coe_count] at hcnt
        have hin : ((c)[M - 1]'(by clear * - hM4 hcl; omega)) ∈ cn := List.count_pos_iff.mp (by split_ifs at hcnt <;> (clear * - hcnt h2; omega))
        exact ⟨_, hin, by dsimp only [xb]; clear * - hyx; omega⟩
      · have hcnt := congrArg (fun m : Multiset S5Item => m.count ((c)[j1.val]'(by clear * - j1 hcl; omega))) hcn_ms
        simp only [Multiset.count_cons_of_ne hEq, Multiset.count_cons_of_ne hne0, Multiset.count_cons, Multiset.coe_count] at hcnt
        have hin : ((c)[j1.val]'(by clear * - j1 hcl; omega)) ∈ cn := List.count_pos_iff.mp (by
          have hp := List.count_pos_iff.mpr (List.getElem_mem (l := c) (n := j1.val) (by clear * - j1 hcl; omega))
          split_ifs at hcnt <;> (clear * - hcnt hp; omega))
        exact ⟨_, hin, hj1_c⟩
    rcases hcn_mem_le with ⟨z, hzin, hz_le⟩
    rcases List.getElem_of_mem hzin with ⟨i, hi, rfl⟩
    have hle := s5h_getElem_deg_le_of_le (hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega)
    clear * - hle hz_le; omega
  have hhub := (s5_fam3_O1_step_hub_cO b c cn hM4 hbl hcl hb3 hc3 hover hub_cO jb
    (by clear * - hjb_rng hyx hyc3; omega) hjb_rng.2 hc0_gt hcm_cl hcn_ms).2
  refine ⟨bn, cn, sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2), max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1),
    hbnl, hcnl, by clear * - hDm1; omega, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3,
    by clear * - hbn0_le hbbox hbn_last hcn_last; omega, hbn_op1, hcn_ops,
    fun it hit hO => by rcases hcn_mem it hit with rfl | hin; dsimp only [c0, b0, xb, yc] at *; clear * - hc0_gt hjb_rng hyx hyc3; omega; exact hc_O4 it hin hO,
    hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hhub,
    by clear * - hyc'_le_xb hbn_last; omega, by clear * - hbn_last hyx hyc3; omega, ?_⟩
  by_cases hcn_box : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤
      (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg
  · exact Or.inl hcn_box
  · right
    refine ⟨fun it hit hdeg => by by_contra hne; have h := hcn_gap it hit hne; rw [hdeg] at h; clear * - h hcn_box; omega, fun _ hover' => ?_⟩
    have hbn_idx := s5_fam3_getElem_deg_eq bn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hbnl; omega) (by clear * - hM4 hbnl; omega) (by clear * - hM4; omega)
    have hcn_idx := s5_fam3_getElem_deg_eq cn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hcnl; omega) (by clear * - hM4 hcnl; omega) (by clear * - hM4; omega)
    have hTdrop := s5_fam3_O1_T_drop b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex hb3 hc3 hbn3 hcn3
      jb hjb_pos (by clear * - hjb_rng hyx; omega) hc0_gt hbn_ms hcn_ms hs1 hs2 hs1n hs2n (le_of_lt hover')
    have hdrop_ex := s5_fam3_O1_hex_drop_ms c cn hM4 hcl hcnl _ b0 (b[jb.val]'(by clear * - jb hbl; omega)).deg rfl hcn_ms (by clear * - hjb_rng hyx; omega)
    have hex_bn0 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - b0)) ≤
        ∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[0]'(by clear * - hM4 hbnl; omega)).deg) :=
      Finset.sum_le_sum (fun i _ => by clear * - hbn0_le; omega)
    have h0 : (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max xb yc) = 0 := by
      split_ifs; rfl; clear * - hjb_c; omega
    by_cases hlt' : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg < (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg
    · right; left; refine ⟨by rw [hbn_idx, hcn_idx]; exact hlt', ?_⟩
      dsimp only [xb, yc, b0] at hdrop_ex hex_c h0 hex_bn0 ⊢
      rw [h0, add_zero] at hTdrop; clear * - hTdrop hdrop_ex hex_c hex_bn0; omega
    · right; right; left; rw [hbn_idx, hcn_idx]; clear * - hlt' hyc'_le_xb hbn_last hyx hyc3; omega


private lemma s5_fam3_O1_step_m2 {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbbox : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O4 : ∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg)
    (hcm_cl_all : ∀ it ∈ c, it.deg = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg → it.ops = [])
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hxb4 : 4 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hxy_eq : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) :
    ∃ (bn cn : List S5Item) (sr' Dm' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧ List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤
        (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 4 ≤ it.deg) ∧
      (∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
        (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∧
      (∀ it ∈ cn, it.ops ≠ [] →
        ((cn)[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (3 ≤ Dm' → (2 * Dm' ≤ b₁ + 1 ∨ Dm' = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm' - 2 ≤ w.dF) ∧
      (3 ≤ Dm' → ∃ y ∈ cn, Dm' ≤ s5ItemO y) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsU1 cn + (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ ∧
      (sr' ≤ s5DcapAll bn cn ∨ M - 1 = 3 ∨
        ((∀ it ∈ cn, it.deg = ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg → it.ops = []) ∧
         (∀ (hM5 : 4 ≤ M - 1), s5DcapAll bn cn < sr' → s5Fam3O1Mode bn cn sr' hM5 hbnl hcnl))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let c0 := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  have hxb3 : 3 ≤ xb := hb3 _ (List.getElem_mem _)
  have hyc3 : 3 ≤ yc := hc3 _ (List.getElem_mem _)
  have hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ b0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega),
           s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)⟩
  have hc_rng_lo : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ c0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcl hM4; omega) hi (by clear * - hM4 hcl; omega),
           s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcl; omega)⟩
  have hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hcm_cl_all _ (List.getElem_mem _) rfl
  rcases s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have h := hb3 it hit; clear * - h; omega)
      (fun it hit => by have h := hc3 it hit; clear * - h; omega) (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
      hs1 hs2 with ⟨hAsum, _, _, _⟩
  have hex_box_gt : sr - s5DcapAll b c < ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc)) := by
    by_contra hle
    have hd := s5_fam3_cap_dichotomy_c (xb := xb) (yc := yc) b c hM4 hbl hcl hblex hclex hxb3 hyc3 (by clear * - hxy_eq; omega)
      (fun it hit => ⟨(hb_rng it hit).1, by have h := (hb_rng it hit).2; clear * - h hbbox; omega⟩)
      (fun it hit => (hc_rng_lo it hit).1) hs1 hs2 hub_b (by clear * - hub_cO; omega) hover (by clear * - hle; omega)
    rcases hd with ⟨h3, _⟩ | ⟨hlt, _⟩
    · clear * - h3 hxb4 hxy_eq; omega
    · clear * - hlt hxb4 hxy_eq; omega
  have hc0_gt_box : xb + yc < c0 := by
    by_contra hle
    have h0 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (xb + yc))) = 0 :=
      Finset.sum_eq_zero (fun i _ => by have h := (hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - h hle; omega)
    rw [h0] at hex_box_gt; clear * - hex_box_gt hover; omega
  have hc0_gt : b0 < c0 := by clear * - hc0_gt_box hbbox; omega
  have hptA : ∀ i : Fin M,
      (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
      (if xb < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ xb + 1 then (3 : ℤ) else 0) := fun i => by
    have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
    have hci := hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
    clear * - hbi hci hbbox hxb4 hxy_eq; split_ifs <;> omega
  have h2cnt : 2 ≤ (Finset.univ.filter (fun i : Fin M => xb < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ xb + 1)).card := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
    rw [hAsum] at hs
    have hcard : (∑ i : Fin M, if xb < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ xb + 1 then (3 : ℤ) else 0) =
        3 * ((Finset.univ.filter (fun i : Fin M => xb < (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ xb + 1)).card : ℤ) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; clear * -; split_ifs <;> omega
    rw [hcard] at hs; clear * - hs hub_cO hover; omega
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) h2cnt) with ⟨j1, hj1, j2, hj2, hne12⟩
  rcases (Finset.mem_filter.mp hj1).2 with ⟨hj1b, hj1c⟩
  rcases (Finset.mem_filter.mp hj2).2 with ⟨hj2b, hj2c⟩
  let jb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j1 else j2
  let kb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j2 else j1
  have hkb_ne : kb ≠ jb := by dsimp only [jb, kb]; split_ifs; exact hne12.symm; exact hne12
  have hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
    dsimp only [jb, kb]; split_ifs with h; exact h; clear * - h; omega
  have hjb_bc : xb < (b[jb.val]'(by clear * - jb hbl; omega)).deg ∧ ((c)[jb.val]'(by clear * - jb hcl; omega)).deg ≤ xb + 1 := by
    dsimp only [jb]; split_ifs; exact ⟨hj1b, hj1c⟩; exact ⟨hj2b, hj2c⟩
  have hjb_le_b0 : (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ b0 := (hb_rng _ (List.getElem_mem _)).2
  rcases s5_fam3_clean_cm_step b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3
      (by clear * - hjb_bc hjb_le_b0 hxb4; omega) (by clear * - hc0_gt hjb_bc hjb_le_b0 hxb4; omega)
      hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) hover
      jb kb hkb_ne hjb_df hcm_cl (by rw [← hxy_eq]; exact hjb_bc.1)
      (by dsimp only [yc, c0, b0] at *; clear * - hc0_gt hjb_le_b0 hjb_bc hxy_eq; omega) (by clear * - hjb_le_b0 hbbox; omega) with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, _, hcn_mem, _, hbn_ms, hcn_ms,
     hbn3, hcn3, hbn_op1, hcn_ops, hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n,
     hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, _, _, hbn_last, hcn_last, hbn0_le⟩
  have hxb_eq : (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg = xb := by
    have hne_it : b[M - 1]'(by clear * - hM4 hbl; omega) ≠ b[jb.val]'(by clear * - jb hbl; omega) := fun h => by
      have hd := congrArg S5Item.deg h; dsimp only [xb] at *; clear * - hd hjb_bc; omega
    have hin : b[M - 1]'(by clear * - hM4 hbl; omega) ∈ bn := by
      have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[M - 1]'(by clear * - hM4 hbl; omega))) hbn_ms
      simp only [Multiset.count_cons_of_ne hne_it, Multiset.coe_count] at hcnt
      exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
    rcases List.getElem_of_mem hin with ⟨i, hi, hi_eq⟩
    have hle := s5h_getElem_deg_le_of_le (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hbnl hM4; omega) hi (by clear * - hM4 hbnl; omega)
    rw [hi_eq] at hle; exact le_antisymm hle hbn_last
  have hyc'_le : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ≤ xb + 1 := by
    have h2le : 2 ≤ (c.filter (fun z => decide (z.deg ≤ xb + 1))).length := by
      rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg ≤ xb + 1)]
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ xb + 1 then (1 : ℕ) else 0)
        (Finset.subset_univ ({j1, j2} : Finset (Fin M)))
      rw [Finset.sum_pair hne12] at hsub; simp only [hj1c, hj2c, ↓reduceIte] at hsub; exact hsub
    have hcn_1 : 1 ≤ (cn.filter (fun z => decide (z.deg ≤ xb + 1))).length := by
      have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ xb + 1 := by dsimp only [xb]; clear * - hxy_eq; omega
      have h2 : ¬ (((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ xb + 1) := by dsimp only [xb, yc, c0] at hc0_gt_box ⊢; clear * - hc0_gt_box hxb4 hxy_eq; omega
      have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg ≤ xb + 1)).card) hcn_ms
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
        if_pos h1, if_neg h2, Multiset.card_singleton, Multiset.card_zero] at h
      split_ifs at h <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h h2le; omega)
    have hne_nil : cn.filter (fun z => decide (z.deg ≤ xb + 1)) ≠ [] := fun h => by simp [h] at hcn_1
    rcases List.exists_mem_of_ne_nil _ hne_nil with ⟨z, hz⟩
    rcases List.mem_filter.mp hz with ⟨hzin, hzle⟩; simp only [decide_eq_true_eq] at hzle
    rcases List.getElem_of_mem hzin with ⟨i, hi, rfl⟩
    have hle := s5h_getElem_deg_le_of_le (hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega)
    clear * - hle hzle; omega
  have hhub := (s5_fam3_O1_step_hub_cO b c cn hM4 hbl hcl hb3 hc3 hover hub_cO jb
    (by clear * - hjb_bc hxb4; omega) hjb_le_b0 hc0_gt hcm_cl hcn_ms).2
  refine ⟨bn, cn, sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2), max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1),
    hbnl, hcnl, by clear * - hDm1; omega, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3,
    by clear * - hbn0_le hbbox hbn_last hcn_last; omega, hbn_op1, hcn_ops,
    fun it hit hO => by rcases hcn_mem it hit with rfl | hin; dsimp only [c0, yc] at *; clear * - hc0_gt hjb_le_b0 hjb_bc hxb4 hxy_eq; omega; exact hc_O4 it hin hO,
    hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hhub, ?_⟩
  by_cases hstop' : sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2) ≤ s5DcapAll bn cn
  · exact Or.inl hstop'
  · by_cases hM3' : M - 1 = 3
    · exact Or.inr (Or.inl hM3')
    · right; right
      have hM5 : 4 ≤ M - 1 := by clear * - hM4 hM3'; omega
      have hover' : s5DcapAll bn cn < sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2) := by clear * - hstop'; omega
      have hbn_pw := hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcn_pw := hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hbn_rng' : ∀ it ∈ bn, xb ≤ it.deg ∧ it.deg ≤ 2 * xb := fun it hit => by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        exact ⟨by have h := s5h_getElem_deg_le_of_le hbn_pw (i := i) (j := M - 2) (by clear * - hi hbnl hM4; omega) hi (by clear * - hM4 hbnl; omega); rw [hxb_eq] at h; exact h,
          by have h := s5h_getElem_deg_le_zero hbn_pw hi (by clear * - hM4 hbnl; omega); clear * - h hbn0_le hbbox hxy_eq; omega⟩
      have hex_next_gt : (sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) - s5DcapAll bn cn <
          ∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg -
            ((bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg)) := by
        by_cases heq' : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = xb
        · by_contra hle_ex
          have hd := s5_fam3_cap_dichotomy_c (xb := xb) (yc := xb) bn cn hM5 hbnl hcnl hbnlex hcnlex
            (by clear * - hxb4; omega) (by clear * - hxb4; omega) le_rfl
            (fun it hit => by have h := hbn_rng' it hit; clear * - h; omega)
            (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; have h := s5h_getElem_deg_le_of_le hcn_pw (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega); rw [heq'] at h; exact h)
            hs1n hs2n hub_bn (by clear * - hhub; omega) hover'
            (by rw [hxb_eq, heq'] at hle_ex; clear * - hle_ex; omega)
          rcases hd with ⟨h3, _⟩ | ⟨hlt, _⟩
          · clear * - h3 hxb4; omega
          · clear * - hlt hxb4; omega
        · have hyc'_eq : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = xb + 1 := by clear * - hyc'_le hcn_last hxy_eq heq'; omega
          have hgt := s5_fam3_O1_mode2_step1_gt bn cn hM5 hxb4 hbnl hcnl hbnlex hcnlex hbn_rng'
            (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; have h := s5h_getElem_deg_le_of_le hcn_pw (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega); rw [hyc'_eq] at h; exact h)
            hs1n hs2n hsrcn hsrbn hover'
          rw [hxb_eq, hyc'_eq]; have h2x : xb + (xb + 1) = 2 * xb + 1 := by clear * -; omega
          rw [h2x]; exact hgt
      have hcn0_gt_box' : (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg <
          (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        by_contra hle
        have h0 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg -
            ((bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg))) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have h := s5h_getElem_deg_le_zero hcn_pw (i := i.val) (by clear * - i hcnl; omega) (by clear * - hM4 hcnl; omega)
            clear * - h hle; omega)
        rw [h0] at hex_next_gt; clear * - hex_next_gt hover'; omega
      refine ⟨fun it hit hdeg => by by_contra hne; have h := hcn_gap it hit hne; rw [hdeg] at h; clear * - h hcn0_gt_box'; omega, fun _ _ => ?_⟩
      have hbn_idx := s5_fam3_getElem_deg_eq bn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hbnl; omega) (by clear * - hM4 hbnl; omega) (by clear * - hM4; omega)
      have hcn_idx := s5_fam3_getElem_deg_eq cn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hcnl; omega) (by clear * - hM4 hcnl; omega) (by clear * - hM4; omega)
      by_cases heq' : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = xb
      · right; right; left; rw [hbn_idx, hcn_idx, hxb_eq, heq']; exact ⟨hxb4, rfl⟩
      · left; refine ⟨by rw [hbn_idx, hcn_idx]; clear * - hxb_eq hcn_last hxy_eq heq'; omega, ?_⟩
        have hle_sum : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg -
            ((bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg))) ≤
            ∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[0]'(by clear * - hM4 hbnl; omega)).deg) :=
          Finset.sum_le_sum (fun i _ => by clear * - hbn0_le hbbox hbn_last hcn_last; omega)
        clear * - hex_next_gt hle_sum; omega


private lemma s5_fam3_O1_step_m3 {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbbox : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O4 : ∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg)
    (hcm_cl_all : ∀ it ∈ c, it.deg = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg → it.ops = [])
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hxb3' : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3)
    (hyc3' : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3)
    (hex7 : 2 * (sr - s5DcapAll b c) ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 7)) :
    ∃ (bn cn : List S5Item) (sr' Dm' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧ List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤
        (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 4 ≤ it.deg) ∧
      (∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
        (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∧
      (∀ it ∈ cn, it.ops ≠ [] →
        ((cn)[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (3 ≤ Dm' → (2 * Dm' ≤ b₁ + 1 ∨ Dm' = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm' - 2 ≤ w.dF) ∧
      (3 ≤ Dm' → ∃ y ∈ cn, Dm' ≤ s5ItemO y) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsU1 cn + (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ ∧
      (sr' ≤ s5DcapAll bn cn ∨ M - 1 = 3 ∨
        ((∀ it ∈ cn, it.deg = ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg → it.ops = []) ∧
         (∀ (hM5 : 4 ≤ M - 1), s5DcapAll bn cn < sr' → s5Fam3O1Mode bn cn sr' hM5 hbnl hcnl))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let c0 := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  have hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ b0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega),
           s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)⟩
  have hc_rng_lo : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ c0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcl hM4; omega) hi (by clear * - hM4 hcl; omega),
           s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcl; omega)⟩
  have hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hcm_cl_all _ (List.getElem_mem _) rfl
  rcases s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have h := hb3 it hit; clear * - h; omega)
      (fun it hit => by have h := hc3 it hit; clear * - h; omega) (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
      hs1 hs2 with ⟨hAsum, _, _, _⟩
  have hc0_8 : 8 ≤ c0 := by
    by_contra hlt
    have h0 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 7)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by have h := (hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - h hlt; omega)
    rw [h0] at hex7; clear * - hex7 hover; omega
  have hb0_6 : b0 ≤ 6 := by clear * - hbbox hxb3' hyc3'; omega
  have hc0_gt : b0 < c0 := by clear * - hc0_8 hb0_6; omega
  let P3 : Fin M → Prop := fun i =>
    (4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3) ∨
    ((b[i.val]'(by clear * - i hbl; omega)).deg = 6 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4)
  have hptA : ∀ i : Fin M,
      (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
        2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2) ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
      (if P3 i then (3 : ℤ) else 0) := fun i => by
    have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
    have hci := hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
    dsimp only [P3]; clear * - hbi hci hb0_6 hxb3' hyc3'; split_ifs <;> omega
  have h2cnt : 2 ≤ (Finset.univ.filter P3).card := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
    rw [hAsum] at hs
    have hcard : (∑ i : Fin M, if P3 i then (3 : ℤ) else 0) = 3 * ((Finset.univ.filter P3).card : ℤ) := by
      rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; clear * -; split_ifs <;> omega
    rw [hcard] at hs; clear * - hs hub_cO hover; omega
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) h2cnt) with ⟨j1, hj1, j2, hj2, hne12⟩
  have hj1P : P3 j1 := (Finset.mem_filter.mp hj1).2
  have hj2P : P3 j2 := (Finset.mem_filter.mp hj2).2
  let jb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j1 else j2
  let kb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j2 else j1
  have hkb_ne : kb ≠ jb := by dsimp only [jb, kb]; split_ifs; exact hne12.symm; exact hne12
  have hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
    dsimp only [jb, kb]; split_ifs with h; exact h; clear * - h; omega
  have hjbP : P3 jb := by dsimp only [jb]; split_ifs; exact hj1P; exact hj2P
  have hjb_rng := hb_rng _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
  have hjb_ge4 : 4 ≤ (b[jb.val]'(by clear * - jb hbl; omega)).deg := by
    dsimp only [P3] at hjbP; rcases hjbP with ⟨h, _⟩ | ⟨h, _⟩ <;> (clear * - h; omega)
  have hjb_pos : 1 ≤ jb.val := by
    by_contra h0; have heq : jb.val = 0 := by clear * - h0; omega
    dsimp only [P3] at hjbP; simp only [heq] at hjbP
    rcases hjbP with ⟨_, h⟩ | ⟨_, h⟩ <;> (dsimp only [c0] at hc0_8; clear * - h hc0_8; omega)
  rcases s5_fam3_clean_cm_step b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3
      (by clear * - hjb_ge4 hjb_rng; omega) (by clear * - hc0_8; omega)
      hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) hover
      jb kb hkb_ne hjb_df hcm_cl (by clear * - hjb_ge4 hyc3'; omega)
      (by dsimp only [yc, c0] at hc0_8 ⊢; clear * - hc0_8 hjb_rng hb0_6 hyc3'; omega)
      (by clear * - hjb_rng hbbox; omega) with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, _, hcn_mem, _, hbn_ms, hcn_ms,
     hbn3, hcn3, hbn_op1, hcn_ops, hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n,
     hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, _, _, hbn_last, hcn_last, hbn0_le⟩
  have hxb_eq : (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg = 3 := by
    have hne_it : b[M - 1]'(by clear * - hM4 hbl; omega) ≠ b[jb.val]'(by clear * - jb hbl; omega) := fun h => by
      have hd := congrArg S5Item.deg h; clear * - hd hjb_ge4 hxb3'; omega
    have hin : b[M - 1]'(by clear * - hM4 hbl; omega) ∈ bn := by
      have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[M - 1]'(by clear * - hM4 hbl; omega))) hbn_ms
      simp only [Multiset.count_cons_of_ne hne_it, Multiset.coe_count] at hcnt
      exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
    rcases List.getElem_of_mem hin with ⟨i, hi, hi_eq⟩
    have hle := s5h_getElem_deg_le_of_le (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hbnl hM4; omega) hi (by clear * - hM4 hbnl; omega)
    rw [hi_eq] at hle; clear * - hle hbn_last hxb3'; omega
  have hyc'_le4 : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ≤ 4 := by
    have h2le : 2 ≤ (c.filter (fun z => decide (z.deg ≤ 4))).length := by
      rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg ≤ 4)]
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ 4 then (1 : ℕ) else 0)
        (Finset.subset_univ ({j1, j2} : Finset (Fin M)))
      rw [Finset.sum_pair hne12] at hsub
      have h1c : ((c)[j1.val]'(by clear * - j1 hcl; omega)).deg ≤ 4 := by dsimp only [P3] at hj1P; rcases hj1P with ⟨_, h⟩ | ⟨_, h⟩ <;> (clear * - h; omega)
      have h2c : ((c)[j2.val]'(by clear * - j2 hcl; omega)).deg ≤ 4 := by dsimp only [P3] at hj2P; rcases hj2P with ⟨_, h⟩ | ⟨_, h⟩ <;> (clear * - h; omega)
      simp only [h1c, h2c, ↓reduceIte] at hsub; exact hsub
    have hcn_1 : 1 ≤ (cn.filter (fun z => decide (z.deg ≤ 4))).length := by
      have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ 4 := by clear * - hyc3'; omega
      have h2 : ¬ (((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 4) := by dsimp only [c0] at hc0_8; clear * - hc0_8; omega
      have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg ≤ 4)).card) hcn_ms
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
        if_pos h1, if_neg h2, Multiset.card_singleton, Multiset.card_zero] at h
      split_ifs at h <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h h2le; omega)
    have hne_nil : cn.filter (fun z => decide (z.deg ≤ 4)) ≠ [] := fun h => by simp [h] at hcn_1
    rcases List.exists_mem_of_ne_nil _ hne_nil with ⟨z, hz⟩
    rcases List.mem_filter.mp hz with ⟨hzin, hzle⟩; simp only [decide_eq_true_eq] at hzle
    rcases List.getElem_of_mem hzin with ⟨i, hi, rfl⟩
    have hle := s5h_getElem_deg_le_of_le (hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega)
    clear * - hle hzle; omega
  have hhub := (s5_fam3_O1_step_hub_cO b c cn hM4 hbl hcl hb3 hc3 hover hub_cO jb hjb_ge4 hjb_rng.2 hc0_gt hcm_cl hcn_ms).2
  refine ⟨bn, cn, sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2), max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1),
    hbnl, hcnl, by clear * - hDm1; omega, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3,
    by clear * - hbn0_le hbbox hbn_last hcn_last; omega, hbn_op1, hcn_ops,
    fun it hit hO => by rcases hcn_mem it hit with rfl | hin; dsimp only [c0, yc] at *; clear * - hc0_8 hjb_rng hb0_6 hyc3'; omega; exact hc_O4 it hin hO,
    hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hhub, ?_⟩
  by_cases hstop' : sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2) ≤ s5DcapAll bn cn
  · exact Or.inl hstop'
  · by_cases hM3' : M - 1 = 3
    · exact Or.inr (Or.inl hM3')
    · right; right
      have hover' : s5DcapAll bn cn < sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2) := by clear * - hstop'; omega
      have hTdrop := s5_fam3_O1_T_drop b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex hb3 hc3 hbn3 hcn3
        jb hjb_pos (by clear * - hjb_ge4 hyc3'; omega) hc0_gt hbn_ms hcn_ms hs1 hs2 hs1n hs2n (le_of_lt hover')
      have hdrop7 := s5_fam3_O1_hex_drop_ms c cn hM4 hcl hcnl _ 7 (b[jb.val]'(by clear * - jb hbl; omega)).deg rfl hcn_ms (by clear * - hyc3'; omega)
      have hex7_next : 2 * ((sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) - s5DcapAll bn cn) ≤
          ∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 7) := by
        dsimp only [P3] at hjbP; dsimp only [b0, c0] at hc0_8 hb0_6 hjb_rng
        rcases hjbP with ⟨h4, h3⟩ | ⟨h6, h4⟩
        · have h0 : (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) = 0 := by
            split_ifs; rfl; clear * - h3 hyc3'; omega
          rw [h0, add_zero] at hTdrop; clear * - hTdrop hdrop7 hex7 h4 hxb3' hyc3' hb0_6 hc0_8 hjb_rng; omega
        · have hle1 : (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) ≤ 1 := by
            clear * - h4 hxb3' hyc3'; split_ifs <;> omega
          clear * - hTdrop hdrop7 hex7 h6 hle1 hxb3' hyc3' hb0_6 hc0_8 hjb_rng; omega
      have hcn0_8 : 8 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        by_contra hlt
        have h0 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 7)) = 0 :=
          Finset.sum_eq_zero (fun i _ => by
            have h := s5h_getElem_deg_le_zero (hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i.val) (by clear * - i hcnl; omega) (by clear * - hM4 hcnl; omega)
            clear * - h hlt; omega)
        rw [h0] at hex7_next; clear * - hex7_next hover'; omega
      refine ⟨fun it hit hdeg => by by_contra hne; have h := hcn_gap it hit hne; rw [hdeg] at h; clear * - h hcn0_8 hxb_eq hyc'_le4; omega, fun _ _ => ?_⟩
      have hbn_idx := s5_fam3_getElem_deg_eq bn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hbnl; omega) (by clear * - hM4 hbnl; omega) (by clear * - hM4; omega)
      have hcn_idx := s5_fam3_getElem_deg_eq cn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hcnl; omega) (by clear * - hM4 hcnl; omega) (by clear * - hM4; omega)
      by_cases h3' : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = 3
      · right; right; right; left; rw [hbn_idx, hcn_idx]; exact ⟨hxb_eq, h3', hex7_next⟩
      · left; refine ⟨by rw [hbn_idx, hcn_idx]; clear * - hxb_eq hcn_last hyc3' h3'; omega, ?_⟩
        have hle : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 7)) ≤
            ∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - (bn[0]'(by clear * - hM4 hbnl; omega)).deg) :=
          Finset.sum_le_sum (fun i _ => by clear * - hbn0_le hb0_6; omega)
        clear * - hex7_next hle; omega


private lemma s5_fam3_O1_step_m4 {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hbbox : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤
      (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hc_O4 : ∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg)
    (hcm_cl_all : ∀ it ∈ c, it.deg = ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg → it.ops = [])
    (hb_gap : ∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM4 hbl; omega)).dF < it.dF →
      (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg)
    (hc_gap : ∀ it ∈ c, it.ops ≠ [] →
      ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg)
    (hDm_inv : 3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF)
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hxb3' : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3)
    (hyc3' : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3)
    (hex6 : sr - s5DcapAll b c ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6))
    (hov_ge : (sr - s5DcapAll b c) + 1 + (c.filter (fun z => decide (4 ≤ z.deg))).length ≤
      (b.filter (fun z => decide (4 ≤ z.deg))).length) :
    ∃ (bn cn : List S5Item) (sr' Dm' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧ List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤
        (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 4 ≤ it.deg) ∧
      (∀ it ∈ cn, it.deg = ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg → it.ops = []) ∧
      (∀ it ∈ bn, 3 ≤ it.deg → (bn[0]'(by clear * - hM4 hbnl; omega)).dF < it.dF →
        (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg) ∧
      (∀ it ∈ cn, it.ops ≠ [] →
        ((cn)[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) ∧
      (3 ≤ Dm' → (2 * Dm' ≤ b₁ + 1 ∨ Dm' = 3) ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm' - 2 ≤ w.dF) ∧
      (3 ≤ Dm' → ∃ y ∈ cn, Dm' ≤ s5ItemO y) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsU1 cn + (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ ∧
      (∀ (hM5 : 4 ≤ M - 1), s5DcapAll bn cn < sr' → s5Fam3O1Mode bn cn sr' hM5 hbnl hcnl) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  let xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let b0 := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let c0 := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  have hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ b0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbl hM4; omega) hi (by clear * - hM4 hbl; omega),
           s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbl; omega)⟩
  have hc_rng_lo : ∀ it ∈ c, yc ≤ it.deg ∧ it.deg ≤ c0 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact ⟨s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcl hM4; omega) hi (by clear * - hM4 hcl; omega),
           s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcl; omega)⟩
  have hcm_cl : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hcm_cl_all _ (List.getElem_mem _) rfl
  have hc0_7 : 7 ≤ c0 := by
    by_contra hlt
    have h0 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6)) = 0 :=
      Finset.sum_eq_zero (fun i _ => by have h := (hc_rng_lo _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - h hlt; omega)
    rw [h0] at hex6; clear * - hex6 hover; omega
  have hb0_6 : b0 ≤ 6 := by clear * - hbbox hxb3' hyc3'; omega
  have hc0_gt : b0 < c0 := by clear * - hc0_7 hb0_6; omega
  have h2cnt : 2 ≤ (Finset.univ.filter (fun i : Fin M => 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3)).card := by
    have hpt : ∀ i : Fin M, (if 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg then (1 : ℕ) else 0) ≤
        (if 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then (1 : ℕ) else 0) +
        (if 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) := fun i => by
      have hci := hc3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
      clear * - hci; split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, ← s5_fam3_filter_len_eq_sum b hbl (fun z => 4 ≤ z.deg),
      ← s5_fam3_filter_len_eq_sum c hcl (fun z => 4 ≤ z.deg), ← Finset.card_filter] at hs
    clear * - hs hov_ge hover; omega
  rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by decide) h2cnt) with ⟨j1, hj1, j2, hj2, hne12⟩
  rcases (Finset.mem_filter.mp hj1).2 with ⟨hj1b, hj1c⟩
  rcases (Finset.mem_filter.mp hj2).2 with ⟨hj2b, hj2c⟩
  let jb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j1 else j2
  let kb := if (b[j1.val]'(by clear * - j1 hbl; omega)).dF ≤ (b[j2.val]'(by clear * - j2 hbl; omega)).dF then j2 else j1
  have hkb_ne : kb ≠ jb := by dsimp only [jb, kb]; split_ifs; exact hne12.symm; exact hne12
  have hjb_df : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
    dsimp only [jb, kb]; split_ifs with h; exact h; clear * - h; omega
  have hjb_bc : 4 ≤ (b[jb.val]'(by clear * - jb hbl; omega)).deg ∧ ((c)[jb.val]'(by clear * - jb hcl; omega)).deg = 3 := by
    dsimp only [jb]; split_ifs; exact ⟨hj1b, hj1c⟩; exact ⟨hj2b, hj2c⟩
  have hjb_rng := hb_rng _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
  have hjb_pos : 1 ≤ jb.val := by
    by_contra h0; have heq : jb.val = 0 := by clear * - h0; omega
    have h1 := hjb_bc.2; simp only [heq] at h1; dsimp only [c0] at hc0_7; clear * - h1 hc0_7; omega
  rcases s5_fam3_clean_cm_step b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3
      (by clear * - hjb_bc hjb_rng; omega) (by clear * - hc0_7; omega)
      hb_op1 hc_ops hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b (by clear * - hub_cO; omega) hover
      jb kb hkb_ne hjb_df hcm_cl (by clear * - hjb_bc hyc3'; omega)
      (by dsimp only [yc, c0] at hc0_7 ⊢; clear * - hc0_7 hjb_rng hb0_6 hyc3'; omega)
      (by clear * - hjb_rng hbbox; omega) with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, _, hcn_mem, _, hbn_ms, hcn_ms,
     hbn3, hcn3, hbn_op1, hcn_ops, hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n,
     hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, _, _, hbn_last, hcn_last, hbn0_le⟩
  have hxb_eq : (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg = 3 := by
    have hne_it : b[M - 1]'(by clear * - hM4 hbl; omega) ≠ b[jb.val]'(by clear * - jb hbl; omega) := fun h => by
      have hd := congrArg S5Item.deg h; clear * - hd hjb_bc hxb3'; omega
    have hin : b[M - 1]'(by clear * - hM4 hbl; omega) ∈ bn := by
      have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[M - 1]'(by clear * - hM4 hbl; omega))) hbn_ms
      simp only [Multiset.count_cons_of_ne hne_it, Multiset.coe_count] at hcnt
      exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
    rcases List.getElem_of_mem hin with ⟨i, hi, hi_eq⟩
    have hle := s5h_getElem_deg_le_of_le (hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hbnl hM4; omega) hi (by clear * - hM4 hbnl; omega)
    rw [hi_eq] at hle; clear * - hle hbn_last hxb3'; omega
  have hyc_eq : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = 3 := by
    have h2c : 2 ≤ (c.filter (fun z => decide (z.deg = 3))).length := by
      rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]
      have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0)
        (Finset.subset_univ ({j1, j2} : Finset (Fin M)))
      rw [Finset.sum_pair hne12] at hsub; simp only [hj1c, hj2c, ↓reduceIte] at hsub; exact hsub
    have hcn_1 : 1 ≤ (cn.filter (fun z => decide (z.deg = 3))).length := by
      have hne1 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≠ 3 := by dsimp only [c0] at hc0_7; clear * - hc0_7; omega
      have hne2 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) ≠ 3 := by
        dsimp only [c0, b0] at hc0_7 hb0_6 hjb_rng; clear * - hc0_7 hjb_rng hb0_6 hyc3'; omega
      have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 3)).card) hcn_ms
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
        if_pos hyc3', if_neg hne1, if_neg hne2, Multiset.card_singleton, Multiset.card_zero] at h
      clear * - h h2c; omega
    have hne_nil : cn.filter (fun z => decide (z.deg = 3)) ≠ [] := fun h => by simp [h] at hcn_1
    rcases List.exists_mem_of_ne_nil _ hne_nil with ⟨z, hz⟩
    rcases List.mem_filter.mp hz with ⟨hzin, hz3⟩; simp only [decide_eq_true_eq] at hz3
    rcases List.getElem_of_mem hzin with ⟨i, hi, rfl⟩
    have hle := s5h_getElem_deg_le_of_le (hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))) (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega)
    rw [hz3] at hle; clear * - hle hcn_last hyc3'; omega
  have hhub := (s5_fam3_O1_step_hub_cO b c cn hM4 hbl hcl hb3 hc3 hover hub_cO jb hjb_bc.1 hjb_rng.2 hc0_gt hcm_cl hcn_ms).2
  have hdrop6 := s5_fam3_O1_hex_drop_ms c cn hM4 hcl hcnl _ 6 (b[jb.val]'(by clear * - jb hbl; omega)).deg rfl hcn_ms (by clear * - hyc3'; omega)
  have hbn4_cnt : (bn.filter (fun z => decide (4 ≤ z.deg))).length + 1 = (b.filter (fun z => decide (4 ≤ z.deg))).length := by
    have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 4 ≤ z.deg)).card) hbn_ms
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      if_pos hjb_bc.1, Multiset.card_singleton] at h
    clear * - h; omega
  have hcn4_cnt : (cn.filter (fun z => decide (4 ≤ z.deg))).length = (c.filter (fun z => decide (4 ≤ z.deg))).length := by
    have h1 : ¬ (4 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) := by clear * - hyc3'; omega
    have h2 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by dsimp only [c0] at hc0_7; clear * - hc0_7; omega
    have h3 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg) := by
      dsimp only [c0, b0] at hc0_7 hb0_6 hjb_rng; clear * - hc0_7 hjb_rng hb0_6 hyc3'; omega
    have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 4 ≤ z.deg)).card) hcn_ms
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      if_neg h1, if_pos h2, if_pos h3, Multiset.card_singleton, Multiset.card_zero] at h
    clear * - h; omega
  refine ⟨bn, cn, sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2), max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1),
    hbnl, hcnl, by clear * - hDm1; omega, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3,
    by clear * - hbn0_le hbbox hbn_last hcn_last; omega, hbn_op1, hcn_ops,
    fun it hit hO => by rcases hcn_mem it hit with rfl | hin; dsimp only [c0, yc] at *; clear * - hc0_7 hjb_rng hb0_6 hyc3'; omega; exact hc_O4 it hin hO,
    fun it hit hdeg => by
      rw [hyc_eq] at hdeg
      rcases hcn_mem it hit with rfl | hin
      · exfalso; dsimp only [c0, yc] at *; clear * - hdeg hc0_7 hjb_rng hb0_6 hyc3'; omega
      · exact hcm_cl_all it hin (by rw [hyc3']; exact hdeg),
    hbn_gap, hcn_gap, hDm1_inv, hDm1_O, hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hhub,
    fun _ hover' => Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
  have hbn_idx := s5_fam3_getElem_deg_eq bn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hbnl; omega) (by clear * - hM4 hbnl; omega) (by clear * - hM4; omega)
  have hcn_idx := s5_fam3_getElem_deg_eq cn (i := M - 1 - 1) (j := M - 2) (by clear * - hM4 hcnl; omega) (by clear * - hM4 hcnl; omega) (by clear * - hM4; omega)
  have hTdrop := s5_fam3_O1_T_drop b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex hb3 hc3 hbn3 hcn3
    jb hjb_pos (by clear * - hjb_bc hyc3'; omega) hc0_gt hbn_ms hcn_ms hs1 hs2 hs1n hs2n (le_of_lt hover')
  have h0 : (if jb.val = M - 1 then 0 else ((c)[jb.val]'(by clear * - jb hcl; omega)).deg - max xb yc) = 0 := by
    split_ifs; rfl; rw [hjb_bc.2]; clear * - hxb3' hyc3'; omega
  dsimp only [xb, yc, b0, c0] at hdrop6 hex6 h0 hb0_6 hc0_7
  rw [h0, add_zero] at hTdrop
  exact ⟨by rw [hbn_idx]; exact hxb_eq, by rw [hcn_idx]; exact hyc_eq,
    by clear * - hTdrop hdrop6 hex6 hb0_6 hc0_7 hyc3'; omega,
    by clear * - hTdrop hov_ge hbn4_cnt hcn4_cnt hjb_bc hb0_6 hc0_7 hyc3'; omega⟩


private lemma s5_F3A_ge5_fam3_O1_loop :
    ∀ (k : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item),
      M ≤ k → (hM3 : 3 ≤ M) → 4 ≤ b₁ → 4 ≤ c₁ → 1 ≤ Dm →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 3 ≤ it.deg) → (∀ it ∈ c, 3 ≤ it.deg) →
      (b[0]'(by clear * - hM3 hbl; omega)).deg ≤
        (b[M - 1]'(by clear * - hM3 hbl; omega)).deg +
        ((c)[M - 1]'(by clear * - hM3 hcl; omega)).deg →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ c, 0 < s5ItemO it → 4 ≤ it.deg) →
      (∀ it ∈ c, it.deg = ((c)[M - 1]'(by clear * - hM3 hcl; omega)).deg → it.ops = []) →
      (∀ it ∈ b, 3 ≤ it.deg → (b[0]'(by clear * - hM3 hbl; omega)).dF < it.dF →
        (b[0]'(by clear * - hM3 hbl; omega)).deg ≤ it.deg + ((c)[M - 1]'(by clear * - hM3 hcl; omega)).deg) →
      (∀ it ∈ c, it.ops ≠ [] →
        ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (3 ≤ Dm → (2 * Dm ≤ b₁ + 1 ∨ Dm = 3) ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (1 ≤ s5ItemsDF c ∨ 5 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁ →
      (∀ (hM4 : 4 ≤ M), s5DcapAll b c < sr → s5Fam3O1Mode b c sr hM4 hbl hcl) →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 3 ≤ it.deg) ∧ (∀ it ∈ cf, 3 ≤ it.deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hbf3; omega)).dF < it.dF →
          (bf[0]'(by clear * - hbf3; omega)).deg ≤ it.deg + (cf[bf.length - 1]'(by clear * - hbf3 hcf_l; omega)).deg) ∧
        (∀ it ∈ cf, it.ops ≠ [] →
          (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ≤ it.deg + (bf[bf.length - 1]'(by clear * - hbf3; omega)).deg) ∧
        (3 ≤ Dmf →
          (∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∨
          (Dmf = 3 ∧ (∀ w ∈ bf, w.dF = 0) ∧ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg ∧
            (∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg) ∧
            (((bf[0]'(by clear * - hbf3; omega)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧
              (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ≤ 8 ∧ 13 ≤ b₁ + c₁) ∧
            srf ≤ s5DcapAll bf cf)) ∧
        (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
        (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k; induction k with
  | zero => intro M _ _ _ _ b _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all
      hb3 hc3 hbbox hb_op1 hc_ops hc_O4 hcm_cl_all hb_gap hc_gap hDm_inv hDm_O hcdf5
      hs1 hs2 hsrc hsrb hub_b hub_cO hmode_all
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, Dm, by rw [hbl]; exact hM3, by rw [hbl, hcl], by rw [hbl], hDm1,
        hblex, hclex, hb_all, hc_all, hb3, hc3, hb_op1, hc_ops,
        fun it hit h3 hlt => by simpa only [hbl] using hb_gap it hit h3 hlt,
        fun it hit hne => by simpa only [hbl] using hc_gap it hit hne,
        fun h3 => Or.inl (hDm_inv h3).2, hDm_O, by simpa only [hbl] using hcdf5,
        by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      rcases hmode_all hM4 hover with ⟨hxy, hex_c⟩ | ⟨hyx, hex_c⟩ | ⟨hxb4, hxy_eq⟩ | ⟨hxb3', hyc3', hex7⟩ | ⟨hxb3', hyc3', hex6, hov_ge⟩
      · rcases s5_fam3_O1_step_m0 b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3 hbbox
            hb_op1 hc_ops hc_O4 hcm_cl_all hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b hub_cO hover hxy hex_c with
          ⟨bn, cn, sr', Dm', hbnl, hcnl, hDm'1, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_box,
           hbn_op1, hcn_ops, hcn_O4, hcn_cl, hbn_gap, hcn_gap, hDm'_inv, hDm'_O, hcn_df_pos,
           hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hmode_n⟩
        rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm'1 hbnl hcnl
            hbnlex hcnlex hbn_all hcn_all hbn3 hcn3 hbn_box hbn_op1 hcn_ops hcn_O4 hcn_cl hbn_gap hcn_gap
            hDm'_inv hDm'_O (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO hmode_n with
          ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
           hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
           hsrcf, hsrbf, hub_bf, hstopf⟩
        exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
          hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
          hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
          by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩
      · by_cases hcbox : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤
            (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
        · exact s5_fam3_O1_box_handoff b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3 hyx
            hbbox hcbox hb_op1 hc_ops hc_O4 hb_gap hc_gap hDm_inv hDm_O hcdf5 hs1 hs2 hsrc hsrb hub_b hub_cO hover
        · rcases s5_fam3_O1_step_m1 b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3 hbbox
              (by clear * - hcbox; omega) hb_op1 hc_ops hc_O4 hcm_cl_all hb_gap hc_gap hDm_inv hDm_O
              hs1 hs2 hsrc hsrb hub_b hub_cO hover hyx hex_c with
            ⟨bn, cn, sr', Dm', hbnl, hcnl, hDm'1, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_box,
             hbn_op1, hcn_ops, hcn_O4, hbn_gap, hcn_gap, hDm'_inv, hDm'_O, hcn_df_pos,
             hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hyx'_le, hxb'4, hnext⟩
          rcases hnext with hcn_box | ⟨hcn_cl, hmode_n⟩
          · by_cases hstop' : sr' ≤ s5DcapAll bn cn ∨ M - 1 = 3
            · exact ⟨bn, cn, sr', Dm', by rw [hbnl]; clear * - hM4; omega, by rw [hbnl, hcnl], by rw [hbnl]; clear * -; omega, hDm'1,
                hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_op1, hcn_ops,
                fun it hit h3 hlt => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hbn_gap it hit h3 hlt,
                fun it hit hne => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hcn_gap it hit hne,
                fun h3 => Or.inl (hDm'_inv h3).2, hDm'_O, Or.inl hcn_df_pos,
                by rw [hbnl]; exact hs1n, hs2n, hwmn, hcmn, hdsn, by rw [hbnl]; exact hdf_eq,
                by rw [hbnl]; exact hsrcn, by rw [hbnl]; exact hsrbn, by rw [hbnl]; exact hub_bn, by rw [hbnl]; exact hstop'⟩
            · have hM5 : 4 ≤ M - 1 := by clear * - hM4 hstop'; omega
              have hover' : s5DcapAll bn cn < sr' := by clear * - hstop'; omega
              by_cases hlt' : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg < (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg
              · rcases s5_fam3_O1_box_handoff bn cn hM5 hb1 hc1 hDm'1 hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn3 hcn3 hlt'
                    hbn_box hcn_box hbn_op1 hcn_ops hcn_O4 hbn_gap hcn_gap hDm'_inv hDm'_O (Or.inl hcn_df_pos)
                    hs1n hs2n hsrcn hsrbn hub_bn hub_cnO hover' with
                  ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
                   hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
                   hsrcf, hsrbf, hub_bf, hstopf⟩
                exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
                  hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
                  hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
                  by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩
              · -- yc' = xb' >= 4 and cn[0] <= xb' + yc' => impossible by cap_dichotomy_c!
                exfalso
                have heq' : ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg = (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg := by clear * - hlt' hyx'_le; omega
                have hbn_pw := hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
                have hcn_pw := hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
                have hex0' : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg -
                    ((bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg + ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg))) = 0 :=
                  Finset.sum_eq_zero (fun i _ => by have h := s5h_getElem_deg_le_zero hcn_pw (i := i.val) (by clear * - i hcnl; omega) (by clear * - hM4 hcnl; omega); clear * - h hcn_box; omega)
                have hd := s5_fam3_cap_dichotomy_c
                  (xb := (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg) (yc := ((cn)[M - 2]'(by clear * - hM4 hcnl; omega)).deg)
                  bn cn hM5 hbnl hcnl hbnlex hcnlex (by clear * - hxb'4; omega) (by clear * - heq' hxb'4; omega) (by clear * - heq'; omega)
                  (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact ⟨s5h_getElem_deg_le_of_le hbn_pw (i := i) (j := M - 2) (by clear * - hi hbnl hM4; omega) hi (by clear * - hM4 hbnl; omega), by have h := s5h_getElem_deg_le_zero hbn_pw hi (by clear * - hM4 hbnl; omega); clear * - h hbn_box; omega⟩)
                  (fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact s5h_getElem_deg_le_of_le hcn_pw (i := i) (j := M - 2) (by clear * - hi hcnl hM4; omega) hi (by clear * - hM4 hcnl; omega))
                  hs1n hs2n hub_bn (by clear * - hub_cnO; omega) hover' (by rw [hex0']; clear * -; omega)
                rcases hd with ⟨h3, _⟩ | ⟨hlt, _⟩
                · clear * - h3 hxb'4 heq'; omega
                · clear * - hlt hxb'4 heq'; omega
          · rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm'1 hbnl hcnl
                hbnlex hcnlex hbn_all hcn_all hbn3 hcn3 hbn_box hbn_op1 hcn_ops hcn_O4 hcn_cl hbn_gap hcn_gap
                hDm'_inv hDm'_O (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO hmode_n with
              ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
               hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
               hsrcf, hsrbf, hub_bf, hstopf⟩
            exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
              hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
              hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
              by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩
      · rcases s5_fam3_O1_step_m2 b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3 hbbox
            hb_op1 hc_ops hc_O4 hcm_cl_all hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b hub_cO hover hxb4 hxy_eq with
          ⟨bn, cn, sr', Dm', hbnl, hcnl, hDm'1, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_box,
           hbn_op1, hcn_ops, hcn_O4, hbn_gap, hcn_gap, hDm'_inv, hDm'_O, hcn_df_pos,
           hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hnext⟩
        rcases hnext with hle' | hM3' | ⟨hcn_cl, hmode_n⟩
        · exact ⟨bn, cn, sr', Dm', by rw [hbnl]; clear * - hM4; omega, by rw [hbnl, hcnl], by rw [hbnl]; clear * -; omega, hDm'1,
            hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_op1, hcn_ops,
            fun it hit h3 hlt => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hbn_gap it hit h3 hlt,
            fun it hit hne => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hcn_gap it hit hne,
            fun h3 => Or.inl (hDm'_inv h3).2, hDm'_O, Or.inl hcn_df_pos,
            by rw [hbnl]; exact hs1n, hs2n, hwmn, hcmn, hdsn, by rw [hbnl]; exact hdf_eq,
            by rw [hbnl]; exact hsrcn, by rw [hbnl]; exact hsrbn, by rw [hbnl]; exact hub_bn, Or.inl hle'⟩
        · exact ⟨bn, cn, sr', Dm', by rw [hbnl]; clear * - hM4; omega, by rw [hbnl, hcnl], by rw [hbnl]; clear * -; omega, hDm'1,
            hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_op1, hcn_ops,
            fun it hit h3 hlt => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hbn_gap it hit h3 hlt,
            fun it hit hne => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hcn_gap it hit hne,
            fun h3 => Or.inl (hDm'_inv h3).2, hDm'_O, Or.inl hcn_df_pos,
            by rw [hbnl]; exact hs1n, hs2n, hwmn, hcmn, hdsn, by rw [hbnl]; exact hdf_eq,
            by rw [hbnl]; exact hsrcn, by rw [hbnl]; exact hsrbn, by rw [hbnl]; exact hub_bn, Or.inr (by rw [hbnl]; exact hM3')⟩
        · rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm'1 hbnl hcnl
              hbnlex hcnlex hbn_all hcn_all hbn3 hcn3 hbn_box hbn_op1 hcn_ops hcn_O4 hcn_cl hbn_gap hcn_gap
              hDm'_inv hDm'_O (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO hmode_n with
            ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
             hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
             hsrcf, hsrbf, hub_bf, hstopf⟩
          exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
            hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
            hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
            by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩
      · rcases s5_fam3_O1_step_m3 b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3 hbbox
            hb_op1 hc_ops hc_O4 hcm_cl_all hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b hub_cO hover hxb3' hyc3' hex7 with
          ⟨bn, cn, sr', Dm', hbnl, hcnl, hDm'1, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_box,
           hbn_op1, hcn_ops, hcn_O4, hbn_gap, hcn_gap, hDm'_inv, hDm'_O, hcn_df_pos,
           hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hnext⟩
        rcases hnext with hle' | hM3' | ⟨hcn_cl, hmode_n⟩
        · exact ⟨bn, cn, sr', Dm', by rw [hbnl]; clear * - hM4; omega, by rw [hbnl, hcnl], by rw [hbnl]; clear * -; omega, hDm'1,
            hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_op1, hcn_ops,
            fun it hit h3 hlt => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hbn_gap it hit h3 hlt,
            fun it hit hne => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hcn_gap it hit hne,
            fun h3 => Or.inl (hDm'_inv h3).2, hDm'_O, Or.inl hcn_df_pos,
            by rw [hbnl]; exact hs1n, hs2n, hwmn, hcmn, hdsn, by rw [hbnl]; exact hdf_eq,
            by rw [hbnl]; exact hsrcn, by rw [hbnl]; exact hsrbn, by rw [hbnl]; exact hub_bn, Or.inl hle'⟩
        · exact ⟨bn, cn, sr', Dm', by rw [hbnl]; clear * - hM4; omega, by rw [hbnl, hcnl], by rw [hbnl]; clear * -; omega, hDm'1,
            hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_op1, hcn_ops,
            fun it hit h3 hlt => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hbn_gap it hit h3 hlt,
            fun it hit hne => by simpa only [hbnl, show M - 1 - 1 = M - 2 by clear * - hM4; omega] using hcn_gap it hit hne,
            fun h3 => Or.inl (hDm'_inv h3).2, hDm'_O, Or.inl hcn_df_pos,
            by rw [hbnl]; exact hs1n, hs2n, hwmn, hcmn, hdsn, by rw [hbnl]; exact hdf_eq,
            by rw [hbnl]; exact hsrcn, by rw [hbnl]; exact hsrbn, by rw [hbnl]; exact hub_bn, Or.inr (by rw [hbnl]; exact hM3')⟩
        · rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm'1 hbnl hcnl
              hbnlex hcnlex hbn_all hcn_all hbn3 hcn3 hbn_box hbn_op1 hcn_ops hcn_O4 hcn_cl hbn_gap hcn_gap
              hDm'_inv hDm'_O (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO hmode_n with
            ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
             hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
             hsrcf, hsrbf, hub_bf, hstopf⟩
          exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
            hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
            hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
            by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩
      · rcases s5_fam3_O1_step_m4 b c hM4 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb3 hc3 hbbox
            hb_op1 hc_ops hc_O4 hcm_cl_all hb_gap hc_gap hDm_inv hDm_O hs1 hs2 hsrc hsrb hub_b hub_cO hover hxb3' hyc3' hex6 hov_ge with
          ⟨bn, cn, sr', Dm', hbnl, hcnl, hDm'1, hbnlex, hcnlex, hbn_all, hcn_all, hbn3, hcn3, hbn_box,
           hbn_op1, hcn_ops, hcn_O4, hcn_cl, hbn_gap, hcn_gap, hDm'_inv, hDm'_O, hcn_df_pos,
           hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hmode_n⟩
        rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm'1 hbnl hcnl
            hbnlex hcnlex hbn_all hcn_all hbn3 hcn3 hbn_box hbn_op1 hcn_ops hcn_O4 hcn_cl hbn_gap hcn_gap
            hDm'_inv hDm'_O (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO hmode_n with
          ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
           hbf_op1, hcf_ops, hbf_gap, hcf_gap, hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
           hsrcf, hsrbf, hub_bf, hstopf⟩
        exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1,
          hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hbf_gap, hcf_gap,
          hDm_invf, hDm_Of, hcdf5', hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
          by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hub_bf, hstopf⟩



private def f3aFlatToItem (w : Bool) (r : ℕ × List ℕ) : S5Item :=
  ⟨r.1, r.2.map (fun x => if w then S5Op.attachC x [] else S5Op.attachW x [])⟩

private lemma f3aFlatToItem_props (w : Bool) (r : ℕ × List ℕ) :
    let it := f3aFlatToItem w r
    it.deg = r.1 ∧
    (it.ops = [] ↔ r.2 = []) ∧
    it.dF = r.2.length ∧
    it.u1 = r.2.length ∧
    it.ds = (r.2.map (· - 1)).sum ∧
    (w = true → it.deg + it.dbw = r.1 + r.2.sum ∧ it.bExt = 0 ∧ it.cExt = (r.2 : Multiset ℕ)) ∧
    (w = false → it.deg + it.dbc = r.1 + r.2.sum ∧ it.bExt = (r.2 : Multiset ℕ) ∧ it.cExt = 0) ∧
    (2 ≤ r.1 → (∀ x ∈ r.2, 2 ≤ x) → it.valid w) ∧
    (∀ op ∈ it.ops, if w then ∃ x, op = S5Op.attachC x [] else ∃ x, op = S5Op.attachW x []) := by
  have hops : ∀ (xs : List ℕ),
      let ops := xs.map (fun x => if w then S5Op.attachC x [] else S5Op.attachW x [])
      (ops = [] ↔ xs = []) ∧
      s5OpsDF ops = xs.length ∧
      (ops.filter (fun op => decide (s5OpDF op = 1))).length = xs.length ∧
      s5OpsDS ops = (xs.map (· - 1)).sum ∧
      (w = true → s5OpsDBW ops = xs.sum ∧ s5OpsBExt ops = 0 ∧ s5OpsCExt ops = (xs : Multiset ℕ)) ∧
      (w = false → s5OpsDBC ops = xs.sum ∧ s5OpsBExt ops = (xs : Multiset ℕ) ∧ s5OpsCExt ops = 0) ∧
      ((∀ x ∈ xs, 2 ≤ x) → s5OpsValid w ops) ∧
      (∀ op ∈ ops, if w then ∃ x, op = S5Op.attachC x [] else ∃ x, op = S5Op.attachW x []) := by
    intro xs
    cases w
    · induction xs with
      | nil =>
        refine ⟨by simp, rfl, rfl, rfl, (fun h => by cases h), (fun _ => ⟨rfl, rfl, rfl⟩), fun _ => trivial, fun _ h => by simp at h⟩
      | cons x tl ih =>
        rcases ih with ⟨_, h1, h2, h3, _, h5, h6, h7⟩
        refine ⟨by simp,
          by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, s5OpsDF, s5OpDF, add_zero, List.length_cons] at h1 ⊢; omega,
          by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.filter_cons, s5OpDF, s5OpsDF, add_zero, decide_true, List.length_cons] at h2 ⊢; exact congrArg (· + 1) h2,
          by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, s5OpsDS, s5OpDS, add_zero, List.sum_cons] at h3 ⊢; exact congrArg ((x - 1) + ·) h3,
          (fun h => by cases h),
          (fun _ => by
            rcases h5 rfl with ⟨a, b, c⟩
            simp only [Bool.false_eq_true, ↓reduceIte] at a b c
            exact ⟨by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, s5OpsDBC, s5OpDBC, List.sum_cons, a],
              by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, s5OpsBExt, s5OpBExt, s5OpsDBW, add_zero, b]; simp,
              by simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, s5OpsCExt, s5OpCExt, zero_add, c]⟩),
          (fun hall => by
            simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, s5OpsValid, S5Op.isW, s5OpValid, true_and]
            exact ⟨⟨hall x (by simp), trivial⟩, h6 (fun y hy => hall y (by simp [hy]))⟩),
          (fun op hop => by
            simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hop
            rcases hop with rfl | htl
            · exact ⟨x, rfl⟩
            · exact h7 op htl)⟩
    · induction xs with
      | nil =>
        refine ⟨by simp, rfl, rfl, rfl, (fun _ => ⟨rfl, rfl, rfl⟩), (fun h => by cases h), fun _ => trivial, fun _ h => by simp at h⟩
      | cons x tl ih =>
        rcases ih with ⟨_, h1, h2, h3, h4, _, h6, h7⟩
        refine ⟨by simp,
          by simp only [List.map_cons, ↓reduceIte, s5OpsDF, s5OpDF, add_zero, List.length_cons] at h1 ⊢; omega,
          by simp only [List.map_cons, ↓reduceIte, List.filter_cons, s5OpDF, s5OpsDF, add_zero, decide_true, List.length_cons] at h2 ⊢; exact congrArg (· + 1) h2,
          by simp only [List.map_cons, ↓reduceIte, s5OpsDS, s5OpDS, add_zero, List.sum_cons] at h3 ⊢; exact congrArg ((x - 1) + ·) h3,
          (fun _ => by
            rcases h4 rfl with ⟨a, b, c⟩
            simp only [↓reduceIte] at a b c
            exact ⟨by simp only [List.map_cons, ↓reduceIte, s5OpsDBW, s5OpDBW, List.sum_cons, a],
              by simp only [List.map_cons, ↓reduceIte, s5OpsBExt, s5OpBExt, zero_add, b],
              by simp only [List.map_cons, ↓reduceIte, s5OpsCExt, s5OpCExt, s5OpsDBC, add_zero, c]; simp⟩),
          (fun h => by cases h),
          (fun hall => by
            simp only [List.map_cons, ↓reduceIte, s5OpsValid, S5Op.isW, s5OpValid, true_and]
            exact ⟨⟨hall x (by simp), trivial⟩, h6 (fun y hy => hall y (by simp [hy]))⟩),
          (fun op hop => by
            simp only [List.map_cons, ↓reduceIte, List.mem_cons] at hop
            rcases hop with rfl | htl
            · exact ⟨x, rfl⟩
            · exact h7 op htl)⟩
  rcases hops r.2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨rfl, h0, h1, h2, h3, fun hw => by rcases h4 hw with ⟨a, b, c⟩; exact ⟨by simp [f3aFlatToItem, S5Item.dbw, a], b, c⟩,
    fun hw => by rcases h5 hw with ⟨a, b, c⟩; exact ⟨by simp [f3aFlatToItem, S5Item.dbc, a], b, c⟩,
    fun h2r hall => ⟨h2r, h6 hall⟩, h7⟩

private lemma f3aFlatToItems_agg (w : Bool) (L : List (ℕ × List ℕ)) :
    let I := L.map (f3aFlatToItem w)
    I.length = L.length ∧
    I.map S5Item.deg = L.map (·.1) ∧
    s5ItemsDF I = (L.map (·.2.length)).sum ∧
    s5ItemsU1 I = (L.map (·.2.length)).sum ∧
    s5ItemsDS I = (L.map (fun r => (r.2.map (· - 1)).sum)).sum ∧
    (w = true → s5ItemsWMs I = (L.map (fun r => r.1 + r.2.sum) : Multiset ℕ) ∧ s5ItemsBExt I = 0 ∧
      s5ItemsCExt I = (L.map (fun r => (r.2 : Multiset ℕ))).sum) ∧
    (w = false → s5ItemsCMs I = (L.map (fun r => r.1 + r.2.sum) : Multiset ℕ) ∧
      s5ItemsBExt I = (L.map (fun r => (r.2 : Multiset ℕ))).sum ∧ s5ItemsCExt I = 0) := by
  induction L with
  | nil =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  | cons a r ih =>
    rcases ih with ⟨h1, h2, h3, hu, h4, h5, h6⟩
    rcases f3aFlatToItem_props w a with ⟨pa1, _, pa2, pau, pa4, pa5, pa6, _, _⟩
    refine ⟨by simp only [List.length_map],
      by simp only [List.map_cons, pa1]; exact congrArg (a.1 :: ·) h2,
      by simp only [List.map_cons, s5ItemsDF, List.sum_cons, pa2]; exact congrArg (a.2.length + ·) h3,
      by simp only [List.map_cons, s5ItemsU1, List.sum_cons, pau]; exact congrArg (a.2.length + ·) hu,
      by simp only [List.map_cons, s5ItemsDS, List.sum_cons, pa4]; exact congrArg ((a.2.map (· - 1)).sum + ·) h4,
      fun hw => by
        rcases h5 hw with ⟨a1, a2, a3⟩; rcases pa5 hw with ⟨b1, b2, b3⟩
        exact ⟨by simp only [List.map_cons, s5ItemsWMs, b1]; exact congrArg ((a.1 + a.2.sum) ::ₘ ·) a1,
          by simp only [List.map_cons, s5ItemsBExt, List.sum_cons, b2, zero_add]; exact a2,
          by simp only [List.map_cons, s5ItemsCExt, List.sum_cons, b3]; exact congrArg ((a.2 : Multiset ℕ) + ·) a3⟩,
      fun hw => by
        rcases h6 hw with ⟨a1, a2, a3⟩; rcases pa6 hw with ⟨b1, b2, b3⟩
        exact ⟨by simp only [List.map_cons, s5ItemsCMs, b1]; exact congrArg ((a.1 + a.2.sum) ::ₘ ·) a1,
          by simp only [List.map_cons, s5ItemsBExt, List.sum_cons, b2]; exact congrArg ((a.2 : Multiset ℕ) + ·) a2,
          by simp only [List.map_cons, s5ItemsCExt, List.sum_cons, b3, zero_add]; exact a3⟩⟩

private lemma f3a_headD_eq0 {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.headD d = L[0]'h := by cases L with | nil => simp at h | cons _ _ => rfl

private lemma f3a_getLastD_eq {α : Type*} (L : List α) (d : α) (h : 0 < L.length) :
    L.getLastD d = L[L.length - 1]'(by omega) := by
  induction L with
  | nil => simp at h
  | cons a tl ih => cases tl with | nil => rfl | cons b tl2 => simpa using ih (by simp)

private lemma f3a_tail_headD_eq1 {α : Type*} (L : List α) (d : α) (h : 1 < L.length) :
    L.tail.headD d = L[1]'h := by
  cases L with | nil => simp at h | cons _ tl => cases tl with | nil => simp at h | cons _ _ => rfl

private lemma f3a_countP_flat_eq (w : Bool) (L : List (ℕ × List ℕ)) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
    L.countP (fun z => z.1 == 2 && !z.2.isEmpty) := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    have hp := (f3aFlatToItem_props w a).2.1
    have heq : decide ((f3aFlatToItem w a).deg = 2 ∧ (f3aFlatToItem w a).ops ≠ []) = (a.1 == 2 && !a.2.isEmpty) := by
      cases ha2 : a.2 with
      | nil => have h0 : (f3aFlatToItem w a).ops = [] := hp.mpr ha2; simp [h0]
      | cons x xs =>
        by_cases h2 : a.1 = 2
        · simp [f3aFlatToItem, h2, ha2]
        · simp [f3aFlatToItem, h2]
    simp only [List.map_cons, List.filter_cons, List.countP_cons, heq]
    cases (a.1 == 2 && !a.2.isEmpty)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
    · simp only [↓reduceIte, List.length_cons, ih]


private lemma prod6_ext {α β γ δ ε ζ : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    {d₁ d₂ : δ} {e₁ e₂ : ε} {f₁ f₂ : ζ}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) (h5 : e₁ = e₂) (h6 : f₁ = f₂) :
    (a₁, b₁, c₁, d₁, e₁, f₁) = (a₂, b₂, c₂, d₂, e₂, f₂) := by
  subst h1 h2 h3 h4 h5 h6; rfl

private def s5EvStep (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (c : Bool × ℕ × ℕ) : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) :=
  match c, st with
  | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
  | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
    let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
    if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
      (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
       be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
  | _, _ => []

private lemma s5EvStep_step (b : Bool) (x y : ℕ) (hxy : ¬(x = 0 ∧ y = 0))
    (sc sw s : Bool) (f2 s2 w2 f1 s1 w1 f d w : ℕ) (b2 e2 b1 e1 be ce : Multiset ℕ)
    (tl : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) :
    s5EvStep ((sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl) (b, x, y) =
      let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
      if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
        (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
         be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else [] := by
  cases x <;> cases y
  · exact (hxy ⟨rfl, rfl⟩).elim
  · rfl
  · rfl
  · rfl

private lemma s5Op_df_ge1_4 (op : S5Op) : 1 ≤ s5OpDF op := by
  cases op <;> simp [s5OpDF] <;> omega

private lemma list_ofFn_comp_perm {α : Type*} {m : ℕ} (σ : Perm (Fin m)) (f : Fin m → α) :
    (List.ofFn (fun i => f (σ i)) : Multiset α) = (List.ofFn f : Multiset α) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← Multiset.map_coe, ← Multiset.map_coe,
    ← Function.comp_def f σ, ← Multiset.map_map]
  congr 1
  have hnd1 : ((List.finRange m : Multiset (Fin m)).map σ).Nodup :=
    (Multiset.coe_nodup.mpr (List.nodup_finRange m)).map σ.injective
  have hnd2 : (List.finRange m : Multiset (Fin m)).Nodup :=
    Multiset.coe_nodup.mpr (List.nodup_finRange m)
  refine Multiset.ext.mpr (fun x => ?_)
  have h1 : x ∈ (List.finRange m : Multiset (Fin m)).map σ :=
    Multiset.mem_map.mpr ⟨σ.symm x, Multiset.mem_coe.mpr (List.mem_finRange _), σ.apply_symm_apply x⟩
  have h2 : x ∈ (List.finRange m : Multiset (Fin m)) := Multiset.mem_coe.mpr (List.mem_finRange x)
  rw [Multiset.count_eq_one_of_mem hnd1 h1, Multiset.count_eq_one_of_mem hnd2 h2]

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

mutual
  private def s5OpEncBody : S5Op → List (Bool × ℕ × ℕ)
    | .attachC x cs => [(true, 0, 0)] ++ s5OpsEnc false cs ++ [(true, 0, x)]
    | .attachW x ws => s5OpsEnc true ws ++ [(false, 0, 0)] ++ [(false, x, 0)]
    | .pairW x y ws cs => s5OpsEnc true ws ++ s5OpsEnc false cs ++ [(true, x, y)]
    | .pairC x y ws cs => s5OpsEnc true ws ++ s5OpsEnc false cs ++ [(false, x, y)]

  private def s5OpsEncBody : List S5Op → List (Bool × ℕ × ℕ)
    | [] => []
    | op :: rest => s5OpsEncBody rest ++ s5OpEncBody op

  private def s5OpsEnc (sd : Bool) (ops : List S5Op) : List (Bool × ℕ × ℕ) :=
    (sd, 0, 0) :: s5OpsEncBody ops
end

private lemma s5OpsEnc_eval_aux :
    ∀ (k : ℕ),
      (∀ op, s5OpNodes op ≤ k → s5OpValid op →
        ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
          (s5OpEncBody op).foldl s5EvStep ((op.isW, f, d, w, be, ce) :: st) =
            (op.isW, f + s5OpDF op, d + s5OpDS op,
             w + (if op.isW then s5OpDBW op else s5OpDBC op),
             be + s5OpBExt op, ce + s5OpCExt op) :: st) ∧
      (∀ ops, s5OpsNodes ops ≤ k → ∀ sd, s5OpsValid sd ops →
        ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
          (s5OpsEncBody ops).foldl s5EvStep ((sd, f, d, w, be, ce) :: st) =
            (sd, f + s5OpsDF ops, d + s5OpsDS ops,
             w + (if sd then s5OpsDBW ops else s5OpsDBC ops),
             be + s5OpsBExt ops, ce + s5OpsCExt ops) :: st) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun op hn => by cases op <;> simp [s5OpNodes] at hn,
      fun ops hn sd _ st f d w be ce => by
        cases ops with
        | nil => simp [s5OpsEncBody, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
        | cons op tl => simp [s5OpsNodes] at hn; cases op <;> simp [s5OpNodes] at hn⟩
  | succ k ih =>
    rcases ih with ⟨_, ihs⟩
    have h_enc : ∀ ops, s5OpsNodes ops ≤ k → ∀ sd, s5OpsValid sd ops →
        ∀ st, (s5OpsEnc sd ops).foldl s5EvStep st =
          (sd, s5OpsDF ops, s5OpsDS ops, if sd then s5OpsDBW ops else s5OpsDBC ops,
           s5OpsBExt ops, s5OpsCExt ops) :: st := fun ops hn sd hv st => by
      simp only [s5OpsEnc, List.foldl_cons, s5EvStep]
      simpa using ihs ops hn sd hv st 0 0 0 0 0
    have hop : ∀ op, s5OpNodes op ≤ k + 1 → s5OpValid op →
        ∀ (st : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f d w : ℕ) (be ce : Multiset ℕ),
          (s5OpEncBody op).foldl s5EvStep ((op.isW, f, d, w, be, ce) :: st) =
            (op.isW, f + s5OpDF op, d + s5OpDS op,
             w + (if op.isW then s5OpDBW op else s5OpDBC op),
             be + s5OpBExt op, ce + s5OpCExt op) :: st := by
      intro op hn hv st f d w be ce
      cases op with
      | attachC x cs =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        have hpush : s5EvStep ((true, f, d, w, be, ce) :: st) (true, 0, 0) = (true, 0, 0, 0, 0, 0) :: (true, f, d, w, be, ce) :: st := rfl
        rw [hpush, h_enc cs (by omega) false hv.2, s5EvStep_step _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, s5OpDF, s5OpDS, s5OpDBW, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
        refine congrArg (· :: st) ?_
        refine prod6_ext rfl (by omega) (by omega) (by omega) rfl ?_
        rw [add_assoc, Multiset.singleton_add]
      | attachW x ws =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        rw [h_enc ws (by omega) true hv.2]
        have hpush : s5EvStep ((true, s5OpsDF ws, s5OpsDS ws, if true = true then s5OpsDBW ws else s5OpsDBC ws, s5OpsBExt ws, s5OpsCExt ws) :: (false, f, d, w, be, ce) :: st) (false, 0, 0) =
            (false, 0, 0, 0, 0, 0) :: (true, s5OpsDF ws, s5OpsDS ws, s5OpsDBW ws, s5OpsBExt ws, s5OpsCExt ws) :: (false, f, d, w, be, ce) :: st := rfl
        rw [hpush, s5EvStep_step _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, s5OpDF, s5OpDS, s5OpDBC, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
        refine congrArg (· :: st) ?_
        refine prod6_ext rfl (by omega) (by omega) (by omega) ?_ rfl
        rw [add_assoc, Multiset.singleton_add]
      | pairW x y ws cs =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        rw [h_enc ws (by omega) true hv.2.2.1, h_enc cs (by omega) false hv.2.2.2, s5EvStep_step _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        have hy0 : y ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, s5OpDF, s5OpDS, s5OpDBW, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, Or.inr ⟨hv.1, hv.2.1⟩⟩]
        refine congrArg (· :: st) ?_
        refine prod6_ext rfl (by omega) (by omega) (by omega) ?_ ?_
        · rw [add_assoc, add_assoc, Multiset.singleton_add]
        · rw [add_assoc, add_assoc, Multiset.singleton_add]
      | pairC x y ws cs =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        rw [h_enc ws (by omega) true hv.2.2.1, h_enc cs (by omega) false hv.2.2.2, s5EvStep_step _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        have hy0 : y ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, s5OpDF, s5OpDS, s5OpDBC, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, Or.inr ⟨hv.1, hv.2.1⟩⟩]
        refine congrArg (· :: st) ?_
        refine prod6_ext rfl (by omega) (by omega) (by omega) ?_ ?_
        · rw [add_assoc, add_assoc, Multiset.singleton_add]
        · rw [add_assoc, add_assoc, Multiset.singleton_add]
    refine ⟨hop, fun ops hn sd hv st f d w be ce => ?_⟩
    cases ops with
    | nil => simp [s5OpsEncBody, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    | cons op tl =>
      simp only [s5OpsNodes] at hn; simp only [s5OpsValid] at hv
      rcases hv with ⟨hw, hvop, hvtl⟩
      have hop_ge : 1 ≤ s5OpNodes op := by cases op <;> simp [s5OpNodes] <;> omega
      simp only [s5OpsEncBody, List.foldl_append]
      rw [ihs tl (by omega) sd hvtl st f d w be ce]
      rw [← hw]
      rw [hop op (by omega) hvop st]
      rw [hw]
      simp only [s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
      refine congrArg (· :: st) ?_
      refine prod6_ext rfl (by omega) (by omega) ?_ ?_ ?_
      · cases sd <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      · ac_rfl
      · ac_rfl

private lemma s5OpsEnc_eval (sd : Bool) (ops : List S5Op) (hv : s5OpsValid sd ops) :
    (s5OpsEnc sd ops).foldl s5EvStep [] =
      [(sd, s5OpsDF ops, s5OpsDS ops, if sd then s5OpsDBW ops else s5OpsDBC ops,
        s5OpsBExt ops, s5OpsCExt ops)] := by
  simp only [s5OpsEnc, List.foldl_cons, s5EvStep]
  simpa using (s5OpsEnc_eval_aux (s5OpsNodes ops)).2 ops le_rfl sd hv [] 0 0 0 0 0

private lemma s5Ops_filter_fin3_props (sd : Bool) (L : List (S5Op × Fin 3)) (hv : s5OpsValid sd (L.map Prod.fst)) :
    let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map Prod.fst
    (∀ k, s5OpsValid sd (part k)) ∧
    (∀ k, s5OpsDF (part k) = (L.map (fun z => if z.2 = k then s5OpDF z.1 else 0)).sum) ∧
    (∑ k : Fin 3, s5OpsDS (part k)) = s5OpsDS (L.map Prod.fst) ∧
    (∑ k : Fin 3, s5OpsDBW (part k)) = s5OpsDBW (L.map Prod.fst) ∧
    (∑ k : Fin 3, s5OpsDBC (part k)) = s5OpsDBC (L.map Prod.fst) ∧
    (∑ k : Fin 3, s5OpsBExt (part k)) = s5OpsBExt (L.map Prod.fst) ∧
    (∑ k : Fin 3, s5OpsCExt (part k)) = s5OpsCExt (L.map Prod.fst) := by
  have hsum_gen : ∀ {β : Type} [AddCommMonoid β] (L' : List (S5Op × Fin 3)) (g : S5Op → β) (G : List S5Op → β),
      G [] = 0 → (∀ a r, G (a :: r) = g a + G r) →
      (∑ k : Fin 3, G ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst)) = G (L'.map Prod.fst) := by
    intro β _ L' g G h0 hc
    induction L' with
    | nil => simp [h0]
    | cons a tl ih =>
      rcases a with ⟨op, c⟩
      simp only [List.filter_cons, List.map_cons, hc]
      have hstep : ∀ k : Fin 3,
          G ((if decide (c = k) = true then (op, c) :: tl.filter (fun z => decide (z.2 = k)) else tl.filter (fun z => decide (z.2 = k))).map Prod.fst) =
          (if c = k then g op else 0) + G ((tl.filter (fun z => decide (z.2 = k))).map Prod.fst) := fun k => by
        by_cases hck : c = k <;> simp [hck, hc]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ c), ih]
  have hv_df : ∀ (L' : List (S5Op × Fin 3)), s5OpsValid sd (L'.map Prod.fst) →
      (∀ k, s5OpsValid sd ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst)) ∧
      (∀ k, s5OpsDF ((L'.filter (fun z => decide (z.2 = k))).map Prod.fst) =
        (L'.map (fun z => if z.2 = k then s5OpDF z.1 else 0)).sum) := by
    intro L' hv'
    induction L' with
    | nil => simp [s5OpsValid, s5OpsDF]
    | cons a tl ih =>
      rcases a with ⟨op, c⟩
      simp only [List.map_cons, s5OpsValid] at hv'
      rcases ih hv'.2.2 with ⟨h1, h2⟩
      refine ⟨fun k => ?_, fun k => ?_⟩
      · simp only [List.filter_cons]
        by_cases hk : c = k
        · simp only [hk, decide_true, ↓reduceIte, List.map_cons, s5OpsValid]; exact ⟨hv'.1, hv'.2.1, h1 k⟩
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte]; exact h1 k
      · simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hk : c = k
        · simp only [hk, decide_true, ↓reduceIte, List.map_cons, s5OpsDF, h2 k]
        · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, h2 k]
  exact ⟨(hv_df L hv).1, (hv_df L hv).2,
    hsum_gen L s5OpDS s5OpsDS rfl (fun _ _ => rfl),
    hsum_gen L s5OpDBW s5OpsDBW rfl (fun _ _ => rfl),
    hsum_gen L s5OpDBC s5OpsDBC rfl (fun _ _ => rfl),
    hsum_gen L s5OpBExt s5OpsBExt rfl (fun _ _ => rfl),
    hsum_gen L s5OpCExt s5OpsCExt rfl (fun _ _ => rfl)⟩

private lemma list_sum_map_eq_fin_sum {α β : Type*} [AddCommMonoid β] (L : List α) {M : ℕ}
    (hL : L.length = M) (f : α → β) :
    (L.map f).sum = ∑ i : Fin M, f (L[i.val]'(hL.symm ▸ i.isLt)) := by
  rw [← List.sum_ofFn]; congr 1
  apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]

private lemma list_coe_map_eq_ofFn {α : Type*} (L : List α) {M : ℕ} (hL : L.length = M) (f : α → ℕ) :
    (L.map f : Multiset ℕ) = (List.ofFn (fun i : Fin M => f (L[i.val]'(hL.symm ▸ i.isLt))) : Multiset ℕ) := by
  congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]


private lemma f3a_filter_d_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) (D : ℕ) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length =
    L.countP (fun z => z.1 == D && !z.2.isEmpty) := by
  induction L with | nil => rfl | cons r tl ih =>
    rcases r with ⟨r1, r2⟩
    simp only [List.map_cons, List.filter_cons, List.countP_cons]
    cases r2 with
    | nil =>
      have hf : decide ((f3aFlatToItem w (r1, [])).deg = D ∧ (f3aFlatToItem w (r1, [])).ops ≠ []) = false := by simp [f3aFlatToItem]
      rw [hf]; simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]; exact ih
    | cons x xs =>
      by_cases h1 : r1 = D
      · have ht : decide ((f3aFlatToItem w (r1, x :: xs)).deg = D ∧ (f3aFlatToItem w (r1, x :: xs)).ops ≠ []) = true := by simp [f3aFlatToItem, h1]
        have hc : (r1 == D && !(x :: xs).isEmpty) = true := by simp [h1]
        rw [ht, hc]; simp only [ite_true, List.length_cons, ih]
      · have hf : decide ((f3aFlatToItem w (r1, x :: xs)).deg = D ∧ (f3aFlatToItem w (r1, x :: xs)).ops ≠ []) = false := by simp [f3aFlatToItem, h1]
        have hc : (r1 == D && !(x :: xs).isEmpty) = false := by simp [h1]
        rw [hf, hc]; simp only [Bool.false_eq_true, ite_false]; exact ih

private lemma f3a_filter_c_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) (D : ℕ) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (z.deg = D ∧ z.ops = []))).length =
    L.countP (fun z => z.1 == D && z.2.isEmpty) := by
  induction L with | nil => rfl | cons r tl ih =>
    rcases r with ⟨r1, r2⟩
    simp only [List.map_cons, List.filter_cons, List.countP_cons]
    cases r2 with
    | nil =>
      by_cases h1 : r1 = D
      · have ht : decide ((f3aFlatToItem w (r1, [])).deg = D ∧ (f3aFlatToItem w (r1, [])).ops = []) = true := by simp [f3aFlatToItem, h1]
        have hc : (r1 == D && ([] : List ℕ).isEmpty) = true := by simp [h1]
        rw [ht, hc]; simp only [ite_true, List.length_cons, ih]
      · have hf : decide ((f3aFlatToItem w (r1, [])).deg = D ∧ (f3aFlatToItem w (r1, [])).ops = []) = false := by simp [f3aFlatToItem, h1]
        have hc : (r1 == D && ([] : List ℕ).isEmpty) = false := by simp [h1]
        rw [hf, hc]; simp only [Bool.false_eq_true, ite_false]; exact ih
    | cons x xs =>
      have hf : decide ((f3aFlatToItem w (r1, x :: xs)).deg = D ∧ (f3aFlatToItem w (r1, x :: xs)).ops = []) = false := by simp [f3aFlatToItem]
      rw [hf]; simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ite_false]; exact ih

private lemma f3a_filter_deg_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) (D : ℕ) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (z.deg = D))).length =
    L.countP (fun z => z.1 == D) := by
  induction L with | nil => rfl | cons r tl ih =>
    simp only [List.map_cons, List.filter_cons, List.countP_cons, f3aFlatToItem]
    by_cases h1 : r.1 = D <;> simp [h1, ih]



private lemma f3a_filter_ge4_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (4 ≤ z.deg))).length =
    L.countP (fun z => decide (4 ≤ z.1)) := by
  induction L with | nil => rfl | cons r tl ih =>
    simp only [List.map_cons, List.filter_cons, List.countP_cons, f3aFlatToItem]
    by_cases h : 4 ≤ r.1 <;> simp [h, ih]

private lemma f3a_filter_56_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length =
    L.countP (fun z => z.1 == 5 || z.1 == 6) := by
  induction L with | nil => rfl | cons r tl ih =>
    simp only [List.map_cons, List.filter_cons, List.countP_cons]
    by_cases h5 : r.1 = 5
    · have ht : decide ((f3aFlatToItem w r).deg = 5 ∨ (f3aFlatToItem w r).deg = 6) = true := by simp [f3aFlatToItem, h5]
      have hc : (r.1 == 5 || r.1 == 6) = true := by simp [h5]
      rw [ht, hc]; simp only [ite_true, List.length_cons, ih]
    · by_cases h6 : r.1 = 6
      · have ht : decide ((f3aFlatToItem w r).deg = 5 ∨ (f3aFlatToItem w r).deg = 6) = true := by simp [f3aFlatToItem, h6]
        have hc : (r.1 == 5 || r.1 == 6) = true := by simp [h6]
        rw [ht, hc]; simp only [ite_true, List.length_cons, ih]
      · have hf : decide ((f3aFlatToItem w r).deg = 5 ∨ (f3aFlatToItem w r).deg = 6) = false := by simp [f3aFlatToItem, h5, h6]
        have hc : (r.1 == 5 || r.1 == 6) = false := by simp [h5, h6]
        rw [hf, hc]; simp only [Bool.false_eq_true, ite_false]; exact ih

private lemma f3a_fin_sub_sum_eq_flat (w : Bool) (L : List (ℕ × List ℕ)) {M : ℕ} (hL : L.length = M) (k : ℕ) :
    (∑ i : Fin M, (((L.map (f3aFlatToItem w))[i.val]'(by simp [hL])).deg - k)) =
    (L.map (·.1 - k)).sum := by
  rw [← List.sum_ofFn]; congr 1
  apply List.ext_getElem (by simp [hL]); intro i hi _
  simp only [List.getElem_ofFn, List.getElem_map, f3aFlatToItem]



/-- Universal F3-A high-regime closer (postfix 4-constructor S5Op stack). -/
def H1 : Prop :=
  ∀ (n p q t sr b₁ c₁ : ℕ) (D : Bool → Fin (n + 3) → ℕ) (E : Bool → Fin (n + 3) → List (Bool × ℕ × ℕ)),
  let M := n + 3; let S := Multiset ℕ; let T := Bool × ℕ × ℕ × ℕ × S × S
  let ev := List.foldl (fun (st : List T) (c : Bool × ℕ × ℕ) => match c, st with
    | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
    | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
      let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
      if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
        (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
         be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
    | _, _ => []) []
  let g s i := (ev (E s i)).headD (false, 0, 0, 0, 0, 0)
  let ds := ∑ s, ∑ i, (g s i).2.2.1; let df := ∑ s, ∑ i, (g s i).2.1
  2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → ¬(M + 1 ≤ t ∧ M ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
  (∀ s i, 2 ≤ D s i ∧ (ev (E s i)).length = 1 ∧ (g s i).1 = s) →
  (∀ s (i j : Fin M), i < j → D s i > D s j ∨ D s i = D s j ∧ (g s i).2.1 ≥ (g s j).2.1) →
  (∀ s, 3 ≤ D s 0) → (df = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
  (∑ i, D true i) = 2 * M + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
  p + q + t = 2 * M + 1 + df + b₁ + c₁ → sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ M = 3) →
  ∃ x y z : Perm (Fin (p + q + t + sr + ds)),
    fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ds) 1 ∧
    fullCycleType y = (List.ofFn (fun i => D true i + (g true i).2.2.2.1) : S) + (∑ s, ∑ i, (g s i).2.2.2.2.1) + replicate b₁ 1 ∧
    fullCycleType z = (List.ofFn (fun i => D false i + (g false i).2.2.2.1) : S) + (∑ s, ∑ i, (g s i).2.2.2.2.2) + replicate c₁ 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- Universal F3-A theta-certificate realization (postfix 4-constructor S5Op stack). -/
def H2 : Prop :=
  ∀ (n d0 : ℕ) (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ) (j : Bool → Fin (n + 2))
    (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3)
    (E : Bool × Fin (n + 3) × Fin 3 → List (Bool × ℕ × ℕ)),
  let S := Multiset ℕ; let T := Bool × ℕ × ℕ × ℕ × S × S
  let ev := List.foldl (fun (st : List T) (c : Bool × ℕ × ℕ) => match c, st with
    | (b, 0, 0), _ => (b, 0, 0, 0, 0, 0) :: st
    | (b, x, y), (sc, f2, s2, w2, b2, e2) :: (sw, f1, s1, w1, b1, e1) :: (s, f, d, w, be, ce) :: tl =>
      let (u, v, f0) := if b then (x, y, f1) else (y, x, f2); let a := if u = 0 then 1 else 2
      if s = b ∧ sw = true ∧ sc = false ∧ (u = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ u ∧ u < v) then
        (s, f + a + f1 + f2, d + (v - a) + s1 + s2, w + (v - u),
         be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
    | _, _ => []) []
  let g q := (ev (E q)).headD (false, 0, 0, 0, 0, 0); let U k := univ.filter (P · = k)
  let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (g (s, i, k)).2.1) + m k
  let sr := d0 + (∑ s, e0 s) + ∑ u, di u; let K s := k0 s + ∑ u, ek s u
  let D s (i : Fin (n + 3)) : ℕ := Fin.cases (3 + d0 + e0 s + k0 s) (fun u => 2 + di u + (if u = j !s then e0 !s else 0) + ek s u) i
  let W s := (List.ofFn (fun i => D s i + ∑ k, (g (s, i, k)).2.2.2.1) : S)
  let dS := ∑ q, (g q).2.2.1
  (∀ q, (ev (E q)).length = 1 ∧ (g q).1 = q.1) →
  ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) → (0 < e0 true → 0 < e0 false → j true ≠ j false) →
  (∀ s u, (g (s, u.succ, P u + 2)).2.1 = 0) → (∑ k, m k) = ∑ s, K s →
  (∀ k, (∑ u ∈ U k, ∑ s, ek s u) ≤ m k + m (k + 1)) →
  ∃ x y z : Perm (Fin ((∑ k, F k) + sr + dS)),
    fullCycleType x = F 0 ::ₘ F 1 ::ₘ F 2 ::ₘ replicate (sr + dS) 1 ∧
    fullCycleType y = W true + (∑ q, (g q).2.2.2.2.1) + replicate (K false) 1 ∧
    fullCycleType z = W false + (∑ q, (g q).2.2.2.2.2) + replicate (K true) 1 ∧
    x * y * z = 1 ∧ Transitive x y z

/-- Universal F3-A low-regime Dm <= 2 theta-certificate producer. -/
def H3 : Prop :=
  ∀ (n p q t sr b₁ c₁ : ℕ) (D : Bool → Fin (n + 3) → ℕ) (O : Bool → Fin (n + 3) → List ℕ),
  let M := n + 3; let df s := ∑ i, (O s i).sum
  2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → M + 1 ≤ t → M ≤ p + q - 2 → 1 ≤ b₁ → 1 ≤ c₁ →
  (∀ s i, 2 ≤ D s i ∧ ∀ x ∈ O s i, 1 ≤ x ∧ x ≤ 2) →
  (∀ s (i j : Fin M), i < j → D s i > D s j ∨ D s i = D s j ∧ (O s i).sum ≥ (O s j).sum) →
  (∀ s, 3 ≤ D s 0) → (∑ i, D true i) = 2 * M + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
  p + q + t = 2 * M + 1 + df true + df false + b₁ + c₁ → sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
  (∀ s i, D s i = 2 → 2 * (O s i).sum ≤ df s + 2) →
  ((∃ s, ∀ i, D s i = 2 → (O s i).count 1 = 0 → O s i = []) ∨ D true 0 ≤ 4 ∨ D false 0 ≤ 4) →
  (df true + df false = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
  ¬((∀ s i, D s i = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
  (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ M = 3) →
  ∃ (π : Bool → Perm (Fin M)) (d0 : ℕ) (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ)
    (j : Bool → Fin (n + 2)) (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ)
    (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin M → List (Fin 3)),
    let U k := univ.filter (P · = k); let o s i := O s (π s i); let d s i := D s (π s i)
    let F k := (U k).card + (U (k + 2)).card + 1 + (∑ s, ∑ i, (((o s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
    (∀ s i, (tg s i).length = (o s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
    (0 < e0 true → 0 < e0 false → j true ≠ j false) ∧ d0 + e0 true + e0 false + (∑ u, di u) = sr ∧
    k0 true + (∑ u, ek true u) = c₁ ∧ k0 false + (∑ u, ek false u) = b₁ ∧ (∀ s, 3 + d0 + e0 s + k0 s = d s 0) ∧
    (∀ s u, 2 + di u + (if u = j !s then e0 !s else 0) + ek s u = d s u.succ) ∧
    (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
    ∀ k, (∑ u ∈ U k, (ek true u + ek false u)) ≤ m k + m (k + 1)

/-- Low-regime theta-certificate producer for F3-A famII3 / fam3 Dm >= 3 terminal states. -/
def H4 : Prop :=
 ∀ (n p q t s b c k : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
 let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
 let v i:=((O i).filter (2≤·)).sum; let dc:=(∑ i, min (B i-2) (C i-2))-1
 2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→3≤k→
 (∀ i, 3≤B i∧2≤C i∧∀ x ∈ O i, 1≤x∧x≤k)→3≤C 0→
 (∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
 (∀ i, C i=2→O i=[])→
 (∀ i, a 0<a i→B 0≤B i+C (Fin.last N))→(∀ i, O i≠[]→C 0≤C i+B (Fin.last N))→
 (∃ i, k≤v i)→
 ((4≤b+c∧∃ w, k-2≤a w)∨
  (k=3∧4≤b∧4≤c∧(∀ i, 3≤C i)∧(∀ i, a i=0)∧5≤B 0∧(∀ i, 0<v i→4≤C i)∧
   ((B 0≤8∨∀ i, 5≤B i)∧C 0≤8∧13≤b+c)∧s≤dc))→
 (∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→p+q+t=2*M+1+A+F+b+c→
 s+3≤M+c→3+s+A≤M+b→(s≤dc∨M=3)→
 ∃ (π σ:Perm (Fin M)) (d eb ec gb gc:ℕ) (m:Fin 3→ℕ) (jb jc:Fin N) (r hb hc:Fin N→ℕ) (P:Fin N→Fin 3) (Q:Fin M→Fin 3→ℕ) (T:Fin M→Fin 3→List ℕ),
  let S x:=univ.filter (P ·=x); let K x:=(S x).card+(S (x+2)).card+1+(∑ i, (Q i x+(T i x).sum))+m x
  (∀ i, (∑ x:Fin 3, Q i x)=a (π i)∧(T i 0++T i 1++T i 2).Perm (O (σ i)))∧(d=0∨∃ x, S x=∅)∧
  (0<eb→0<ec→jb≠jc)∧d+eb+ec+∑ x, r x=s∧gb+∑ x, hb x=c∧gc+∑ x, hc x=b∧
  3+d+eb+gb=B (π 0)∧3+d+ec+gc=C (σ 0)∧
  (∀ x, 2+r x+(if x=jc then ec else 0)+hb x=B (π x.succ)∧
   2+r x+(if x=jb then eb else 0)+hc x=C (σ x.succ)∧Q x.succ (P x+2)=0∧T x.succ (P x+2)=[])∧
  (∑ x, m x)=b+c∧K 0=t∧K 1=p∧K 2=q∧∀ x, (∑ y∈S x, (hb y+hc y))≤ m x+m (x+1)

section

private lemma s5_zip_map_df_sum (ops : List S5Op) (tg : List (Fin 3)) (hlen : tg.length = ops.length) (k : Fin 3) :
    (((ops.map s5OpDF).zip tg).map (fun z => if z.2 = k then z.1 else 0)).sum =
    ((ops.zip tg).map (fun z => if z.2 = k then s5OpDF z.1 else 0)).sum := by
  induction ops generalizing tg with
  | nil => simp
  | cons op tl ih =>
    cases tg with
    | nil => simp at hlen
    | cons f ftl =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih ftl hlen]

private lemma s5_zip_filter_nil_of_ne (ops : List S5Op) (tg : List (Fin 3)) (k : Fin 3)
    (hne : ∀ f ∈ tg, f ≠ k) :
    ((ops.zip tg).filter (fun z => decide (z.2 = k))).map Prod.fst = [] := by
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro z hz
  have h2 : z.2 ∈ tg := List.of_mem_zip hz |>.2
  simp [hne z.2 h2]

private lemma s5_call_H4_from_tg [Fact H2] {n d p q t sr b₁ c₁ d0 : ℕ}
    (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ) (j : Bool → Fin (n + 2))
    (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3)
    (B C : Fin (n + 3) → S5Item)
    (hB_v : ∀ i, (B i).valid true) (hC_v : ∀ i, (C i).valid false)
    (tg : Bool → Fin (n + 3) → List (Fin 3))
    (htg_len : ∀ s i, (tg s i).length = ((if s then B i else C i).ops).length)
    (hd0 : (univ.filter (P · = 0)).card = 0 ∨ (univ.filter (P · = 1)).card = 0 ∨
      (univ.filter (P · = 2)).card = 0 ∨ d0 = 0)
    (hj : 0 < e0 true → 0 < e0 false → j true ≠ j false)
    (hsr : d0 + e0 true + e0 false + ∑ u, di u = sr)
    (hk_t : k0 true + ∑ u, ek true u = c₁) (hk_f : k0 false + ∑ u, ek false u = b₁)
    (hdeg0 : ∀ s, 3 + d0 + e0 s + k0 s = (if s then B 0 else C 0).deg)
    (hdegI : ∀ s (u : Fin (n + 2)),
      2 + di u + (if u = j !s then e0 !s else 0) + ek s u = (if s then B u.succ else C u.succ).deg)
    (hforb : ∀ s (u : Fin (n + 2)), ∀ f ∈ tg s u.succ, f ≠ P u + 2)
    (hm : ∑ k, m k = b₁ + c₁)
    (hF0 : (univ.filter (P · = 0)).card + (univ.filter (P · = 2)).card + 1 +
      (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map s5OpDF).zip (tg s i)).map (fun z => if z.2 = 0 then z.1 else 0)).sum) + m 0 = t)
    (hF1 : (univ.filter (P · = 1)).card + (univ.filter (P · = 0)).card + 1 +
      (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map s5OpDF).zip (tg s i)).map (fun z => if z.2 = 1 then z.1 else 0)).sum) + m 1 = p)
    (hF2 : (univ.filter (P · = 2)).card + (univ.filter (P · = 1)).card + 1 +
      (∑ s : Bool, ∑ i, ((((if s then B i else C i).ops.map s5OpDF).zip (tg s i)).map (fun z => if z.2 = 2 then z.1 else 0)).sum) + m 2 = q)
    (hW : ∀ k, (∑ u ∈ univ.filter (P · = k), (ek true u + ek false u)) ≤ m k + m (k + 1))
    (hd : d = p + q + t + sr + (∑ i, (B i).ds) + (∑ i, (C i).ds)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + (∑ i, (B i).ds) + (∑ i, (C i).ds)) 1 ∧
      fullCycleType y = (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) +
        (∑ i, (B i).bExt) + (∑ i, (C i).bExt) + replicate b₁ 1 ∧
      fullCycleType z = (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) +
        (∑ i, (B i).cExt) + (∑ i, (C i).cExt) + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hH4 : H2 := Fact.out
  dsimp only [H2] at hH4
  let it (s : Bool) (i : Fin (n + 3)) : S5Item := if s then B i else C i
  let tagged (s : Bool) (i : Fin (n + 3)) : List (S5Op × Fin 3) := (it s i).ops.zip (tg s i)
  let part (s : Bool) (i : Fin (n + 3)) (k : Fin 3) : List S5Op :=
    ((tagged s i).filter (fun z => decide (z.2 = k))).map Prod.fst
  let E : Bool × Fin (n + 3) × Fin 3 → List (Bool × ℕ × ℕ) := fun q => s5OpsEnc q.1 (part q.1 q.2.1 q.2.2)
  have hit_v : ∀ s i, s5OpsValid s (tagged s i |>.map Prod.fst) := fun s i => by
    have hmap : (tagged s i).map Prod.fst = (it s i).ops :=
      List.map_fst_zip (le_of_eq (htg_len s i).symm)
    rw [hmap]; cases s
    · exact (hC_v i).2
    · exact (hB_v i).2
  have hpart_props : ∀ s i,
      (∀ k, s5OpsValid s (part s i k)) ∧
      (∀ k, s5OpsDF (part s i k) = (((it s i).ops.map s5OpDF).zip (tg s i) |>.map (fun z => if z.2 = k then z.1 else 0)).sum) ∧
      (∑ k : Fin 3, s5OpsDS (part s i k)) = (it s i).ds ∧
      (∑ k : Fin 3, s5OpsDBW (part s i k)) = (it s i).dbw ∧
      (∑ k : Fin 3, s5OpsDBC (part s i k)) = (it s i).dbc ∧
      (∑ k : Fin 3, s5OpsBExt (part s i k)) = (it s i).bExt ∧
      (∑ k : Fin 3, s5OpsCExt (part s i k)) = (it s i).cExt := fun s i => by
    have hp := s5Ops_filter_fin3_props s (tagged s i) (hit_v s i)
    have hmap : (tagged s i).map Prod.fst = (it s i).ops :=
      List.map_fst_zip (le_of_eq (htg_len s i).symm)
    refine ⟨hp.1, fun k => ?_, by simpa [S5Item.ds, hmap] using hp.2.2.1,
      by simpa [S5Item.dbw, hmap] using hp.2.2.2.1,
      by simpa [S5Item.dbc, hmap] using hp.2.2.2.2.1,
      by simpa [S5Item.bExt, hmap] using hp.2.2.2.2.2.1,
      by simpa [S5Item.cExt, hmap] using hp.2.2.2.2.2.2⟩
    rw [hp.2.1 k, s5_zip_map_df_sum (it s i).ops (tg s i) (htg_len s i) k]
  have hev : ∀ q : Bool × Fin (n + 3) × Fin 3,
      (E q).foldl s5EvStep [] =
        [(q.1, s5OpsDF (part q.1 q.2.1 q.2.2), s5OpsDS (part q.1 q.2.1 q.2.2),
          if q.1 then s5OpsDBW (part q.1 q.2.1 q.2.2) else s5OpsDBC (part q.1 q.2.1 q.2.2),
          s5OpsBExt (part q.1 q.2.1 q.2.2), s5OpsCExt (part q.1 q.2.1 q.2.2))] := fun q =>
    s5OpsEnc_eval q.1 (part q.1 q.2.1 q.2.2) ((hpart_props q.1 q.2.1).1 q.2.2)
  let P_H4 (f : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) : Prop :=
    (∀ q, ((E q).foldl f []).length = 1 ∧ ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).1 = q.1) →
    ((univ.filter (P · = 0)).card = 0 ∨ (univ.filter (P · = 1)).card = 0 ∨ (univ.filter (P · = 2)).card = 0 ∨ d0 = 0) →
    (0 < e0 true → 0 < e0 false → j true ≠ j false) →
    (∀ s u, ((E (s, u.succ, P u + 2)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1 = 0) →
    (∑ k, m k) = ∑ s, (k0 s + ∑ u, ek s u) →
    (∀ k, (∑ u ∈ univ.filter (P · = k), ∑ s, ek s u) ≤ m k + m (k + 1)) →
    ∃ x y z : Perm (Fin ((∑ k, ((univ.filter (P · = k)).card + (univ.filter (P · = k + 2)).card + 1 +
        (∑ s, ∑ i, ((E (s, i, k)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m k)) +
        (d0 + (∑ s, e0 s) + ∑ u, di u) +
        (∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1))),
      fullCycleType x =
        ((univ.filter (P · = 0)).card + (univ.filter (P · = (0 : Fin 3) + 2)).card + 1 +
          (∑ s, ∑ i, ((E (s, i, 0)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m 0) ::ₘ
        ((univ.filter (P · = 1)).card + (univ.filter (P · = (1 : Fin 3) + 2)).card + 1 +
          (∑ s, ∑ i, ((E (s, i, 1)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m 1) ::ₘ
        ((univ.filter (P · = 2)).card + (univ.filter (P · = (2 : Fin 3) + 2)).card + 1 +
          (∑ s, ∑ i, ((E (s, i, 2)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m 2) ::ₘ
        replicate ((d0 + (∑ s, e0 s) + ∑ u, di u) + ∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) 1 ∧
      fullCycleType y =
        (List.ofFn (fun i => Fin.cases (motive := fun _ => ℕ) (3 + d0 + e0 true + k0 true)
            (fun u => 2 + di u + (if u = j !true then e0 !true else 0) + ek true u) i +
            ∑ k, ((E (true, i, k)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
          (∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.1) + replicate (k0 false + ∑ u, ek false u) 1 ∧
      fullCycleType z =
        (List.ofFn (fun i => Fin.cases (motive := fun _ => ℕ) (3 + d0 + e0 false + k0 false)
            (fun u => 2 + di u + (if u = j !false then e0 !false else 0) + ek false u) i +
            ∑ k, ((E (false, i, k)).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
          (∑ q, ((E q).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.2) + replicate (k0 true + ∑ u, ek true u) 1 ∧
      x * y * z = 1 ∧ Transitive x y z
  have hH4' : P_H4 s5EvStep := by
    have htr : ∀ f, f = s5EvStep → P_H4 f → P_H4 s5EvStep := fun f hf => by subst hf; exact id
    refine htr _ ?_ (hH4 n d0 e0 k0 m j di ek P E)
    funext st c
    rcases c with ⟨b, _ | x, _ | y⟩ <;>
    rcases st with _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
    rfl
  dsimp only [P_H4] at hH4'
  simp only [hev, List.length_singleton, List.headD_cons, true_and] at hH4'
  have hsr_eq : d0 + (∑ s : Bool, e0 s) + ∑ u, di u = sr := by
    rw [Fintype.sum_bool]; clear * - hsr; omega
  have hsum_K : (∑ s : Bool, (k0 s + ∑ u, ek s u)) = b₁ + c₁ := by
    rw [Fintype.sum_bool, hk_t, hk_f]; omega
  have hforb' : ∀ s (u : Fin (n + 2)), s5OpsDF (part s u.succ (P u + 2)) = 0 := fun s u => by
    have hnil := s5_zip_filter_nil_of_ne (it s u.succ).ops (tg s u.succ) (P u + 2) (hforb s u)
    change s5OpsDF (((tagged s u.succ).filter (fun z => decide (z.2 = P u + 2))).map Prod.fst) = 0
    rw [hnil]; rfl
  have hW' : ∀ k, (∑ u ∈ univ.filter (P · = k), ∑ s : Bool, ek s u) ≤ m k + m (k + 1) := fun k => by
    have h1 : ∀ u, (∑ s : Bool, ek s u) = ek true u + ek false u := fun u => Fintype.sum_bool _
    simpa [h1] using hW k
  rcases hH4' (fun _ => trivial) hd0 hj hforb' (by rw [hm, hsum_K]) hW' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  have hFk : ∀ k : Fin 3, (∑ s : Bool, ∑ i : Fin (n + 3), s5OpsDF (part s i k)) =
      ∑ s : Bool, ∑ i : Fin (n + 3), ((((if s then B i else C i).ops.map s5OpDF).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum :=
    fun k => Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i _ => (hpart_props s i).2.1 k))
  have hF0' : (univ.filter (P · = 0)).card + (univ.filter (P · = (0 : Fin 3) + 2)).card + 1 +
      (∑ s, ∑ i, s5OpsDF (part s i 0)) + m 0 = t := by
    rw [hFk 0]; exact hF0
  have hF1' : (univ.filter (P · = 1)).card + (univ.filter (P · = (1 : Fin 3) + 2)).card + 1 +
      (∑ s, ∑ i, s5OpsDF (part s i 1)) + m 1 = p := by
    rw [hFk 1]; simpa using hF1
  have hF2' : (univ.filter (P · = 2)).card + (univ.filter (P · = (2 : Fin 3) + 2)).card + 1 +
      (∑ s, ∑ i, s5OpsDF (part s i 2)) + m 2 = q := by
    rw [hFk 2]; simpa using hF2
  have hdS_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, s5OpsDS (part q.1 q.2.1 q.2.2)) =
      (∑ i, (B i).ds) + (∑ i, (C i).ds) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.1)
    · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.1)
  have hD_eq : ∀ s (i : Fin (n + 3)),
      Fin.cases (motive := fun _ => ℕ) (3 + d0 + e0 s + k0 s)
        (fun u => 2 + di u + (if u = j !s then e0 !s else 0) + ek s u) i = (it s i).deg := fun s i => by
    refine Fin.cases ?_ ?_ i
    · simpa using hdeg0 s
    · intro u; simpa using hdegI s u
  have hbExt_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, s5OpsBExt (part q.1 q.2.1 q.2.2)) =
      (∑ i, (B i).bExt) + (∑ i, (C i).bExt) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.2.2.2.1)
    · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.2.2.2.1)
  have hcExt_eq : (∑ q : Bool × Fin (n + 3) × Fin 3, s5OpsCExt (part q.1 q.2.1 q.2.2)) =
      (∑ i, (B i).cExt) + (∑ i, (C i).cExt) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => (hpart_props true i).2.2.2.2.2.2)
    · exact Finset.sum_congr rfl (fun i _ => (hpart_props false i).2.2.2.2.2.2)
  have hdim : (∑ k : Fin 3, ((univ.filter (P · = k)).card + (univ.filter (P · = k + 2)).card + 1 +
      (∑ s : Bool, ∑ i : Fin (n + 3), ((E (s, i, k)).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + m k)) +
      (d0 + (∑ s : Bool, e0 s) + ∑ u : Fin (n + 2), di u) +
      (∑ q : Bool × Fin (n + 3) × Fin 3, ((E q).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) = d := by
    simp only [hev, List.headD_cons]
    rw [Fin.sum_univ_three, hF0', hF1', hF2', hsr_eq, hdS_eq]; clear * - hd; omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hF0', hF1', hF2', hsr_eq, hdS_eq, add_assoc]
  · rw [hy, hbExt_eq, hk_f, add_assoc _ (∑ i, (B i).bExt)]
    congr 3; congr 1; funext i
    rw [hD_eq true i]; simp only [↓reduceIte]
    exact congrArg ((B i).deg + ·) (hpart_props true i).2.2.2.1
  · rw [hz, hcExt_eq, hk_t, add_assoc _ (∑ i, (B i).cExt)]
    congr 3; congr 1; funext i
    rw [hD_eq false i]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg ((C i).deg + ·) (hpart_props false i).2.2.2.2.1

variable [Fact H1] [Fact H2] [Fact H3]

omit [Fact H2] [Fact H3] in
private lemma s5_originA_hi_regime_close {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(s5_lt0 hbfl hM3)).deg = 3 ∧ (cf[0]'(s5_lt0 hcfl hM3)).deg = 3))
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hH1 : H1 := Fact.out
  dsimp only [H1] at hH1
  set n := M - 3
  have hn3 : n + 3 = M := by clear * - hM3; omega
  let it (s : Bool) (i : Fin (n + 3)) : S5Item :=
    if s then bf[i.val]'(by clear * - hbfl hn3 i; omega) else cf[i.val]'(by clear * - hcfl hn3 i; omega)
  let D (s : Bool) (i : Fin (n + 3)) : ℕ := (it s i).deg
  let E (s : Bool) (i : Fin (n + 3)) : List (Bool × ℕ × ℕ) := s5OpsEnc s (it s i).ops
  have hit_v : ∀ s i, (it s i).valid s := fun s i => by
    cases s
    · exact hcf_all _ (List.getElem_mem _)
    · exact hbf_all _ (List.getElem_mem _)
  have hev : ∀ s i, (E s i).foldl s5EvStep [] =
      [(s, (it s i).dF, (it s i).ds, if s then (it s i).dbw else (it s i).dbc, (it s i).bExt, (it s i).cExt)] :=
    fun s i => s5OpsEnc_eval s (it s i).ops (hit_v s i).2
  let P_H1 (f : List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) : Prop :=
    2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → ¬(n + 3 + 1 ≤ t ∧ n + 3 ≤ p + q - 2) → 1 ≤ b₁ → 1 ≤ c₁ →
    (∀ s i, 2 ≤ D s i ∧ ((E s i).foldl f []).length = 1 ∧ ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).1 = s) →
    (∀ s (i j : Fin (n + 3)), i < j → D s i > D s j ∨ D s i = D s j ∧ ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1 ≥ ((E s j).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) →
    (∀ s, 3 ≤ D s 0) →
    ((∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) = 0 → ¬(D true 0 = 3 ∧ D false 0 = 3)) →
    (∑ i, D true i) = 2 * (n + 3) + 1 + sr + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
    p + q + t = 2 * (n + 3) + 1 + (∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.1) + b₁ + c₁ →
    sr + 3 ≤ n + 3 + c₁ → sr + 3 ≤ n + 3 + b₁ →
    (sr ≤ (∑ i, min (D true i - 2) (D false i - 2)) - 1 ∨ n + 3 = 3) →
    ∃ x y z : Perm (Fin (p + q + t + sr + ∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + ∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) 1 ∧
      fullCycleType y = (List.ofFn (fun i => D true i + ((E true i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
        (∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.1) + replicate b₁ 1 ∧
      fullCycleType z = (List.ofFn (fun i => D false i + ((E false i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.1) : Multiset ℕ) +
        (∑ s, ∑ i, ((E s i).foldl f [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.2.2.2) + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z
  have hH1' : P_H1 s5EvStep := by
    have htr : ∀ f, f = s5EvStep → P_H1 f → P_H1 s5EvStep := fun f hf => by subst hf; exact id
    refine htr _ ?_ (hH1 n p q t sr b₁ c₁ D E)
    funext st c
    rcases c with ⟨b, _ | x, _ | y⟩ <;>
    rcases st with _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
    rfl
  dsimp only [P_H1] at hH1'
  simp only [hev, List.length_singleton, List.headD_cons, true_and] at hH1'
  have hds_eq : (∑ s : Bool, ∑ i : Fin (n + 3), (it s i).ds) = s5ItemsDS bf + s5ItemsDS cf := by
    rw [Fintype.sum_bool, s5ItemsDS, s5ItemsDS, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm),
      list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
  have hdf_eq : (∑ s : Bool, ∑ i : Fin (n + 3), (it s i).dF) = s5ItemsDF bf + s5ItemsDF cf := by
    rw [Fintype.sum_bool, s5ItemsDF, s5ItemsDF, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm),
      list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
  have hsb_eq : (∑ i : Fin (n + 3), D true i) = (bf.map S5Item.deg).sum := by
    rw [list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
  have hsc_eq : (∑ i : Fin (n + 3), D false i) = (cf.map S5Item.deg).sum := by
    rw [list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
  have hdc_eq : (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 = s5DcapAll bf cf := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, D, it, ite_true, Bool.false_eq_true, ite_false]
    rw [h2] at h1; clear * - h1; omega
  rcases hH1' hp2 hpq hq3 hqt (by rw [hn3]; exact hhi) hb1 hc1
      (fun s i => ⟨(hit_v s i).1, trivial⟩)
      (fun s i j hij => by
        cases s
        · exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij
        · exact List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij)
      (fun s => by cases s; exact hcf0; exact hbf0)
      (by rw [hdf_eq]; exact hnot33_D0)
      (by rw [hsb_eq, hn3]; exact hsum1) (by rw [hsb_eq, hsc_eq]; exact hsum2)
      (by rw [hdf_eq, hn3]; clear * - hsum_f; omega) (by rw [hn3]; exact hsrc) (by rw [hn3]; exact hsrb) (by rw [hdc_eq, hn3]; exact hsr) with
    ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  have hdim : p + q + t + sr + (∑ s : Bool, ∑ i : Fin (n + 3), ((E s i).foldl s5EvStep [] |>.headD (false, 0, 0, 0, 0, 0)).2.2.1) = d := by
    simp only [hev, List.headD_cons]; rw [hds_eq]; clear * - hd; omega
  subst hdim
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hx, hds_eq, add_assoc]
  · rw [hy, Fintype.sum_bool]
    have h1 : (List.ofFn (fun i : Fin (n + 3) => D true i + (if True then (it true i).dbw else (it true i).dbc)) : Multiset ℕ) = s5ItemsWMs bf := by
      simp only [↓reduceIte]; rw [s5ItemsWMs, list_coe_map_eq_ofFn bf (hbfl.trans hn3.symm)]; rfl
    have h2 : (∑ i : Fin (n + 3), (it true i).bExt) = s5ItemsBExt bf := by
      rw [s5ItemsBExt, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have h3 : (∑ i : Fin (n + 3), (it false i).bExt) = s5ItemsBExt cf := by
      rw [s5ItemsBExt, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
    rw [h1, h2, h3, ← add_assoc]
  · rw [hz, Fintype.sum_bool]
    have h1 : (List.ofFn (fun i : Fin (n + 3) => D false i + (if false = true then (it false i).dbw else (it false i).dbc)) : Multiset ℕ) = s5ItemsCMs cf := by
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [s5ItemsCMs, list_coe_map_eq_ofFn cf (hcfl.trans hn3.symm)]; rfl
    have h2 : (∑ i : Fin (n + 3), (it true i).cExt) = s5ItemsCExt bf := by
      rw [s5ItemsCExt, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have h3 : (∑ i : Fin (n + 3), (it false i).cExt) = s5ItemsCExt cf := by
      rw [s5ItemsCExt, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
    rw [h1, h2, h3, ← add_assoc]

private lemma s5_F3A_terminal_Dm2_gen {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
      2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ s5ItemsDF bf + 2)
    (h2D_c2 : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
      2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ s5ItemsDF cf + 2)
    (hdeg2_u1z :
      (∀ it ∈ bf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
      (∀ it ∈ cf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ 4 ∨
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ 4)
    (hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(s5_lt0 hbfl hM3)).deg = 3 ∧ (cf[0]'(s5_lt0 hcfl hM3)).deg = 3))
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  · have hH2 : H3 := Fact.out
    dsimp only [H3] at hH2
    set n := M - 3
    have hn3 : n + 3 = M := by clear * - hM3; omega
    let it (s : Bool) (i : Fin (n + 3)) : S5Item :=
      if s then bf[i.val]'(by clear * - hbfl hn3 i; omega) else cf[i.val]'(by clear * - hcfl hn3 i; omega)
    let D (s : Bool) (i : Fin (n + 3)) : ℕ := (it s i).deg
    let O (s : Bool) (i : Fin (n + 3)) : List ℕ := (it s i).ops.map s5OpDF
    have hO_sum : ∀ s i, (O s i).sum = (it s i).dF := fun s i => by
      have aux : ∀ ops : List S5Op, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
        induction ops with | nil => rfl | cons a r ih => simp [s5OpsDF, ih]
      exact aux (it s i).ops
    have hO_cnt1 : ∀ s i, (O s i).count 1 = (it s i).u1 := fun s i => by
      have aux : ∀ ops : List S5Op, (ops.map s5OpDF).count 1 = (ops.filter (fun op => decide (s5OpDF op = 1))).length := fun ops => by
        induction ops with
        | nil => rfl
        | cons a r ih =>
          simp only [List.map_cons, List.count_cons, List.filter_cons]
          by_cases h1 : s5OpDF a = 1 <;> simp [h1, ih]
      exact aux (it s i).ops
    have hdf_s : ∀ s, (∑ i : Fin (n + 3), (O s i).sum) = if s then s5ItemsDF bf else s5ItemsDF cf := fun s => by
      simp_rw [hO_sum]; cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      · rw [s5ItemsDF, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
      · rw [s5ItemsDF, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have hsb_eq : (∑ i : Fin (n + 3), D true i) = (bf.map S5Item.deg).sum := by
      rw [list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have hsc_eq : (∑ i : Fin (n + 3), D false i) = (cf.map S5Item.deg).sum := by
      rw [list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
    have hdc_eq : (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 = s5DcapAll bf cf := by
      have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
      have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2) := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
        simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, D, it, ite_true, Bool.false_eq_true, ite_false]
      rw [h2] at h1; clear * - h1; omega
    have hu1z : (∃ s, ∀ i, D s i = 2 → (O s i).count 1 = 0 → O s i = []) ∨ D true 0 ≤ 4 ∨ D false 0 ≤ 4 := by
      rcases hdeg2_u1z with hb | hc | hb4 | hc4
      · left; exact ⟨true, fun i h2 hc0 => by
          have h0 := hb _ (List.getElem_mem _) h2 (by change (it true i).u1 = 0; rw [← hO_cnt1 true i]; exact hc0)
          change (it true i).dF = 0 at h0
          rw [← hO_sum true i] at h0
          cases hops : (it true i).ops with
          | nil => simp [O, hops]
          | cons op tl =>
            have hge := s5Op_df_ge1_4 op
            simp [O, hops] at h0; omega⟩
      · left; exact ⟨false, fun i h2 hc0 => by
          have h0 := hc _ (List.getElem_mem _) h2 (by change (it false i).u1 = 0; rw [← hO_cnt1 false i]; exact hc0)
          change (it false i).dF = 0 at h0
          rw [← hO_sum false i] at h0
          cases hops : (it false i).ops with
          | nil => simp [O, hops]
          | cons op tl =>
            have hge := s5Op_df_ge1_4 op
            simp [O, hops] at h0; omega⟩
      · exact Or.inr (Or.inl hb4)
      · exact Or.inr (Or.inr hc4)
    have hna3' : ¬((∀ s i, D s i = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨hall, hsr', hb1', hc1'⟩
      refine hna3 ⟨fun x hx => ?_, fun x hx => ?_, hsr', hb1', hc1'⟩
      · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        exact hall true ⟨i, by clear * - hi hbfl hn3; omega⟩
      · rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
        exact hall false ⟨i, by clear * - hi hcfl hn3; omega⟩
    specialize hH2 n p q t sr b₁ c₁ D O
    simp only [hn3] at hH2
    rcases hH2 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1
        (fun s i => by
          cases s
          · refine ⟨(hcf_all _ (List.getElem_mem _)).1, fun x hx => ?_⟩
            rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
            exact ⟨s5Op_df_ge1_4 op, h2_c _ (List.getElem_mem _) op hop⟩
          · refine ⟨(hbf_all _ (List.getElem_mem _)).1, fun x hx => ?_⟩
            rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
            exact ⟨s5Op_df_ge1_4 op, h2_b _ (List.getElem_mem _) op hop⟩)
        (fun s i j hij => by
          simp_rw [hO_sum]; cases s
          · exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij
          · exact List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij)
        (fun s => by cases s; exact hcf0; exact hbf0)
        (by rw [hsb_eq]; exact hsum1) (by rw [hsb_eq, hsc_eq]; exact hsum2)
        (by rw [hdf_s true, hdf_s false]; exact hsum_f) hsrc hsrb
        (fun s i h2 => by
          rw [hO_sum, hdf_s s]; cases s
          · exact h2D_c2 i.val (by clear * - hn3 i; omega) h2
          · exact h2D_b2 i.val (by clear * - hn3 i; omega) h2)
        hu1z (by rw [hdf_s true, hdf_s false]; exact hnot33_D0) hna3' (by rw [hdc_eq]; exact hsr) with
      ⟨π, d0, e0, k0, m, j, di, ek, P, tg,
       htg_len, hd0, hj, hsr_eq, hk_t, hk_f, hdeg0, hdegI, hforb, hm, hF0, hF1, hF2, hW⟩
    let B : Fin (n + 3) → S5Item := fun i => it true (π true i)
    let C : Fin (n + 3) → S5Item := fun i => it false (π false i)
    have hB_ds : (∑ i, (B i).ds) = s5ItemsDS bf := by
      dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).ds), s5ItemsDS, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have hC_ds : (∑ i, (C i).ds) = s5ItemsDS cf := by
      dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).ds), s5ItemsDS, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
    have hres := s5_call_H4_from_tg (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr)
      (b₁ := b₁) (c₁ := c₁) (d0 := d0) e0 k0 m j di ek P B C
      (fun i => hbf_all _ (List.getElem_mem _)) (fun i => hcf_all _ (List.getElem_mem _)) tg
      (fun s i => by have h := htg_len s i; cases s <;> simpa [B, C, O] using h)
      hd0 hj hsr_eq hk_t hk_f
      (fun s => by have h := hdeg0 s; cases s <;> simpa [B, C, D] using h)
      (fun s u => by have h := hdegI s u; cases s <;> simpa [B, C, D] using h)
      hforb hm (by simpa [B, C, O] using hF0) (by simpa [B, C, O] using hF1) (by simpa [B, C, O] using hF2)
      hW (by rw [hB_ds, hC_ds]; exact hd)
    have hBy : (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) = s5ItemsWMs bf := by
      dsimp only [B]; rw [list_ofFn_comp_perm (π true) (fun i => (it true i).deg + (it true i).dbw), s5ItemsWMs, list_coe_map_eq_ofFn bf (hbfl.trans hn3.symm)]; rfl
    have hCz : (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) = s5ItemsCMs cf := by
      dsimp only [C]; rw [list_ofFn_comp_perm (π false) (fun i => (it false i).deg + (it false i).dbc), s5ItemsCMs, list_coe_map_eq_ofFn cf (hcfl.trans hn3.symm)]; rfl
    have hBbe : (∑ i, (B i).bExt) = s5ItemsBExt bf := by
      dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).bExt), s5ItemsBExt, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have hCbe : (∑ i, (C i).bExt) = s5ItemsBExt cf := by
      dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).bExt), s5ItemsBExt, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
    have hBce : (∑ i, (B i).cExt) = s5ItemsCExt bf := by
      dsimp only [B]; rw [Equiv.sum_comp (π true) (fun i => (it true i).cExt), s5ItemsCExt, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]; rfl
    have hCce : (∑ i, (C i).cExt) = s5ItemsCExt cf := by
      dsimp only [C]; rw [Equiv.sum_comp (π false) (fun i => (it false i).cExt), s5ItemsCExt, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]; rfl
    rw [hB_ds, hC_ds, hBy, hCz, hBbe, hCbe, hBce, hCce] at hres
    exact hres
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 hnot33_D0 hsum1 hsum2 hsum_f hsrc hsrb hsr hd

private lemma s5_F3A_terminal_Dm2 {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hdeg2_side :
      ((∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
          2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ s5ItemsDF bf + 2) ∧
        (∀ it ∈ cf, it.deg = 2 → it.dF = 0)) ∨
      ((∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
          2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ s5ItemsDF cf + 2) ∧
        (∀ it ∈ bf, it.deg = 2 → it.dF = 0)))
    (hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(s5_lt0 hbfl hM3)).deg = 3 ∧ (cf[0]'(s5_lt0 hcfl hM3)).deg = 3))
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hdeg2_side with ⟨hb2, hc0⟩ | ⟨hc2, hb0⟩
  · exact s5_F3A_terminal_Dm2_gen hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb hb2
      (fun i hi h2 => by rw [hc0 _ (List.getElem_mem _) h2]; omega)
      (Or.inr (Or.inl (fun it hit h2 _ => hc0 it hit h2))) hnot33_D0 hna3 hsr hd
  · exact s5_F3A_terminal_Dm2_gen hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb
      (fun i hi h2 => by rw [hb0 _ (List.getElem_mem _) h2]; omega) hc2
      (Or.inl (fun it hit h2 _ => hb0 it hit h2)) hnot33_D0 hna3 hsr hd



end

private lemma list_perm_pullback_tags_h2 {α β : Type*} [DecidableEq β]
    (ops : List α) (f : α → ℕ) (L : List (ℕ × β))
    (hp : (L.map Prod.fst).Perm (ops.map f)) :
    ∃ tg : List β, tg.length = ops.length ∧ ((ops.map f).zip tg).Perm L := by
  induction ops generalizing L with
  | nil =>
    have hL : L = [] := List.map_eq_nil_iff.mp (List.Perm.nil_eq hp.symm).symm
    subst hL; exact ⟨[], rfl, List.Perm.refl _⟩
  | cons op tl ih =>
    have hmem : f op ∈ L.map Prod.fst := hp.mem_iff.mpr (by simp)
    rcases List.mem_map.mp hmem with ⟨⟨w, b⟩, hwb, hw⟩
    dsimp only at hw; subst hw
    have hpe : ((f op, b) :: L.erase (f op, b)).Perm L := (List.perm_cons_erase hwb).symm
    have hp' : ((L.erase (f op, b)).map Prod.fst).Perm (tl.map f) := by
      have h1 : (f op :: (L.erase (f op, b)).map Prod.fst).Perm (f op :: tl.map f) :=
        (hpe.map Prod.fst).trans hp
      exact h1.cons_inv
    rcases ih (L.erase (f op, b)) hp' with ⟨tg', hlen', hpt'⟩
    exact ⟨b :: tg', by simp [hlen'], by
      simpa only [List.map_cons, List.zip_cons_cons] using (hpt'.cons (f op, b)).trans hpe⟩

private lemma list_zip_ones_sum_h2 {β : Type*} [DecidableEq β] (xs : List ℕ) (tg : List β)
    (hlen : xs.length = tg.length) (h1 : ∀ x ∈ xs, x = 1) (k : β) :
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

private lemma list_fin3_rep_count_h2 (q : Fin 3 → ℕ) (k : Fin 3) :
    (List.replicate (q 0) (0 : Fin 3) ++ List.replicate (q 1) 1 ++ List.replicate (q 2) 2).count k = q k := by
  fin_cases k <;> simp [List.count_append, List.count_replicate]

private lemma list_fin3_tag_sum_h2 (T : Fin 3 → List ℕ) (k : Fin 3) :
    (((T 0).map (·, (0 : Fin 3)) ++ (T 1).map (·, 1) ++ (T 2).map (·, 2)).map
      (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum = (T k).sum := by
  have aux : ∀ (a : Fin 3) (L : List ℕ),
      ((L.map (·, a)).map (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum = if a = k then L.sum else 0 := by
    intro a L; induction L with
    | nil => simp
    | cons x tl ih => simp only [List.map_cons, List.sum_cons, ih]; split_ifs <;> simp
  simp only [List.map_append, List.sum_append, aux]
  fin_cases k <;> simp

private lemma s5_realize_dmge3_cert_H2 [Fact H2] {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    (hcert :
      let n := M - 3
      let bi (i : Fin (n + 3)) := bf[i.val]'(by clear * - hbfl hM3 i; omega)
      let ci (i : Fin (n + 3)) := cf[i.val]'(by clear * - hcfl hM3 i; omega)
      ∃ (π σ : Perm (Fin (n + 3))) (d0 eb ec gb gc : ℕ) (m : Fin 3 → ℕ) (jb jc : Fin (n + 2))
        (r hb hc : Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3) (Q : Fin (n + 3) → Fin 3 → ℕ)
        (T : Fin (n + 3) → Fin 3 → List ℕ),
        let S x := univ.filter (P · = x)
        let K x := (S x).card + (S (x + 2)).card + 1 + (∑ i, (Q i x + (T i x).sum)) + m x
        (∀ i, (∑ x : Fin 3, Q i x) = (bi (π i)).dF ∧ (T i 0 ++ T i 1 ++ T i 2).Perm ((ci (σ i)).ops.map s5OpDF)) ∧
        (d0 = 0 ∨ ∃ x, S x = ∅) ∧ (0 < eb → 0 < ec → jb ≠ jc) ∧
        d0 + eb + ec + ∑ x, r x = sr ∧ gb + ∑ x, hb x = c₁ ∧ gc + ∑ x, hc x = b₁ ∧
        3 + d0 + eb + gb = (bi (π 0)).deg ∧ 3 + d0 + ec + gc = (ci (σ 0)).deg ∧
        (∀ x, 2 + r x + (if x = jc then ec else 0) + hb x = (bi (π x.succ)).deg ∧
          2 + r x + (if x = jb then eb else 0) + hc x = (ci (σ x.succ)).deg ∧
          Q x.succ (P x + 2) = 0 ∧ T x.succ (P x + 2) = []) ∧
        (∑ x, m x) = b₁ + c₁ ∧ K 0 = t ∧ K 1 = p ∧ K 2 = q ∧
        ∀ x, (∑ y ∈ S x, (hb y + hc y)) ≤ m x + m (x + 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  set n := M - 3
  have hn3 : n + 3 = M := by clear * - hM3; omega
  let bi (i : Fin (n + 3)) : S5Item := bf[i.val]'(by clear * - hbfl hn3 i; omega)
  let ci (i : Fin (n + 3)) : S5Item := cf[i.val]'(by clear * - hcfl hn3 i; omega)
  have hbf_len_eq : ∀ i, (bi i).ops.length = (bi i).dF := fun i => by
    have h1 := hbf_op1 (bi i) (List.getElem_mem _)
    have aux : ∀ ops, (∀ op ∈ ops, s5OpDF op = 1) → ops.length = s5OpsDF ops := fun ops h => by
      induction ops with | nil => rfl | cons op tl ih =>
        simp only [List.length_cons, s5OpsDF, h op (by simp), ih (fun q hq => h q (by simp [hq]))]; exact Nat.add_comm _ 1
    exact aux (bi i).ops h1
  rcases hcert with ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T,
    hQT, hd0, hj, hsr_eq, hkb, hkc, hB0, hC0, hI, hm, hK0, hK1, hK2, hW⟩
  have htg_c : ∀ i : Fin (n + 3), ∃ tg : List (Fin 3),
      tg.length = (ci (σ i)).ops.length ∧
      (((ci (σ i)).ops.map s5OpDF).zip tg).Perm
        ((T i 0).map (·, (0 : Fin 3)) ++ (T i 1).map (·, 1) ++ (T i 2).map (·, 2)) := fun i => by
    refine list_perm_pullback_tags_h2 (ci (σ i)).ops s5OpDF _ ?_
    have hmap : (((T i 0).map (·, (0 : Fin 3)) ++ (T i 1).map (·, 1) ++ (T i 2).map (·, 2)).map Prod.fst) =
        T i 0 ++ T i 1 ++ T i 2 := by simp [List.map_append, List.map_map, Function.comp_def]
    rw [hmap]; exact (hQT i).2
  choose tgc htgc_len htgc_perm using htg_c
  let tgb (i : Fin (n + 3)) : List (Fin 3) :=
    List.replicate (Q i 0) 0 ++ List.replicate (Q i 1) 1 ++ List.replicate (Q i 2) 2
  let tg (s : Bool) (i : Fin (n + 3)) : List (Fin 3) := if s then tgb i else tgc i
  let e0 : Bool → ℕ := fun s => if s then eb else ec
  let k0 : Bool → ℕ := fun s => if s then gb else gc
  let j : Bool → Fin (n + 2) := fun s => if s then jb else jc
  let ek : Bool → Fin (n + 2) → ℕ := fun s x => if s then hb x else hc x
  let Bp (i : Fin (n + 3)) : S5Item := bi (π i)
  let Cp (i : Fin (n + 3)) : S5Item := ci (σ i)
  have htgb_len : ∀ i, (tgb i).length = (Bp i).ops.length := fun i => by
    have h1 : (tgb i).length = ∑ x : Fin 3, Q i x := by
      simp only [tgb, List.length_append, List.length_replicate, Fin.sum_univ_three]
    rw [h1, (hQT i).1, ← hbf_len_eq (π i)]
  have htgb_sum : ∀ i (k : Fin 3),
      ((((Bp i).ops.map s5OpDF).zip (tgb i)).map (fun z => if z.2 = k then z.1 else 0)).sum = Q i k := fun i k => by
    rw [list_zip_ones_sum_h2 _ _ (by simp [htgb_len i]) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hbf_op1 _ (List.getElem_mem _) op hop) k]
    exact list_fin3_rep_count_h2 (Q i) k
  have htgc_sum : ∀ i (k : Fin 3),
      ((((Cp i).ops.map s5OpDF).zip (tgc i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k => by
    rw [((htgc_perm i).map (fun z => if z.2 = k then z.1 else 0)).sum_eq]
    exact list_fin3_tag_sum_h2 (T i) k
  have hsum_face : ∀ k : Fin 3,
      (∑ s : Bool, ∑ i : Fin (n + 3), ((((if s then Bp i else Cp i).ops.map s5OpDF).zip (tg s i)).map
        (fun z => if z.2 = k then z.1 else 0)).sum) = ∑ i : Fin (n + 3), (Q i k + (T i k).sum) := fun k => by
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [tg, ite_true, Bool.false_eq_true, ite_false, htgb_sum i k, htgc_sum i k]
  have hBp_ds : (∑ i, (Bp i).ds) = s5ItemsDS bf := by
    dsimp only [Bp]; rw [Equiv.sum_comp π (fun i => (bi i).ds), s5ItemsDS, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
  have hCp_ds : (∑ i, (Cp i).ds) = s5ItemsDS cf := by
    dsimp only [Cp]; rw [Equiv.sum_comp σ (fun i => (ci i).ds), s5ItemsDS, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
  have hres := s5_call_H4_from_tg (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr) (b₁ := b₁) (c₁ := c₁) (d0 := d0)
    e0 k0 m j r ek P Bp Cp (fun i => hbf_all _ (List.getElem_mem _)) (fun i => hcf_all _ (List.getElem_mem _)) tg
    (fun s i => by cases s; exact htgc_len i; exact htgb_len i)
    (by rcases hd0 with h0 | ⟨x, hx⟩
        · exact Or.inr (Or.inr (Or.inr h0))
        · fin_cases x
          · exact Or.inl (Finset.card_eq_zero.mpr hx)
          · exact Or.inr (Or.inl (Finset.card_eq_zero.mpr hx))
          · exact Or.inr (Or.inr (Or.inl (Finset.card_eq_zero.mpr hx))))
    hj hsr_eq hkb hkc
    (fun s => by cases s; exact hC0; exact hB0)
    (fun s u => by cases s; exact (hI u).2.1; exact (hI u).1)
    (fun s u f hf => by
      cases s
      · dsimp only [tg] at hf; simp only [Bool.false_eq_true, ite_false] at hf
        have hmem_snd : f ∈ (((Cp u.succ).ops.map s5OpDF).zip (tgc u.succ)).map Prod.snd := by
          rw [List.map_snd_zip (le_of_eq (by simp [Cp, htgc_len u.succ]))]; exact hf
        have hmem_L := ((htgc_perm u.succ).map Prod.snd).mem_iff.mp hmem_snd
        intro heq; subst heq
        have hnil := (hI u).2.2.2
        simp only [List.map_append, List.map_map, Function.comp_def, List.mem_append, List.mem_map] at hmem_L
        rcases hmem_L with (⟨_, hmem, h0⟩ | ⟨_, hmem, h1⟩) | ⟨_, hmem, h2⟩
        · rw [h0, hnil] at hmem; simp at hmem
        · rw [h1, hnil] at hmem; simp at hmem
        · rw [h2, hnil] at hmem; simp at hmem
      · dsimp only [tg] at hf; simp only [ite_true] at hf
        intro heq; subst heq
        have hpos := List.count_pos_iff.mpr hf
        rw [list_fin3_rep_count_h2 (Q u.succ), (hI u).2.2.1] at hpos; clear * - hpos; omega)
    hm (by rw [hsum_face 0]; exact hK0) (by rw [hsum_face 1]; simpa only [Fin.reduceAdd] using hK1) (by rw [hsum_face 2]; simpa only [Fin.reduceAdd] using hK2)
    hW (by rw [hBp_ds, hCp_ds]; exact hd)
  have hBy : (List.ofFn (fun i => (Bp i).deg + (Bp i).dbw) : Multiset ℕ) = s5ItemsWMs bf := by
    dsimp only [Bp]; rw [list_ofFn_comp_perm π (fun i => (bi i).deg + (bi i).dbw), s5ItemsWMs, list_coe_map_eq_ofFn bf (hbfl.trans hn3.symm)]
  have hCz : (List.ofFn (fun i => (Cp i).deg + (Cp i).dbc) : Multiset ℕ) = s5ItemsCMs cf := by
    dsimp only [Cp]; rw [list_ofFn_comp_perm σ (fun i => (ci i).deg + (ci i).dbc), s5ItemsCMs, list_coe_map_eq_ofFn cf (hcfl.trans hn3.symm)]
  have hBbe : (∑ i, (Bp i).bExt) = s5ItemsBExt bf := by
    dsimp only [Bp]; rw [Equiv.sum_comp π (fun i => (bi i).bExt), s5ItemsBExt, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
  have hCbe : (∑ i, (Cp i).bExt) = s5ItemsBExt cf := by
    dsimp only [Cp]; rw [Equiv.sum_comp σ (fun i => (ci i).bExt), s5ItemsBExt, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
  have hBce : (∑ i, (Bp i).cExt) = s5ItemsCExt bf := by
    dsimp only [Bp]; rw [Equiv.sum_comp π (fun i => (bi i).cExt), s5ItemsCExt, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
  have hCce : (∑ i, (Cp i).cExt) = s5ItemsCExt cf := by
    dsimp only [Cp]; rw [Equiv.sum_comp σ (fun i => (ci i).cExt), s5ItemsCExt, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
  rw [hBp_ds, hCp_ds, hBy, hCz, hBbe, hCbe, hBce, hCce] at hres
  exact hres


private lemma s5_call_fam3_dm3_cert [Fact H2] [Fact H4] {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hlow : M + 1 ≤ t ∧ M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf0 : 3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hM3 hbfl; omega)).dF < it.dF →
      (bf[0]'(by clear * - hM3 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] →
      (cf[0]'(by clear * - hM3 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg)
    (hDm_O : ∃ y ∈ cf, Dm ≤ s5ItemO y)
    (hcond : (4 ≤ b₁ + c₁ ∧ ∃ w ∈ bf, Dm - 2 ≤ w.dF) ∨
      (Dm = 3 ∧ 4 ≤ b₁ ∧ 4 ≤ c₁ ∧ (∀ it ∈ cf, 3 ≤ it.deg) ∧ (∀ w ∈ bf, w.dF = 0) ∧
        5 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg ∧ (∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg) ∧
        (((bf[0]'(by clear * - hM3 hbfl; omega)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧
          (cf[0]'(by clear * - hM3 hcfl; omega)).deg ≤ 8 ∧ 13 ≤ b₁ + c₁) ∧ sr ≤ s5DcapAll bf cf))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hstop : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hH4 : H4 := Fact.out
  dsimp only [H4] at hH4
  set n := M - 3
  have hn3 : n + 3 = M := by clear * - hM3; omega
  let bi : Fin (n + 3) → S5Item := fun i => bf[i.val]'(by clear * - hbfl hn3 i; omega)
  let ci : Fin (n + 3) → S5Item := fun i => cf[i.val]'(by clear * - hcfl hn3 i; omega)
  let B : Fin (n + 3) → ℕ := fun i => (bi i).deg
  let C : Fin (n + 3) → ℕ := fun i => (ci i).deg
  let a : Fin (n + 3) → ℕ := fun i => (bi i).dF
  let O : Fin (n + 3) → List ℕ := fun i => (ci i).ops.map s5OpDF
  have hO_sum : ∀ i, (O i).sum = (ci i).dF := fun i => by
    have aux : ∀ ops : List S5Op, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
      induction ops with | nil => rfl | cons q qr ih => simp [s5OpsDF, ih]
    exact aux (ci i).ops
  have hO_v : ∀ i, ((O i).filter (2 ≤ ·)).sum = s5ItemO (ci i) := fun i => by
    have aux : ∀ ops : List S5Op, ((ops.map s5OpDF).filter (2 ≤ ·)).sum = ((ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := fun ops => by
      induction ops with | nil => rfl | cons q qr ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases h2 : 2 ≤ s5OpDF q <;> simp [h2, ih]
    exact aux (ci i).ops
  have hA_eq : (∑ i : Fin (n + 3), a i) = s5ItemsDF bf := by rw [s5ItemsDF, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
  have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = s5ItemsDF cf := by simp_rw [hO_sum]; rw [s5ItemsDF, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
  have hSB_eq : (∑ i : Fin (n + 3), B i) = (bf.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
  have hSC_eq : (∑ i : Fin (n + 3), C i) = (cf.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
  have hbf0 : 3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg := hbf3 _ (List.getElem_mem _)
  have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = s5DcapAll bf cf := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
    rw [h2] at h1; clear * - h1; omega
  refine s5_realize_dmge3_cert_H2 hM3 bf cf hbfl hcfl hbf_all hcf_all hbf_op1 hd ?_
  specialize hH4 n p q t sr b₁ c₁ Dm B C a O
  simp only [hn3] at hH4
  exact hH4 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hDm3
    (fun i => ⟨hbf3 _ (List.getElem_mem _), (hcf_all _ (List.getElem_mem _)).1,
      fun x hx => by rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hcf_ops _ (List.getElem_mem _) op hop⟩)
    hcf0
    (fun i j hij => ⟨List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij,
      by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij⟩)
    (fun i h2 => by dsimp only [O, C, ci] at h2 ⊢; simp [hcf_2cl _ (List.getElem_mem _) h2])
    (fun i hlt => by
      have h := hbf_gap _ (List.getElem_mem _) (hbf3 _ (List.getElem_mem _)) hlt
      simpa [B, C, bi, ci, Fin.last, show n + 2 = M - 1 by clear * - hn3; omega] using h)
    (fun i hne => by
      have hne' : (ci i).ops ≠ [] := fun h0 => hne (by simp [O, h0])
      simpa [B, C, bi, ci, Fin.last, show n + 2 = M - 1 by clear * - hn3; omega] using hcf_gap _ (List.getElem_mem _) hne')
    (by
      rcases hDm_O with ⟨y, hy, hyD⟩
      rcases List.getElem_of_mem hy with ⟨k, hk, rfl⟩
      exact ⟨⟨k, by clear * - hk hcfl hn3; omega⟩, by rw [hO_v]; exact hyD⟩)
    (by
      rcases hcond with ⟨h4, w, hw, hwdf⟩ | ⟨h3, hb4, hc4, hcf3, hcl, hb5, hO4, ⟨hb8, hc8, h13⟩, hsr_le⟩
      · rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
        exact Or.inl ⟨h4, ⟨k, by clear * - hk hbfl hn3; omega⟩, hwdf⟩
      · right; refine ⟨h3, hb4, hc4, fun i => hcf3 _ (List.getElem_mem _), fun i => hcl _ (List.getElem_mem _),
          hb5, fun i hv => hO4 _ (List.getElem_mem _) (by rwa [← hO_v]), ⟨?_, hc8, h13⟩, by rw [hdc_eq]; exact hsr_le⟩
        rcases hb8 with h | h
        · exact Or.inl h
        · exact Or.inr (fun i => h _ (List.getElem_mem _)))
    (by rw [hSB_eq]; exact hs1) (by rw [hSB_eq, hSC_eq]; exact hs2) (by rw [hA_eq, hF_eq]; exact hsum_f)
    hsrc (by rw [hA_eq]; exact hub_b) (by rw [hdc_eq]; exact hstop)

private lemma s5_fam3_close_ge3 [Fact H1] [Fact H2] [Fact H3] [Fact H4] {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (_ : 1 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF →
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hDm_inv : 3 ≤ Dm →
      (∃ w ∈ bf, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
      (Dm = 3 ∧ (∀ w ∈ bf, w.dF = 0) ∧ 5 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg ∧
        (∀ it ∈ cf, 0 < s5ItemO it → 4 ≤ it.deg) ∧
        (((bf[0]'(s5_lt0 hbfl hM3)).deg ≤ 8 ∨ ∀ it ∈ bf, 5 ≤ it.deg) ∧
          (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ 8 ∧ 13 ≤ b₁ + c₁) ∧
        sr ≤ s5DcapAll bf cf))
    (hDm_O : 3 ≤ Dm → ∃ y ∈ cf, Dm ≤ s5ItemO y)
    (hcf_df_or_5 : 1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hstop : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg := hbf3 _ (List.getElem_mem _)
  have hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg := hcf3 _ (List.getElem_mem _)
  have hnot33 : s5ItemsDF bf + s5ItemsDF cf = 0 → ¬ ((bf[0]'(s5_lt0 hbfl hM3)).deg = 3 ∧ (cf[0]'(s5_lt0 hcfl hM3)).deg = 3) := by
    intro hD0 ⟨hb3, _⟩
    rcases hcf_df_or_5 with h1 | h5
    · clear * - hD0 h1; omega
    · clear * - h5 hb3; omega
  have hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) :=
    fun h => by clear * - h hb1; omega
  by_cases hDm2 : Dm ≤ 2
  · exact s5_F3A_terminal_Dm2_gen hM3 hp2 hpq hq3 hqt (by clear * - hb1; omega) (by clear * - hc1; omega)
      bf cf hbfl hcfl hbflex hcflex hbf_all hbf0 hcf_all hcf0
      (fun it hit op hop => by rw [hbf_op1 it hit op hop]; omega)
      (fun it hit op hop => by have := (hcf_ops it hit op hop).2; clear * - this hDm2; omega)
      hs1 hs2 hsum_f hsrc hsrb
      (fun i hi h2 => by exfalso; have := hbf3 _ (List.getElem_mem (l := bf) (n := i) (hbfl.symm ▸ hi)); clear * - this h2; omega)
      (fun i hi h2 => by exfalso; have := hcf3 _ (List.getElem_mem (l := cf) (n := i) (hcfl.symm ▸ hi)); clear * - this h2; omega)
      (Or.inl (fun it hit h2 _ => by exfalso; have := hbf3 it hit; clear * - this h2; omega))
      hnot33 hna3 hstop hd
  · have hDm3 : 3 ≤ Dm := by clear * - hDm2; omega
    by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
    · exact s5_call_fam3_dm3_cert hM3 hp2 hpq hq3 hqt hlow (by clear * - hb1; omega) (by clear * - hc1; omega) hDm3
        bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf3 hcf0 hbf_op1 hcf_ops
        (fun z hz h2 => by exfalso; have := hcf3 z hz; clear * - this h2; omega)
        hbf_gap hcf_gap (hDm_O hDm3)
        (by
          rcases hDm_inv hDm3 with ⟨w, hw, _, hwdf⟩ | ⟨h3, hcl, hb5, hO4, hbox, hsr_le⟩
          · exact Or.inl ⟨by clear * - hb1 hc1; omega, w, hw, hwdf⟩
          · exact Or.inr ⟨h3, hb1, hc1, hcf3, hcl, hb5, hO4, hbox, hsr_le⟩)
        hs1 hs2 hsum_f hsrc hub_b hstop hd
    · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow (by clear * - hb1; omega) (by clear * - hc1; omega)
        bf cf hbfl hcfl hbflex hcflex hbf_all hbf0 hcf_all hcf0 hnot33 hs1 hs2 hsum_f hsrc hsrb hstop hd


section
variable [Fact H1] [Fact H2] [Fact H3] [Fact H4]

private lemma s5_F3A_ge5_fam3_O1_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hbbox : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤
      (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcm_cl_all : ∀ it ∈ cf, it.deg = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg → it.ops = [])
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hmode : s5DcapAll bf cf < sr → s5Fam3O1Mode bf cf sr hM4 hbfl hcfl)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkO_0 : (cf.filter (fun z => decide (0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
    simp [(s5Item_u1_only_O0 z (hcf_op1 z hz)).1]
  rcases s5_F3A_ge5_fam3_O1_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf3 hcf3 hbbox hbf_op1
      (fun it hit q hq => by rw [hcf_op1 it hit q hq]; omega)
      (fun it hit hO => by exfalso; have := (s5Item_u1_only_O0 it (hcf_op1 it hit)).1; omega)
      hcm_cl_all
      (fun it hit _ hlt => hbf_gap it hit (fun h0 => by have : it.dF = 0 := (by simp [S5Item.dF, s5OpsDF, h0]); clear * - this hlt; omega))
      hcf_gap (fun h => by omega) (fun h => by omega) (Or.inr hbf0_5)
      hs1 hs2 hsrc hsrb hub_b (by rw [hkO_0, add_zero]; exact hub_c_u1)
      (fun _ hov => hmode hov) with
    ⟨b', c', srf, Dmf, hb'3, hc'l, _, hDmf1, hb'lex, hc'lex, hb'_all, hc'_all, hb'3g, hc'3g,
     hb'_op1, hc'_ops, hb'_gap, hc'_gap, hDm_inv', hDm_O', hcdf5', hs1', hs2', hwm', hcm', hds', hdf',
     hsrc', hsrb', hub_b', hstop'⟩
  have hsol := s5_fam3_close_ge3 (d := d) hb'3 hp2 hpq hq3 hqt hb1 hc1 hDmf1 b' c' rfl hc'l hb'lex hc'lex
    hb'_all hc'_all hb'3g hc'3g hb'_op1 hc'_ops hb'_gap hc'_gap
    (fun h3 => by rcases hDm_inv' h3 with h1 | h2; exact Or.inl h1; exact Or.inr h2)
    hDm_O' hcdf5' hs1' hs2' (by clear * - hsum_f hdf'; omega) hsrc' hsrb' hub_b' hstop' (by clear * - hd hds'; omega)
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩



end

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb hokc hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover hbr
  have : Fact H1 := ⟨hH1⟩
  have : Fact H2 := ⟨hH2⟩
  have : Fact H3 := ⟨hH3⟩
  have : Fact H4 := ⟨hH4⟩
  set M := bF.length
  let bf := bF.map (f3aFlatToItem true)
  let cf := cF.map (f3aFlatToItem false)
  rcases f3aFlatToItems_agg true bF with ⟨hbfl0, hbfdeg, hbfdf, hbfu1, hbfds, hbfw, _⟩
  rcases f3aFlatToItems_agg false cF with ⟨hcfl0, hcfdeg, hcfdf, hcfu1, hcfds, _, hcfc⟩
  rcases hbfw rfl with ⟨hbfwms, hbfbext0, hbfcext⟩
  rcases hcfc rfl with ⟨hcfcms, hcfbext, hcfcext0⟩
  have hbfl : bf.length = M := hbfl0
  have hcfl : cf.length = M := by rw [hcfl0, hcFl]
  have hbflex : List.Pairwise s5LexItems bf := by
    dsimp only [bf]; rw [List.pairwise_map]
    exact hokb.1.imp (fun {u v} h => by
      have pu := f3aFlatToItem_props true u; have pv := f3aFlatToItem_props true v
      dsimp only [s5LexItems]; rw [pu.1, pv.1, pu.2.2.1, pv.2.2.1]; exact h)
  have hcflex : List.Pairwise s5LexItems cf := by
    dsimp only [cf]; rw [List.pairwise_map]
    exact hokc.1.imp (fun {u v} h => by
      have pu := f3aFlatToItem_props false u; have pv := f3aFlatToItem_props false v
      dsimp only [s5LexItems]; rw [pu.1, pv.1, pu.2.2.1, pv.2.2.1]; exact h)
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    exact (f3aFlatToItem_props true r).2.2.2.2.2.2.2.1 (by have := (hokb.2 r hr).1; omega) (hokb.2 r hr).2
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    exact (f3aFlatToItem_props false r).2.2.2.2.2.2.2.1 (by have := (hokc.2 r hr).1; omega) (hokc.2 r hr).2
  have hbf3 : ∀ it ∈ bf, 3 ≤ it.deg := fun it hit => by rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; exact (hokb.2 r hr).1
  have hcf3 : ∀ it ∈ cf, 3 ≤ it.deg := fun it hit => by rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; exact (hokc.2 r hr).1
  have hbH_eq : bF.headD (0, []) = bF[0]'(by clear * - hM4; omega) := f3a_headD_eq0 bF (0, []) (by clear * - hM4; omega)
  have hcH_eq : cF.headD (0, []) = cF[0]'(by rw [hcFl]; clear * - hM4; omega) := f3a_headD_eq0 cF (0, []) (by rw [hcFl]; clear * - hM4; omega)
  have hbL_eq : bF.getLastD (0, []) = bF[M - 1]'(by clear * - hM4; omega) := f3a_getLastD_eq bF (0, []) (by clear * - hM4; omega)
  have hcL_eq : cF.getLastD (0, []) = cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega) := by
    have h := f3a_getLastD_eq cF (0, []) (by rw [hcFl]; clear * - hM4; omega); simpa [hcFl] using h
  have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; rcases (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop with ⟨x, rfl⟩; rfl
  have hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; rcases (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop with ⟨x, rfl⟩; rfl
  have hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by rw [hbH_eq] at hbH5; simpa [bf, f3aFlatToItem] using hbH5
  have hbf_le0 : ∀ it ∈ bf, it.deg ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact s5h_getElem_deg_le_zero hbpw hi (by clear * - hM4 hbfl; omega)
  have hcf_le0 : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact s5h_getElem_deg_le_zero hcpw hi (by clear * - hM4 hcfl; omega)
  have hbf_geL : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbfl hM4; omega) hi (by clear * - hM4 hbfl; omega)
  have hcf_geL : ∀ it ∈ cf, (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    exact s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 1) (by clear * - hi hcfl hM4; omega) hi (by clear * - hM4 hcfl; omega)
  have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hdcap_eq : s5DcapAll bf cf = (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl (hbf3 _ (List.getElem_mem _)) (hcf3 _ (List.getElem_mem _))
    have hmb : bf.map (fun it => it.deg - 2) = bF.map (·.1 - 2) := by simp [bf, f3aFlatToItem]
    have hmc : cf.map (fun it => it.deg - 2) = cF.map (·.1 - 2) := by simp [cf, f3aFlatToItem]
    rw [hmb, hmc] at h1; clear * - h1; omega
  have hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
  have hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
  have hsum_f' : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
  have hub_b_df : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [hbfdf]; exact hubb
  have hub_c_u1 : 3 + sr + s5ItemsU1 cf ≤ M + c₁ := by rw [hcfu1]; exact hubc
  have hsrc : sr + 3 ≤ M + c₁ := by clear * - hub_c_u1; omega
  have hsrb : sr + 3 ≤ M + b₁ := by clear * - hub_b_df; omega
  rcases hbr with ⟨hbbox_f, hcgt_f, hmode_f⟩
  have hbbox : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤
      (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := by
    rw [hbH_eq, hbL_eq, hcL_eq] at hbbox_f; simpa [bf, cf, f3aFlatToItem] using hbbox_f
  have hcgt : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg <
      (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by
    rw [hcH_eq, hbL_eq, hcL_eq] at hcgt_f; simpa [bf, cf, f3aFlatToItem] using hcgt_f
  have hcm_cl_all : ∀ it ∈ cf, it.deg = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg → it.ops = [] := fun it hit hdeg => by
    by_contra hne; have := hcf_gap it hit hne; rw [hdeg] at this; clear * - this hcgt; omega
  have hmode : s5Fam3O1Mode bf cf sr hM4 hbfl hcfl := by
    dsimp only [s5Fam3O1Mode]
    rw [hbH_eq, hbL_eq, hcL_eq] at hmode_f
    have hxb_eq : (bF[M - 1]'(by clear * - hM4; omega)).1 = (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := by simp only [bf, List.getElem_map, f3aFlatToItem]
    have hyc_eq : (cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega)).1 = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := by simp only [cf, List.getElem_map, f3aFlatToItem]
    have hb0_eq : (bF[0]'(by clear * - hM4; omega)).1 = (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by simp only [bf, List.getElem_map, f3aFlatToItem]
    rw [hxb_eq, hyc_eq, hb0_eq, ← hdcap_eq] at hmode_f
    rcases hmode_f with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, by rw [f3a_fin_sub_sum_eq_flat false cF hcFl]; exact h2⟩
    · exact Or.inr (Or.inl ⟨h1, by rw [f3a_fin_sub_sum_eq_flat false cF hcFl]; exact h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, by rw [f3a_fin_sub_sum_eq_flat false cF hcFl 7]; exact h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, by rw [f3a_fin_sub_sum_eq_flat false cF hcFl 6]; exact h3,
        by rw [f3a_filter_ge4_eq_countP false cF, f3a_filter_ge4_eq_countP true bF]; exact h4⟩)))
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z :=
    s5_F3A_ge5_fam3_O1_finish hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 bf cf hbfl hcfl hbflex hcflex
      hbf_all hcf_all hbf3 hcf3 hbf0_5 hbbox hbf_op1 hcf_op1 hcm_cl_all hbf_gap hcf_gap
      hs1' hs2' hsum_f' hsrc hsrb hub_b_df hub_c_u1 (fun _ => hmode) rfl
  rw [hbfds, hcfds] at hres
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, hx, by rw [hy, hbfwms, hbfbext0, hcfbext, add_zero], by rw [hz, hcfcms, hbfcext, hcfcext0, add_zero], hxyz, htr⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1
