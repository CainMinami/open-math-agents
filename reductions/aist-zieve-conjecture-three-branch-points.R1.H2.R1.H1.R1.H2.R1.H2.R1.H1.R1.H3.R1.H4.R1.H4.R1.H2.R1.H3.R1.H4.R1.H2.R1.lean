import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H4.R1.H2.R1 for F3-A b4_c5_xb3

Runs `s5_F3A_b4_c5_xb3_loop` to a terminal state and dispatches into:
1. `H1`: universal high-regime closer.
2. `H2`: universal theta-certificate realizer.
3. `H3`: pure low-regime theta-certificate producer for `b4_c5_xb3` terminal states.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1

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


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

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


mutual
  private def s5OpSym : S5Op → Prop
    | .pairW _ _ ws cs => s5OpsSym ws ∧ s5OpsSym cs
    | .attachC _ cs => s5OpsSym cs
    | .pairC _ _ ws cs => s5OpsSym ws ∧ s5OpsSym cs
    | .attachW _ ws => s5OpsSym ws

  private def s5OpsSym : List S5Op → Prop
    | [] => True
    | op :: rest => s5OpSym op ∧ s5OpsSym rest
end


private lemma s5_att_ops_props {ops : List S5Op}
    (hatt : ∀ op ∈ ops, (∃ x, op = S5Op.attachC x []) ∨ (∃ x, op = S5Op.attachW x [])) :
    s5OpsSym ops ∧ (∀ op ∈ ops, s5OpDF op = 1) ∧
    s5OpsDF ops = ops.length ∧
    (ops.filter (fun op => decide (s5OpDF op = 1))).length = ops.length := by
  induction ops with
  | nil => simp [s5OpsSym, s5OpsDF]
  | cons a r ih =>
    have ha := hatt a (by simp)
    rcases ih (fun q hq => hatt q (by simp [hq])) with ⟨hsr, hdf1r, hdfr, hfr⟩
    have ha_sym : s5OpSym a := by rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp [s5OpSym, s5OpsSym]
    have ha_df : s5OpDF a = 1 := by rcases ha with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl
    refine ⟨⟨ha_sym, hsr⟩, fun op hop => by
        rcases List.mem_cons.mp hop with rfl | hr; exact ha_df; exact hdf1r op hr,
      by simp [s5OpsDF, ha_df, hdfr]; omega,
      by simp [ha_df, hfr]⟩


private lemma s5_items_att_u1_eq_dF (L : List S5Item)
    (hatt : ∀ it ∈ L, ∀ op ∈ it.ops, (∃ x, op = S5Op.attachC x []) ∨ (∃ x, op = S5Op.attachW x [])) :
    (∀ it ∈ L, s5OpsSym it.ops) ∧
    (∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
    (∀ it ∈ L, it.dF = it.ops.length) ∧
    (∀ it ∈ L, s5ItemU1 it = it.dF) ∧
    s5ItemsU1 L = s5ItemsDF L := by
  refine ⟨fun it hit => (s5_att_ops_props (hatt it hit)).1,
    fun it hit => (s5_att_ops_props (hatt it hit)).2.1,
    fun it hit => (s5_att_ops_props (hatt it hit)).2.2.1,
    fun it hit => by
      have h := s5_att_ops_props (hatt it hit)
      dsimp only [s5ItemU1, S5Item.dF]; rw [h.2.2.1, h.2.2.2], ?_⟩
  induction L with
  | nil => simp [s5ItemsU1, s5ItemsDF]
  | cons a r ih =>
    have ha := s5_att_ops_props (hatt a (by simp))
    have hr := ih (fun it hit => hatt it (by simp [hit]))
    simp only [s5ItemsU1, s5ItemsDF, List.map_cons, List.sum_cons, s5ItemU1, S5Item.dF, ha.2.2.1, ha.2.2.2]
    dsimp only [s5ItemsU1, s5ItemsDF] at hr; omega


private lemma s5_list_deg_count_take {L : List S5Item} {D : ℕ}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
    (hub : ∀ z ∈ L, z.deg ≤ D) :
    L.filter (fun z => decide (z.deg = D)) = L.take (L.filter (fun z => decide (z.deg = D))).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨ha, htl⟩
    by_cases h : a.deg = D
    · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
      congr 1; exact ih htl (fun z hz => hub z (by simp [hz]))
    · have hn : tl.filter (fun z => decide (z.deg = D)) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz => by
          have h1 := ha z hz; have h2 := hub a (by simp); simp; clear * - h1 h2 h; omega)
      rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]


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


private lemma s5_b4_c5_xb3_dcap_id {M : ℕ} (bf cf : List S5Item)
    (hM3 : 3 ≤ M) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbpw : List.Pairwise (fun a b : S5Item => b.deg ≤ a.deg) bf)
    (hcpw : List.Pairwise (fun a b : S5Item => b.deg ≤ a.deg) cf)
    (hb_rng : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 4) (hc_rng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 5)
    (hb0 : (bf[0]'(by clear * - hM3 hbfl; omega)).deg = 4)
    (hc0 : 4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg) :
    let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
    let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
    let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
    let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
    let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
    (bf.map S5Item.deg).sum = 3 * M + a4 ∧
    (cf.map S5Item.deg).sum = 2 * M + 3 * k5 + 2 * k4 + k3 ∧
    k5 + k4 + k3 + k2 = M ∧
    s5DcapAll bf cf = min a4 (k5 + k4) + (k5 + k4 + k3) - 1 ∧
    s5DcapInt bf cf = min a4 (k5 + k4) + (k5 + k4 + k3) - 2 ∧
    s5DcapAll bf cf = s5DcapInt bf cf + 1 := by
  intro a4 k5 k4 k3 k2
  have hsb : (bf.map S5Item.deg).sum = 3 * M + a4 := by
    have h1 : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.map S5Item.deg).sum = 3 * L.length + (L.filter (fun z => decide (z.deg = 4))).length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ihL =>
        intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
        by_cases h4 : a.deg = 4 <;> (simp [h4]; clear * - ihr ha h4; omega)
    rw [← hbfl]; exact h1 bf hb_rng
  have hsc_part : (cf.map S5Item.deg).sum = 2 * M + 3 * k5 + 2 * k4 + k3 ∧ k5 + k4 + k3 + k2 = M := by
    have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.map S5Item.deg).sum = 2 * L.length + 3 * (L.filter (fun z => decide (z.deg = 5))).length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L; induction L with
      | nil => intro _; simp
      | cons a tl ihL =>
        intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq]
        by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
        · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
          · by_cases h3 : a.deg = 3; · simp [h3]; clear * - ihr; omega
            · have h2 : a.deg = 2 := by clear * - ha h5 h4 h3; omega
              simp [h2]; clear * - ihr; omega
    have hr := h1 cf hc_rng; rw [hcfl] at hr; exact hr
  have hzip : ((bf.zip cf).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
      min a4 (k5 + k4) + (k5 + k4 + k3) := by
    have ha4_take : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 ↔ i < a4 := fun i hi => by
      have ht := s5_list_deg_count_take hbpw (fun x hx => (hb_rng x hx).2)
      constructor
      · intro h4
        by_contra hge
        have hlt : a4 ≤ i := by clear * - hge; omega
        have hsub : Finset.range (i + 1) ⊆ (Finset.univ.filter (fun k : Fin M => (bf[k.val]'(by clear * - k hbfl; omega)).deg = 4)).map ⟨Fin.val, Fin.val_injective⟩ := by
          intro x hx; simp only [Finset.mem_range] at hx
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          refine ⟨⟨x, by clear * - hx hi; omega⟩, ?_, rfl⟩
          dsimp only
          have hge4 : 4 ≤ (bf[x]'(by clear * - hx hi hbfl; omega)).deg := by
            by_cases he : x = i; subst he; omega
            have := list_pairwise_ge_getElem hbpw (i := x) (j := i) (by clear * - hx he; omega) (by clear * - hi hbfl; omega)
            clear * - this h4; omega
          have hle4 := (hb_rng _ (List.getElem_mem (l := bf) (n := x) (by clear * - hx hi hbfl; omega))).2
          clear * - hge4 hle4; omega
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_range, Finset.card_map] at hcard
        have hlen : a4 = (Finset.univ.filter (fun k : Fin M => (bf[k.val]'(by clear * - k hbfl; omega)).deg = 4)).card := by
          have hof : bf = List.ofFn (fun k : Fin M => bf[k.val]'(by clear * - k hbfl; omega)) := by
            apply List.ext_getElem (by simp [hbfl]); intro k hk _; simp
          dsimp only [a4]; conv_lhs => rw [hof]
          rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
          congr 1; ext k; simp [Function.comp]
        clear * - hcard hlen hlt; omega
      · intro hlt
        have hm : bf[i]'(by clear * - hi hbfl; omega) ∈ bf.take a4 :=
          List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; exact ⟨hlt, by clear * - hi hbfl; omega⟩, by simp⟩
        rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
    have hc_ge_iff : ∀ t_deg c_cnt, (cf.filter (fun z => decide (t_deg ≤ z.deg))).length = c_cnt →
        ∀ i (hi : i < M), t_deg ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg ↔ i < c_cnt := fun t_deg c_cnt hcnt_eq i hi => by
      have hcnt : (Finset.univ.filter (fun k : Fin M => t_deg ≤ (cf[k.val]'(by clear * - k hcfl; omega)).deg)).card = c_cnt := by
        have hof : cf = List.ofFn (fun k : Fin M => cf[k.val]'(by clear * - k hcfl; omega)) := by
          apply List.ext_getElem (by simp [hcfl]); intro k hk _; simp
        rw [← hcnt_eq]; conv_rhs => rw [hof]
        rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
        congr 1; ext k; simp [Function.comp]
      constructor
      · intro ht
        have hsub : Finset.range (i + 1) ⊆ (Finset.univ.filter (fun k : Fin M => t_deg ≤ (cf[k.val]'(by clear * - k hcfl; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ := by
          intro x hx; simp only [Finset.mem_range] at hx
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          refine ⟨⟨x, by clear * - hx hi; omega⟩, ?_, rfl⟩
          by_cases he : x = i; subst he; exact ht
          exact le_trans ht (list_pairwise_ge_getElem hcpw (i := x) (j := i) (by clear * - hx he; omega) (by clear * - hi hcfl; omega))
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_range, Finset.card_map, hcnt] at hcard; clear * - hcard; omega
      · intro hlt; by_contra hlt_d
        have hsub : (Finset.univ.filter (fun k : Fin M => t_deg ≤ (cf[k.val]'(by clear * - k hcfl; omega)).deg)).map ⟨Fin.val, Fin.val_injective⟩ ⊆ Finset.range i := by
          intro x hx; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hx
          rcases hx with ⟨k, hkd, rfl⟩; simp only [Finset.mem_range]
          by_contra hge
          have hle : i ≤ k.val := by clear * - hge; omega
          by_cases he : i = k.val; subst he; exact hlt_d hkd
          exact hlt_d (le_trans hkd (list_pairwise_ge_getElem hcpw (i := i) (j := k.val) (by clear * - hle he; omega) (by clear * - k hcfl; omega)))
        have hcard := Finset.card_le_card hsub; simp only [Finset.card_map, Finset.card_range, hcnt] at hcard; clear * - hcard hlt; omega
    have hc4_cnt : (cf.filter (fun z => decide (4 ≤ z.deg))).length = k5 + k4 := by
      have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
          (L.filter (fun z => decide (4 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length := by
        intro L; induction L with | nil => intro _; simp | cons a tl ihL =>
          intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
          simp only [List.filter_cons, decide_eq_true_eq]
          by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
          · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
            · have hlt4 : ¬ 4 ≤ a.deg := by clear * - ha h5 h4; omega
              simp [h5, h4, hlt4]; exact ihr
      exact h1 cf hc_rng
    have hc3_cnt : (cf.filter (fun z => decide (3 ≤ z.deg))).length = k5 + k4 + k3 := by
      have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
          (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length := by
        intro L; induction L with | nil => intro _; simp | cons a tl ihL =>
          intro hr; have ha := hr a (by simp); have ihr := ihL (fun x hx => hr x (List.mem_cons_of_mem a hx))
          simp only [List.filter_cons, decide_eq_true_eq]
          by_cases h5 : a.deg = 5; · simp [h5]; clear * - ihr; omega
          · by_cases h4 : a.deg = 4; · simp [h4]; clear * - ihr; omega
            · by_cases h3 : a.deg = 3; · simp [h3]; clear * - ihr; omega
              · have hlt3 : ¬ 3 ≤ a.deg := by clear * - ha h5 h4 h3; omega
                simp [h5, h4, h3, hlt3]; exact ihr
      exact h1 cf hc_rng
    have hc4_iff := hc_ge_iff 4 (k5 + k4) hc4_cnt
    have hc3_iff := hc_ge_iff 3 (k5 + k4 + k3) hc3_cnt
    have hsum_fn : ((bf.zip cf).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ k : Fin M, ((if k.val < min a4 (k5 + k4) then 1 else 0) + (if k.val < k5 + k4 + k3 then 1 else 0)) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.length_map, List.length_zip, hbfl, hcfl, min_self] at hi
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      have hbi := hb_rng _ (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl hcfl; omega))
      have hci := hc_rng _ (List.getElem_mem (l := cf) (n := i) (by clear * - hi hbfl hcfl; omega))
      have hb4 := ha4_take i (by clear * - hi hbfl hcfl; omega)
      have hc4 := hc4_iff i (by clear * - hi hbfl hcfl; omega)
      have hc3 := hc3_iff i (by clear * - hi hbfl hcfl; omega)
      by_cases h1 : i < min a4 (k5 + k4)
      · have hbi4 : (bf[i]'(by clear * - hi hbfl hcfl; omega)).deg = 4 := hb4.mpr (by clear * - h1; omega)
        have hci4 : 4 ≤ (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg := hc4.mpr (by clear * - h1; omega)
        have h2 : i < k5 + k4 + k3 := by clear * - h1; omega
        simp [h1, h2]; clear * - hbi4 hci4; omega
      · by_cases h2 : i < k5 + k4 + k3
        · have hci3 : 3 ≤ (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg := hc3.mpr h2
          have hnotboth : ¬ ((bf[i]'(by clear * - hi hbfl hcfl; omega)).deg = 4 ∧ 4 ≤ (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg) := by
            rintro ⟨hb', hc'⟩; exact h1 (by have := hb4.mp hb'; have := hc4.mp hc'; omega)
          simp [h1, h2]; clear * - hbi hci hci3 hnotboth; omega
        · have hci2 : (cf[i]'(by clear * - hi hbfl hcfl; omega)).deg = 2 := by
            have := mt hc3.mp h2; clear * - hci this; omega
          simp [h1, h2, hci2]
    rw [hsum_fn, Finset.sum_add_distrib]
    have hcnt_lt : ∀ m, m ≤ M → (∑ k : Fin M, if k.val < m then 1 else 0) = m := fun m hm => by
      rw [← Finset.card_filter]
      have heq : (Finset.univ.filter (fun k : Fin M => k.val < m)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range m := by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Finset.mem_range]
        constructor; · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hx; exact ⟨⟨x, by clear * - hx hm; omega⟩, hx, rfl⟩
      have := congrArg Finset.card heq; simpa using this
    have ha4_le : a4 ≤ M := by rw [← hbfl]; exact List.length_filter_le _ _
    rw [hcnt_lt (min a4 (k5 + k4)) (by clear * - ha4_le; omega), hcnt_lt (k5 + k4 + k3) (by clear * - hsc_part; omega)]
  have hall_eq : s5DcapAll bf cf = s5DcapInt bf cf + 1 ∧
      s5DcapAll bf cf + 1 = ((bf.zip cf).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum := by
    dsimp only [s5DcapAll, s5DcapInt]
    cases hb : bf with | nil => simp [hb] at hbfl; omega | cons b0 btl =>
    cases hc : cf with | nil => simp [hc] at hcfl; omega | cons c0 ctl =>
      have hb0' : b0.deg = 4 := by simpa [hb] using hb0
      have hc0' : 4 ≤ c0.deg := by simpa [hc] using hc0
      simp only [List.headD_cons, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, hb0']
      have hm2 : min (4 - 2) (c0.deg - 2) = 2 := by clear * - hc0'; omega
      rw [hm2]; omega
  refine ⟨hsb, hsc_part.1, hsc_part.2, ?_, ?_, hall_eq.1⟩ <;> (clear * - hzip hall_eq; omega)


private lemma s5_b4_c5_xb3_step_choice {M b₁ c₁ sr Dm u0_init b4_pop : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbfrng : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 4)
    (hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4)
    (hcfrng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 5)
    (hc0_54 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∨ (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4)
    (hcfops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hcf4O : ∀ it ∈ cf, it.deg = 4 → 0 < s5ItemO it → it.u1 ≤ u0_init ∧ s5ItemO it ≤ Dm)
    (hc4_top : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 → b4_pop = 0 ∧
      ∃ w ∈ cf, w.deg = 4 ∧ u0_init ≤ w.u1 ∧ 2 ≤ s5ItemO w ∧
        ∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z → s5ItemO z ≤ s5ItemO w)
    (hub_c3 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 →
      3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsr_gt_int : s5DcapInt bf cf < sr)
    (hover5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 → s5DcapAll bf cf < sr) :
    ∃ (jb hc jc : ℕ) (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M),
        jc ≠ hc ∧
        ((cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ jb = M - 1 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 3 ∧
          jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2 ∧
          (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧
          (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ hc) ∨
         (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 4 ∧
          3 ≤ (bf.filter (fun z => decide (z.deg = 4))).length ∧ (∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 → i ≤ jb) ∧
          (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 3 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).ops = [] ∧
          (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≠ 2 ∧
          (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧ 1 ≤ hc ∧
          (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ hc) ∨
         (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ jb = M - 1 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 4 ∧
          jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2 ∧
          (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧ 1 ≤ hc ∧
          (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ hc) ∨
         (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 ∧ jb = M - 1 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 3 ∧
          jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2 ∧
          (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 4 ∧ 2 ≤ (cf.filter (fun z => decide (z.deg = 4))).length ∧
          (s5ItemO (cf[hc]'(by clear * - hhcM hcfl; omega)) = 0 ∨
            (1 ≤ hc ∧ (∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z) ∧
              ∀ z ∈ cf, z.deg = 4 → s5ItemO (cf[hc]'(by clear * - hhcM hcfl; omega)) ≤ s5ItemO z))) := by
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hid := s5_b4_c5_xb3_dcap_id bf cf (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbfrng hcfrng hbf0
    (by rcases hc0_54 with h | h <;> omega)
  dsimp only at hid
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
  let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
  let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
  let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
  have ha4_pos : 1 ≤ a4 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega), by simp [hbf0]⟩)
  have ha4_leM : a4 ≤ M := by rw [← hbfl]; exact List.length_filter_le _ _
  have hsr_c1 : sr + c₁ = M + a4 - 1 := by clear * - hid hs1; omega
  have hsr_b1 : sr + b₁ = 3 * k5 + 2 * k4 + k3 - 1 := by clear * - hid hs1 hs2; omega
  rcases hc0_54 with hc0_5 | hc0_4
  · have hover : s5DcapAll bf cf < sr := hover5 hc0_5
    have hS5_ne : (Finset.univ.filter (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).deg = 5)).Nonempty :=
      ⟨⟨0, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_5⟩⟩
    rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hS5_ne with ⟨i5, hi5_mem, hi5_max⟩
    have hi5_d : (cf[i5.val]'(by clear * - i5 hcfl; omega)).deg = 5 := (Finset.mem_filter.mp hi5_mem).2
    have hi5_last : ∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ i5.val := fun i hi h5 =>
      hi5_max ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5⟩)
    by_cases hl2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2
    · by_cases hb3 : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 3
      · exact ⟨M - 1, i5.val, M - 1, by clear * - hM4; omega, i5.isLt, by clear * - hM4; omega,
          fun he => by
            have h52 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 5 := by simpa [he] using hi5_d
            clear * - h52 hl2; omega,
          Or.inl ⟨hc0_5, rfl, hb3, rfl, hl2, hi5_d, hi5_last⟩⟩
      · have hb4_last : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
          have := hbfrng _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM4 hbfl; omega)); clear * - this hb3; omega
        have ha4_M : a4 = M := by
          have hall4 : ∀ it ∈ bf, it.deg = 4 := fun it hit => by
            rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
            have hge4 : 4 ≤ (bf[i]'hi).deg := by
              by_cases he : i = M - 1; subst he; omega
              have := list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
              clear * - this hb4_last; omega
            have := (hbfrng _ (List.getElem_mem (l := bf) (n := i) hi)).2; clear * - hge4 this; omega
          dsimp only [a4]; rw [List.filter_eq_self.mpr (fun z hz => by simp [hall4 z hz]), hbfl]
        have hk5_ge2 : 2 ≤ k5 := by clear * - hid ha4_M hsr_b1 hover hb1; omega
        have h1_5 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 5 := by
          have ht := s5_list_deg_count_take (D := 5) hcpw (fun x hx => (hcfrng x hx).2)
          have hm : cf[1]'(by clear * - hM4 hcfl; omega) ∈ cf.take k5 :=
            List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk5_ge2; omega, by clear * - hM4 hcfl; omega⟩, by simp⟩
          rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
        have hi5_ge1 : 1 ≤ i5.val := hi5_last 1 (by clear * - hM4; omega) h1_5
        exact ⟨M - 1, i5.val, M - 1, by clear * - hM4; omega, i5.isLt, by clear * - hM4; omega,
          fun he => by
            have h52 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 5 := by simpa [he] using hi5_d
            clear * - h52 hl2; omega,
          Or.inr (Or.inr (Or.inl ⟨hc0_5, rfl, hb4_last, rfl, hl2, hi5_d, hi5_ge1, hi5_last⟩))⟩
    · have hk2_0 : k2 = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp only [decide_eq_true_eq]; intro h2
        rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
        have hle2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ 2 := by
          by_cases he : i = M - 1; subst he; omega
          have := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
          clear * - this h2; omega
        have hge2 := (hcfrng _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))).1
        exact hl2 (by clear * - hle2 hge2; omega)
      have ha4_ge : k5 + k4 + c₁ + 1 ≤ a4 := by clear * - hid hsr_c1 hover hk2_0; omega
      have hk5_ge2 : 2 ≤ k5 := by clear * - hid hsr_b1 hover hk2_0 ha4_ge hb1; omega
      have ha4_ge3 : 3 ≤ a4 := by clear * - ha4_ge hk5_ge2 hc1; omega
      have h1_5 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 5 := by
        have ht := s5_list_deg_count_take (D := 5) hcpw (fun x hx => (hcfrng x hx).2)
        have hm : cf[1]'(by clear * - hM4 hcfl; omega) ∈ cf.take k5 :=
          List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk5_ge2; omega, by clear * - hM4 hcfl; omega⟩, by simp⟩
        rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
      have hi5_ge1 : 1 ≤ i5.val := hi5_last 1 (by clear * - hM4; omega) h1_5
      have hk3_clean_pos : 1 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
        have hsp : k3 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
            (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cf := by
          have h1 : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
              (L.filter (fun z => decide (z.deg = 3))).length ≤
              (L.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
              (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 L := by
            intro L; induction L with | nil => intro _; simp [s5ItemsU1] | cons a tl ihL =>
              intro h1op; have ihr := ihL (fun x hx => h1op x (List.mem_cons_of_mem a hx))
              dsimp only [s5ItemsU1] at ihr
              simp only [List.filter_cons, s5ItemsU1, List.map_cons, List.sum_cons, decide_eq_true_eq]
              by_cases h3 : a.deg = 3
              · by_cases hnil : a.ops = []
                · have hO0 : ¬ (0 < s5ItemO a) := by simp [s5ItemO, hnil]
                  simp only [h3, hnil, hO0, and_self, and_false, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                · by_cases hO : 0 < s5ItemO a
                  · simp only [h3, hnil, hO, and_false, and_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                  · have hu1_pos : 1 ≤ s5ItemU1 a := by
                      have hspa := s5Item_dF_eq_u1_add_O a (h1op a (by simp))
                      dsimp only [S5Item.u1] at hspa
                      have hdF_pos : 1 ≤ a.dF := by
                        cases hops : a.ops with
                        | nil => exact absurd hops hnil
                        | cons p r => simp only [S5Item.dF, hops, s5OpsDF]; have := h1op a (by simp) p (by simp [hops]); clear * - this; omega
                      clear * - hspa hO hdF_pos; omega
                    simp only [h3, hnil, hO, and_false, ↓reduceIte, List.length_cons]; clear * - ihr hu1_pos; omega
              · simp only [h3, false_and, ↓reduceIte]; clear * - ihr; omega
          exact h1 cf (fun it hit op hop => (hcfops it hit op hop).1)
        have hsr_lb : M + k5 + k4 ≤ sr := by clear * - hid hover hk2_0 ha4_ge; omega
        have hc3 := hub_c3 hc0_5
        clear * - hsp hc3 hsr_lb ha4_ge ha4_leM hid hk2_0; omega
      have hex_z3 := List.exists_mem_of_ne_nil (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))) (List.ne_nil_of_length_pos (by clear * - hk3_clean_pos; omega))
      rcases hex_z3 with ⟨z3, hz3_f⟩
      rcases List.mem_filter.mp hz3_f with ⟨hz3_in, hz3_p⟩
      have hz3_p := of_decide_eq_true hz3_p
      rcases List.getElem_of_mem hz3_in with ⟨j3, hj3, rfl⟩
      have hSb4_ne : (Finset.univ.filter (fun i : Fin M => (bf[i.val]'(by clear * - i hbfl; omega)).deg = 4)).Nonempty :=
        ⟨⟨0, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbf0⟩⟩
      rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hSb4_ne with ⟨ib4, hib4_mem, hib4_max⟩
      have hib4_d : (bf[ib4.val]'(by clear * - ib4 hbfl; omega)).deg = 4 := (Finset.mem_filter.mp hib4_mem).2
      have hib4_last : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 → i ≤ ib4.val := fun i hi h4 =>
        hib4_max ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩)
      exact ⟨ib4.val, i5.val, j3, ib4.isLt, i5.isLt, by clear * - hj3 hcfl; omega,
        fun he => by
          have h53 : (cf[j3]'hj3).deg = 5 := by simpa [he] using hi5_d
          clear * - h53 hz3_p; omega,
        Or.inr (Or.inl ⟨hc0_5, hib4_d, ha4_ge3, hib4_last, hz3_p.1, hz3_p.2, hl2, hi5_d, hi5_ge1, hi5_last⟩)⟩
  · have hk5_0 : k5 = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp only [decide_eq_true_eq]; intro h5
      rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
      cases i with
      | zero => clear * - h5 hc0_4; omega
      | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this h5 hc0_4; omega
    have hk4_gt_a4 : a4 + b₁ ≤ k4 := by
      dsimp only [a4, k5, k4, k3, k2] at *; clear * - hid hk5_0 hsr_b1 hsr_gt_int hb1; omega
    have hk4_ge2 : 2 ≤ k4 := by clear * - hk4_gt_a4 ha4_pos hb1; omega
    have ha4_ltM : a4 < M := by
      have hk4_le : k4 ≤ M := by rw [← hcfl]; exact List.length_filter_le _ _
      clear * - hk4_gt_a4 hb1 hk4_le; omega
    have hb3_last : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 3 := by
      have hge3 := (hbfrng _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM4 hbfl; omega))).1
      by_contra hne3
      have h4 : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
        have := (hbfrng _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM4 hbfl; omega))).2; clear * - this hne3 hge3; omega
      have hall4 : ∀ it ∈ bf, it.deg = 4 := fun it hit => by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        have hg : 4 ≤ (bf[i]'hi).deg := by
          by_cases he : i = M - 1; subst he; omega
          have := list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
          clear * - this h4; omega
        have := (hbfrng _ (List.getElem_mem (l := bf) (n := i) hi)).2; clear * - hg this; omega
      have ha4_eq : a4 = M := by dsimp only [a4]; rw [List.filter_eq_self.mpr (fun z hz => by simp [hall4 z hz]), hbfl]
      clear * - ha4_eq ha4_ltM; omega
    have hk2_pos : 1 ≤ k2 := by clear * - hid hk5_0 hsr_c1 hsr_gt_int hk4_gt_a4 hb1 hc1; omega
    have hl2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by
      rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by show 0 < k2; clear * - hk2_pos; omega)) with ⟨z2, hz2_f⟩
      rcases List.mem_filter.mp hz2_f with ⟨hz2_in, hz2_p⟩; simp only [decide_eq_true_eq] at hz2_p
      rcases List.getElem_of_mem hz2_in with ⟨i2, hi2, rfl⟩
      have hle2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ 2 := by
        by_cases he : i2 = M - 1; subst he; omega
        have := list_pairwise_ge_getElem hcpw (i := i2) (j := M - 1) (by clear * - hi2 he hcfl; omega) (by clear * - hM4 hcfl; omega)
        clear * - this hz2_p; omega
      have hge2 := (hcfrng _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))).1
      clear * - hle2 hge2; omega
    by_cases hex40 : ∃ i : Fin M, (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4 ∧
        s5ItemO (cf[i.val]'(by clear * - i hcfl; omega)) = 0
    · rcases hex40 with ⟨i4, hi4_d, hi4_O⟩
      exact ⟨M - 1, i4.val, M - 1, by clear * - hM4; omega, i4.isLt, by clear * - hM4; omega,
        fun he => by
          have h42 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 4 := by simpa [he] using hi4_d
          clear * - h42 hl2; omega,
        Or.inr (Or.inr (Or.inr ⟨hc0_4, rfl, hb3_last, rfl, hl2, hi4_d, hk4_ge2, Or.inl hi4_O⟩))⟩
    · push Not at hex40
      have hall4O : ∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z := fun z hz h4 => by
        rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
        have hne := hex40 ⟨i, by clear * - hi hcfl; omega⟩ h4; dsimp only at hne; clear * - hne; omega
      have hc1_4 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 4 := by
        have hle4 : ∀ it ∈ cf, it.deg ≤ 4 := fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          cases i with
          | zero => clear * - hc0_4; omega
          | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0_4; omega
        have ht := s5_list_deg_count_take (D := 4) hcpw hle4
        have hm : cf[1]'(by clear * - hM4 hcfl; omega) ∈ cf.take k4 :=
          List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk4_ge2; omega, by clear * - hM4 hcfl; omega⟩, by simp⟩
        rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
      have hS4_ne : (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ (cf[i.val]'(by clear * - i hcfl; omega)).deg = 4)).Nonempty :=
        ⟨⟨1, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hc1_4⟩⟩
      rcases Finset.exists_min_image _ (fun i : Fin M => s5ItemO (cf[i.val]'(by clear * - i hcfl; omega))) hS4_ne with
        ⟨i4, hi4_mem, hi4_min⟩
      have hi4_p := (Finset.mem_filter.mp hi4_mem).2
      have hO0_ge : ∀ z ∈ cf, z.deg = 4 → s5ItemO (cf[i4.val]'(by clear * - i4 hcfl; omega)) ≤ s5ItemO z := fun z hz h4 => by
        rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
        by_cases hj0 : j = 0
        · subst hj0
          rcases hc4_top hc0_4 with ⟨_, w, hw_in, hw4, hwu0, _, hwOmax⟩
          have hO0_pos := hall4O _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hc0_4
          have h0_u1 := (hcf4O _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hc0_4 hO0_pos).1
          have hsp0 := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
          have hspw := s5Item_dF_eq_u1_add_O w (fun q hq => (hcfops w hw_in q hq).1)
          have hc0_ge_w : w.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF := by
            rcases List.getElem_of_mem hw_in with ⟨iw, hiw, hiw_eq⟩
            cases iw with
            | zero => rw [hiw_eq]
            | succ m =>
              have hrel := List.pairwise_iff_getElem.mp hcflex 0 (m + 1) (by clear * - hM4 hcfl; omega) hiw (by omega)
              dsimp only [s5LexItems] at hrel; rw [hiw_eq] at hrel; clear * - hrel hc0_4 hw4; omega
          have hO0_ge_w : s5ItemO w ≤ s5ItemO (cf[0]'(by clear * - hM4 hcfl; omega)) := by
            clear * - h0_u1 hwu0 hsp0 hspw hc0_ge_w; omega
          exact le_trans (hwOmax _ (List.getElem_mem _) hi4_p.2 (hall4O _ (List.getElem_mem _) hi4_p.2)) hO0_ge_w
        · exact hi4_min ⟨j, by clear * - hj hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; clear * - hj0; omega, h4⟩⟩)
      exact ⟨M - 1, i4.val, M - 1, by clear * - hM4; omega, i4.isLt, by clear * - hM4; omega,
        fun he => by
          have h42 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 4 := by simpa [he] using hi4_p.2
          clear * - h42 hl2; omega,
        Or.inr (Or.inr (Or.inr ⟨hc0_4, rfl, hb3_last, rfl, hl2, hi4_p.2, hk4_ge2, Or.inr ⟨hi4_p.1, hall4O, hO0_ge⟩⟩))⟩


private lemma s5_b4_c5_xb3_step_Dm1 {M c₁ sr Dm u0_init b4_pop : ℕ} (bf cf cn : List S5Item)
    (hM4 : 4 ≤ M) (_hc1 : 1 ≤ c₁) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hcflex : List.Pairwise s5LexItems cf)
    (hbf3clean : ∀ it ∈ bf, it.deg = 3 → it.ops = [])
    (hc0_54 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∨ (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4)
    (hcfops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hcfd2 : ∀ z ∈ cf, z.deg = 2 → s5ItemO z = 0 ∧ z.u1 ≤ u0_init + 1)
    (hDm_inv : Dm ≤ 2 ∨ ((Dm ≤ 2 + b4_pop ∨ (Dm ≤ 3 + b4_pop + u0_init ∧ Dm ≤ b4_pop + c₁)) ∧
      (b4_pop = 0 → Dm ≤ 3 + u0_init ∧ Dm ≤ c₁) ∧ (∃ y ∈ cf, Dm ≤ s5ItemO y)))
    (hw_u0 : ∃ w ∈ cf, 3 ≤ w.deg ∧ u0_init ≤ w.u1)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (jb jc : ℕ) (hjbM : jb < M) (hjcM : jc < M)
    (hcj_O0 : s5ItemO (cf[jc]'(by clear * - hjcM hcfl; omega)) = 0)
    (ha4_pos : 1 ≤ (bf.filter (fun z => decide (z.deg = 4))).length)
    (hsr_c1 : sr + c₁ = M + (bf.filter (fun z => decide (z.deg = 4))).length - 1)
    (hsr_k2 : (bf.filter (fun z => decide (z.deg = 4))).length = 1 →
      min (bf.filter (fun z => decide (z.deg = 4))).length
        ((cf.filter (fun z => decide (z.deg = 5))).length + (cf.filter (fun z => decide (z.deg = 4))).length) = 1 →
      c₁ ≤ (cf.filter (fun z => decide (z.deg = 2))).length)
    (hstep_kind : ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 3 ∧ jc = M - 1 ∧
        (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2) ∨
      ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 4 ∧
        ((cf[jc]'(by clear * - hjcM hcfl; omega)).ops = [] ∨
          (jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2))))
    (hDm1_ex : 3 ≤ max Dm (2 + (bf[jb]'(by clear * - hjbM hbfl; omega)).u1 +
        (cf[jc]'(by clear * - hjcM hcfl; omega)).u1) →
      ∃ y ∈ cn, max Dm (2 + (bf[jb]'(by clear * - hjbM hbfl; omega)).u1 +
        (cf[jc]'(by clear * - hjcM hcfl; omega)).u1) ≤ s5ItemO y) :
    let bj := bf[jb]'(by clear * - hjbM hbfl; omega)
    let cj := cf[jc]'(by clear * - hjcM hcfl; omega)
    let Dm1 := max Dm (2 + bj.u1 + cj.u1)
    let b4_pop1 := if bj.deg = 4 then max b4_pop bj.u1 else b4_pop
    Dm1 ≤ 2 ∨ ((Dm1 ≤ 2 + b4_pop1 ∨ (Dm1 ≤ 3 + b4_pop1 + u0_init ∧ Dm1 ≤ b4_pop1 + c₁)) ∧
      (b4_pop1 = 0 → Dm1 ≤ 3 + u0_init ∧ Dm1 ≤ c₁) ∧ (∃ y ∈ cn, Dm1 ≤ s5ItemO y)) := by
  intro bj cj Dm1 b4_pop1
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
  let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
  let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
  by_cases h2 : Dm1 ≤ 2
  · exact Or.inl h2
  · right
    have hDm1_3 : 3 ≤ Dm1 := by clear * - h2; omega
    have hb4_le : b4_pop ≤ b4_pop1 := by dsimp only [b4_pop1]; split_ifs <;> omega
    have hstep_c2_bound : jc = M - 1 → cj.deg = 2 → 1 ≤ cj.u1 → 2 + cj.u1 ≤ c₁ := fun hjeq hcj2 hcj_pos => by
      rcases hw_u0 with ⟨w, hw_in, hw3, hwu0⟩
      rcases List.getElem_of_mem hw_in with ⟨kw, hkw, rfl⟩
      have hne_kw : kw ≠ jc := fun he => by subst he; dsimp only [cj] at hcj2; clear * - hw3 hcj2; omega
      have hcj_le_u0 : cj.u1 ≤ u0_init + 1 := (hcfd2 cj (List.getElem_mem _) hcj2).2
      have hsum_cf : (cf.map s5ItemU1).sum = ∑ k : Fin M, (cf[k.val]'(by clear * - k hcfl; omega)).u1 := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hcfl; simp [hcfl]); intro k hk _; simp [S5Item.u1]
      by_cases ha4_2 : 2 ≤ a4
      · have h2u : (cf[kw]'hkw).u1 + cj.u1 ≤ s5ItemsU1 cf := by
          dsimp only [s5ItemsU1]; rw [hsum_cf]
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (cf[k.val]'(by clear * - k hcfl; omega)).u1)
            (Finset.subset_univ ({⟨kw, by clear * - hkw hcfl; omega⟩, ⟨jc, hjcM⟩} : Finset (Fin M)))
          rw [Finset.sum_pair (fun h => hne_kw (congrArg Fin.val h))] at hle; exact hle
        clear * - hub_c hsr_c1 ha4_2 h2u hwu0 hcj_le_u0; omega
      · have ha4_1 : a4 = 1 := by clear * - ha4_pos ha4_2; omega
        have hk2_ge2 : 2 ≤ k2 := by
          have hmin1 : min a4 (k5 + k4) = 1 := by
            have h45 : 1 ≤ k5 + k4 := by
              rcases hc0_54 with h5 | h4
              · have : 1 ≤ k5 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega), by simp [h5]⟩); omega
              · have : 1 ≤ k4 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega), by simp [h4]⟩); omega
            clear * - ha4_1 h45; omega
          have hkc : c₁ ≤ k2 := hsr_k2 ha4_1 hmin1
          dsimp only [a4] at ha4_1; clear * - hkc hub_c hsr_c1 ha4_1; omega
        have hex_other2 : ∃ j2 : Fin M, j2.val ≠ jc ∧ (cf[j2.val]'(by clear * - j2 hcfl; omega)).deg = 2 := by
          by_contra hno; push Not at hno
          have hsub : Finset.univ.filter (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).deg = 2) ⊆ {⟨jc, hjcM⟩} := by
            intro x hx; simp only [Finset.mem_singleton]
            by_contra hne; exact hno x (fun h => hne (Fin.ext h)) (Finset.mem_filter.mp hx).2
          have hcard := Finset.card_le_card hsub; simp only [Finset.card_singleton] at hcard
          have hlen : k2 = (Finset.univ.filter (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).deg = 2)).card := by
            have hof : cf = List.ofFn (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
              apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
            dsimp only [k2]; conv_lhs => rw [hof]
            rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            congr 1; ext i; simp [Function.comp]
          clear * - hcard hlen hk2_ge2; omega
        rcases hex_other2 with ⟨j2, hj2_ne, hj2_d2⟩
        have hj2_ne_kw : j2.val ≠ kw := fun he => by subst he; clear * - hw3 hj2_d2; omega
        have hj2_u1 : 1 ≤ (cf[j2.val]'(by clear * - j2 hcfl; omega)).u1 := by
          have hrel := List.pairwise_iff_getElem.mp hcflex j2.val (M - 1) (by clear * - j2 hcfl; omega) (by clear * - hM4 hcfl; omega) (by clear * - j2 hj2_ne hjeq; omega)
          have hO2 := (hcfd2 _ (List.getElem_mem (l := cf) (n := j2.val) (by clear * - j2 hcfl; omega)) hj2_d2).1
          have hsp2 := s5Item_dF_eq_u1_add_O (cf[j2.val]'(by clear * - j2 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
          have hspj := s5Item_dF_eq_u1_add_O cj (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
          dsimp only [s5LexItems, cj] at hrel hspj hcj2 hcj_O0 hcj_pos; simp only [hjeq] at hspj hcj2 hcj_O0 hcj_pos
          clear * - hrel hj2_d2 hcj2 hO2 hcj_O0 hsp2 hspj hcj_pos; omega
        have h3u : (cf[kw]'hkw).u1 + cj.u1 + (cf[j2.val]'(by clear * - j2 hcfl; omega)).u1 ≤ s5ItemsU1 cf := by
          dsimp only [s5ItemsU1]; rw [hsum_cf]
          let s3 : Finset (Fin M) := {⟨kw, by clear * - hkw hcfl; omega⟩, ⟨jc, hjcM⟩, j2}
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (cf[k.val]'(by clear * - k hcfl; omega)).u1) (Finset.subset_univ s3)
          have hs3 : ∑ k ∈ s3, (cf[k.val]'(by clear * - k hcfl; omega)).u1 =
              (cf[kw]'hkw).u1 + cj.u1 + (cf[j2.val]'(by clear * - j2 hcfl; omega)).u1 := by
            dsimp only [s3, cj]
            rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hne_kw (congrArg Fin.val h), fun h => hj2_ne_kw (congrArg Fin.val h).symm⟩),
              Finset.sum_pair (by intro h; exact hj2_ne (congrArg Fin.val h).symm)]
            dsimp only; omega
          rw [hs3] at hle; exact hle
        dsimp only [a4] at ha4_1; clear * - hub_c hsr_c1 ha4_1 h3u hwu0 hcj_le_u0 hj2_u1; omega
    have hnew_bd : 3 ≤ 2 + bj.u1 + cj.u1 → (2 + bj.u1 + cj.u1 ≤ 2 + b4_pop1 ∨
        (2 + bj.u1 + cj.u1 ≤ 3 + b4_pop1 + u0_init ∧ 2 + bj.u1 + cj.u1 ≤ b4_pop1 + c₁)) ∧
        (b4_pop1 = 0 → 2 + bj.u1 + cj.u1 ≤ 3 + u0_init ∧ 2 + bj.u1 + cj.u1 ≤ c₁) := fun hge3 => by
      rcases hstep_kind with ⟨h3b, hjeq, h2⟩ | ⟨h4b, hnil | ⟨hjeq, h2⟩⟩
      · have hbj0 : bj.u1 = 0 := by simp [S5Item.u1, s5ItemU1, hbf3clean bj (List.getElem_mem _) h3b]
        have hcj_pos : 1 ≤ cj.u1 := by clear * - hge3 hbj0; omega
        have hcj_u0 := (hcfd2 cj (List.getElem_mem _) h2).2
        have hcj_c1 := hstep_c2_bound hjeq h2 hcj_pos
        exact ⟨Or.inr ⟨by clear * - hbj0 hcj_u0; omega, by clear * - hbj0 hcj_c1; omega⟩,
          fun _ => ⟨by clear * - hbj0 hcj_u0; omega, by clear * - hbj0 hcj_c1; omega⟩⟩
      · have hcj0 : cj.u1 = 0 := by dsimp only [cj]; simp [S5Item.u1, s5ItemU1, hnil]
        have hbj_le_p1 : bj.u1 ≤ b4_pop1 := by dsimp only [b4_pop1, bj]; simp [h4b]
        exact ⟨Or.inl (by clear * - hcj0 hbj_le_p1; omega), fun hb0 => by
          have hbj0 : bj.u1 = 0 := by clear * - hb0 hbj_le_p1; omega
          exfalso; clear * - hbj0 hcj0 hge3; omega⟩
      · have hbj_le_p1 : bj.u1 ≤ b4_pop1 := by dsimp only [b4_pop1, bj]; simp [h4b]
        by_cases hcj0 : cj.u1 = 0
        · exact ⟨Or.inl (by clear * - hcj0 hbj_le_p1; omega), fun hb0 => by
            have hbj0 : bj.u1 = 0 := by clear * - hb0 hbj_le_p1; omega
            exfalso; clear * - hbj0 hcj0 hge3; omega⟩
        · have hcj_pos : 1 ≤ cj.u1 := by clear * - hcj0; omega
          have hcj_u0 := (hcfd2 cj (List.getElem_mem _) h2).2
          have hcj_c1 := hstep_c2_bound hjeq h2 hcj_pos
          exact ⟨Or.inr ⟨by clear * - hbj_le_p1 hcj_u0; omega, by clear * - hbj_le_p1 hcj_c1; omega⟩,
            fun hb0 => by
              have hbj0 : bj.u1 = 0 := by clear * - hb0 hbj_le_p1; omega
              exact ⟨by clear * - hbj0 hcj_u0; omega, by clear * - hbj0 hcj_c1; omega⟩⟩
    refine ⟨?_, ?_, hDm1_ex hDm1_3⟩
    · by_cases hnew : Dm < 2 + bj.u1 + cj.u1
      · have heq : Dm1 = 2 + bj.u1 + cj.u1 := by dsimp only [Dm1]; clear * - hnew; omega
        rw [heq]; exact (hnew_bd (by clear * - heq hDm1_3; omega)).1
      · have heq : Dm1 = Dm := by dsimp only [Dm1]; clear * - hnew; omega
        rw [heq]; rcases hDm_inv with h2' | ⟨hbd', _, _⟩
        · exfalso; clear * - h2' heq hDm1_3; omega
        · rcases hbd' with h1 | ⟨h1, h2'⟩
          · exact Or.inl (by clear * - h1 hb4_le; omega)
          · exact Or.inr ⟨by clear * - h1 hb4_le; omega, by clear * - h2' hb4_le; omega⟩
    · intro hb0
      have hb0_old : b4_pop = 0 := by clear * - hb0 hb4_le; omega
      by_cases hnew : Dm < 2 + bj.u1 + cj.u1
      · have heq : Dm1 = 2 + bj.u1 + cj.u1 := by dsimp only [Dm1]; clear * - hnew; omega
        rw [heq]; exact (hnew_bd (by clear * - heq hDm1_3; omega)).2 hb0
      · have heq : Dm1 = Dm := by dsimp only [Dm1]; clear * - hnew; omega
        rw [heq]; rcases hDm_inv with h2' | ⟨_, h0', _⟩
        · exfalso; clear * - h2' heq hDm1_3; omega
        · exact h0' hb0_old


private lemma s5_b4_c5_xb3_step_top {M Dm u0_init b4_pop : ℕ} (bf cf cn : List S5Item)
    (hM4 : 4 ≤ M) (hbfl : bf.length = M) (hcfl : cf.length = M) (hcnl : cn.length = M - 1)
    (hcflex : List.Pairwise s5LexItems cf) (hcnlex : List.Pairwise s5LexItems cn)
    (hcfrng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 5)
    (hc0_54 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∨ (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4)
    (hcfops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hcf5O0 : ∀ it ∈ cf, it.deg = 5 → s5ItemO it = 0)
    (hcf4O : ∀ it ∈ cf, it.deg = 4 → 0 < s5ItemO it → it.u1 ≤ u0_init ∧ s5ItemO it ≤ Dm)
    (hDm_d2 : ∀ z ∈ cf, z.deg = 2 → b4_pop = 0 → Dm ≤ 2 + z.u1)
    (hb4p_inv : 0 < b4_pop → 2 ≤ (bf.filter (fun z => decide (z.deg = 4))).length ∧
      (∀ it ∈ bf, it.deg = 4 → b4_pop ≤ it.u1) ∧
      ((bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 4 ∨ (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≠ 2))
    (hc5u0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 → (cf[0]'(by clear * - hM4 hcfl; omega)).u1 = u0_init)
    (hc4_top : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 → b4_pop = 0 ∧
      ∃ w ∈ cf, w.deg = 4 ∧ u0_init ≤ w.u1 ∧ 2 ≤ s5ItemO w ∧
        ∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z → s5ItemO z ≤ s5ItemO w)
    (jb hc jc : ℕ) (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M)
    (hcase :
      (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ jb = M - 1 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 3 ∧
        jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2 ∧
        (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧
        (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ hc) ∨
       (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 4 ∧
        3 ≤ (bf.filter (fun z => decide (z.deg = 4))).length ∧ (∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 → i ≤ jb) ∧
        (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 3 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).ops = [] ∧
        (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≠ 2 ∧
        (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧ 1 ≤ hc ∧
        (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ hc) ∨
       (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ jb = M - 1 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 4 ∧
        jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2 ∧
        (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 5 ∧ 1 ≤ hc ∧
        (∀ i (hi : i < M), (cf[i]'(by clear * - hi hcfl; omega)).deg = 5 → i ≤ hc) ∨
       (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 ∧ jb = M - 1 ∧ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 3 ∧
        jc = M - 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 2 ∧
        (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = 4 ∧ 2 ≤ (cf.filter (fun z => decide (z.deg = 4))).length ∧
        (s5ItemO (cf[hc]'(by clear * - hhcM hcfl; omega)) = 0 ∨
          (1 ≤ hc ∧ (∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z) ∧
            ∀ z ∈ cf, z.deg = 4 → s5ItemO (cf[hc]'(by clear * - hhcM hcfl; omega)) ≤ s5ItemO z)))
    (hcj_lt : (cf[jc]'(by clear * - hjcM hcfl; omega)).deg < (bf[jb]'(by clear * - hjbM hbfl; omega)).deg)
    (hdiff_le : (bf[jb]'(by clear * - hjbM hbfl; omega)).deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg + 3 ≤
      (cf[hc]'(by clear * - hhcM hcfl; omega)).deg)
    (hc0'_in : (⟨(cf[hc]'(by clear * - hhcM hcfl; omega)).deg -
        ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg),
      S5Op.pairC (bf[jb]'(by clear * - hjbM hbfl; omega)).deg (cf[jc]'(by clear * - hjcM hcfl; omega)).deg
        (bf[jb]'(by clear * - hjbM hbfl; omega)).ops (cf[jc]'(by clear * - hjcM hcfl; omega)).ops ::
        (cf[hc]'(by clear * - hhcM hcfl; omega)).ops⟩ : S5Item) ∈ cn)
    (hcneq : ((cf[jc]'(by clear * - hjcM hcfl; omega)) ::ₘ (cf[hc]'(by clear * - hhcM hcfl; omega)) ::ₘ (cn : Multiset S5Item)) =
      ((⟨(cf[hc]'(by clear * - hhcM hcfl; omega)).deg -
          ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg),
        S5Op.pairC (bf[jb]'(by clear * - hjbM hbfl; omega)).deg (cf[jc]'(by clear * - hjcM hcfl; omega)).deg
          (bf[jb]'(by clear * - hjbM hbfl; omega)).ops (cf[jc]'(by clear * - hjcM hcfl; omega)).ops ::
          (cf[hc]'(by clear * - hhcM hcfl; omega)).ops⟩ : S5Item) ::ₘ (cf : Multiset S5Item)))
    (hcn_sub : ∀ it ∈ cn, it = ⟨(cf[hc]'(by clear * - hhcM hcfl; omega)).deg -
        ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg),
      S5Op.pairC (bf[jb]'(by clear * - hjbM hbfl; omega)).deg (cf[jc]'(by clear * - hjcM hcfl; omega)).deg
        (bf[jb]'(by clear * - hjbM hbfl; omega)).ops (cf[jc]'(by clear * - hjcM hcfl; omega)).ops ::
        (cf[hc]'(by clear * - hhcM hcfl; omega)).ops⟩ ∨ it ∈ cf)
    (hc0'_O_raw : s5ItemO ⟨(cf[hc]'(by clear * - hhcM hcfl; omega)).deg -
        ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg),
      S5Op.pairC (bf[jb]'(by clear * - hjbM hbfl; omega)).deg (cf[jc]'(by clear * - hjcM hcfl; omega)).deg
        (bf[jb]'(by clear * - hjbM hbfl; omega)).ops (cf[jc]'(by clear * - hjcM hcfl; omega)).ops ::
        (cf[hc]'(by clear * - hhcM hcfl; omega)).ops⟩ =
      2 + (bf[jb]'(by clear * - hjbM hbfl; omega)).u1 + (cf[jc]'(by clear * - hjcM hcfl; omega)).u1 +
        s5ItemO (cf[hc]'(by clear * - hhcM hcfl; omega)))
    (hc0'_u1 : (⟨(cf[hc]'(by clear * - hhcM hcfl; omega)).deg -
        ((bf[jb]'(by clear * - hjbM hbfl; omega)).deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg),
      S5Op.pairC (bf[jb]'(by clear * - hjbM hbfl; omega)).deg (cf[jc]'(by clear * - hjcM hcfl; omega)).deg
        (bf[jb]'(by clear * - hjbM hbfl; omega)).ops (cf[jc]'(by clear * - hjcM hcfl; omega)).ops ::
        (cf[hc]'(by clear * - hhcM hcfl; omega)).ops⟩ : S5Item).u1 =
      (cf[hc]'(by clear * - hhcM hcfl; omega)).u1)
    (hcn_rng : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 5)
    (hcn_5O0 : ∀ it ∈ cn, it.deg = 5 → s5ItemO it = 0)
    (hcnops1 : ∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q) :
    ((cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 ∨ (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4) ∧
    ((cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 → (cn[0]'(by clear * - hM4 hcnl; omega)).u1 = u0_init) ∧
    ((cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4 →
      (if (bf[jb]'(by clear * - hjbM hbfl; omega)).deg = 4 then max b4_pop (bf[jb]'(by clear * - hjbM hbfl; omega)).u1 else b4_pop) = 0 ∧
      ∃ w ∈ cn, w.deg = 4 ∧ u0_init ≤ w.u1 ∧ 2 ≤ s5ItemO w ∧
        ∀ z ∈ cn, z.deg = 4 → 0 < s5ItemO z → s5ItemO z ≤ s5ItemO w) := by
  have hcpw := s5Lex_to_deg_pw hcflex
  let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
  let bj := bf[jb]'(by clear * - hjbM hbfl; omega)
  let cj := cf[jc]'(by clear * - hjcM hcfl; omega)
  let c0 := cf[hc]'(by clear * - hhcM hcfl; omega)
  let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
  let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
  let b4_pop1 := if bj.deg = 4 then max b4_pop bj.u1 else b4_pop
  change cj.deg < bj.deg at hcj_lt
  change bj.deg - cj.deg + 3 ≤ c0.deg at hdiff_le
  change c0' ∈ cn at hc0'_in
  change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (cf : Multiset S5Item)) at hcneq
  change ∀ it ∈ cn, it = c0' ∨ it ∈ cf at hcn_sub
  change s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 at hc0'_O_raw
  change c0'.u1 = c0.u1 at hc0'_u1
  have hc0_in_cn_if_ne : hc ≠ 0 → cf[0]'(by clear * - hM4 hcfl; omega) ∈ cn := fun hhc_ne0 => by
    have hm : (cf[0]'(by clear * - hM4 hcfl; omega)) ∈ (cf : Multiset S5Item) := Multiset.mem_coe.mpr (List.getElem_mem _)
    have hne_cj : cf[0]'(by clear * - hM4 hcfl; omega) ≠ cj := fun he => by
      have h1 := congrArg S5Item.deg he; dsimp only [cj] at h1
      rcases hcase with ⟨h5, _, _, _, h2, _⟩ | ⟨h5, _, _, _, h3, _⟩ | ⟨h5, _, _, _, h2, _⟩ | ⟨h4, _, _, _, h2, _⟩
      · clear * - h1 h5 h2; omega
      · clear * - h1 h5 h3; omega
      · clear * - h1 h5 h2; omega
      · clear * - h1 h4 h2; omega
    by_cases heq_c0 : cf[0]'(by clear * - hM4 hcfl; omega) = c0
    · have hcnt2 : 2 ≤ (cf : Multiset S5Item).count c0 := by
        rw [Multiset.coe_count, List.count_eq_length_filter]
        have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨hc, hhcM⟩} : Finset (Fin M)) ⊆
            Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl; exact heq_c0; rfl
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair (by intro h; exact hhc_ne0 (congrArg Fin.val h).symm)] at hcard
        have hlen : (cf.filter (· == c0)).length = (Finset.univ.filter (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega) = c0)).card := by
          have hof : cf = List.ofFn (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
            apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
          conv_lhs => rw [hof]
          rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
          congr 1; ext i; simp [Function.comp]
        clear * - hcard hlen; omega
      have hne_c0_cj : c0 ≠ cj := by rw [heq_c0] at hne_cj; exact hne_cj
      have h1 := congrArg (Multiset.count c0) hcneq
      rw [Multiset.count_cons_of_ne hne_c0_cj, Multiset.count_cons_self,
        Multiset.count_cons_of_ne (by intro he; have := congrArg S5Item.deg he; dsimp only [c0'] at this; clear * - this hcj_lt hdiff_le; omega)] at h1
      rw [heq_c0]; exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hcnt2; omega))
    · have h1 := congrArg (Multiset.count (cf[0]'(by clear * - hM4 hcfl; omega))) hcneq
      rw [Multiset.count_cons_of_ne hne_cj, Multiset.count_cons_of_ne heq_c0] at h1
      have hpos : 1 ≤ (cf : Multiset S5Item).count (cf[0]'(by clear * - hM4 hcfl; omega)) := Multiset.count_pos.mpr hm
      have hpos' : 1 ≤ (cn : Multiset S5Item).count (cf[0]'(by clear * - hM4 hcfl; omega)) := by
        by_cases he' : cf[0]'(by clear * - hM4 hcfl; omega) = c0'
        · rw [he']; exact Multiset.count_pos.mpr (Multiset.mem_coe.mpr hc0'_in)
        · rw [Multiset.count_cons_of_ne he'] at h1; clear * - h1 hpos; omega
      exact Multiset.mem_coe.mp (Multiset.count_pos.mp hpos')
  have hcn_0_54 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 ∨ (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4 := by
    rcases hcase with ⟨hc0_5, _, h3b, _, h2, h5c, hi5_last⟩ | ⟨hc0_5, _, _, _, _, _, _, _, hc_ge1, _⟩ | ⟨hc0_5, _, _, _, _, _, hc_ge1, _⟩ | ⟨hc0_4, _, h3b, _, h2, h4c, hk4_2, _⟩
    · by_cases hhc0 : hc = 0
      · right
        have hc0'_4 : c0'.deg = 4 := by dsimp only [c0']; rw [h3b, h2, h5c]
        have hge4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
          rcases List.getElem_of_mem hc0'_in with ⟨i, hi, hi_eq⟩
          cases i with
          | zero => rw [hi_eq, hc0'_4]
          | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
            dsimp only [s5LexItems] at hrel; rw [hi_eq, hc0'_4] at hrel; clear * - hrel; omega
        have hle4 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 4 := by
          rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with he | hm
          · rw [he, hc0'_4]
          · by_contra hgt4
            have h5 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 := by
              have := (hcfrng _ hm).2; clear * - this hgt4; omega
            rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
            have hi0 : i = 0 := by have := hi5_last i (by clear * - hi hcfl; omega) (by rw [hi_eq]; exact h5); clear * - this hhc0; omega
            have hcn0_eq : cn[0]'(by clear * - hM4 hcnl; omega) = c0 := by rw [← hi_eq]; dsimp only [c0]; simp [hhc0, hi0]
            have hcnt1 : (cf : Multiset S5Item).count c0 = 1 := by
              rw [Multiset.coe_count, List.count_eq_length_filter]
              have hlen : (cf.filter (· == c0)).length = (Finset.univ.filter (fun m : Fin M => cf[m.val]'(by clear * - m hcfl; omega) = c0)).card := by
                have hof : cf = List.ofFn (fun m : Fin M => cf[m.val]'(by clear * - m hcfl; omega)) := by
                  apply List.ext_getElem (by simp [hcfl]); intro m hm' _; simp
                conv_lhs => rw [hof]
                rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                congr 1; ext m; simp [Function.comp]
              rw [hlen]
              have hsub : Finset.univ.filter (fun m : Fin M => cf[m.val]'(by clear * - m hcfl; omega) = c0) = {⟨0, by clear * - hM4; omega⟩} := by
                ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                constructor
                · intro he; exact Fin.ext (by dsimp only; have := hi5_last m.val m.isLt (by rw [he]; exact h5c); clear * - this hhc0; omega)
                · rintro rfl; dsimp only [c0]; simp [hhc0]
              rw [hsub, Finset.card_singleton]
            have h1 := congrArg (Multiset.count c0) hcneq
            rw [Multiset.count_cons_of_ne (by intro he; have := congrArg S5Item.deg he; dsimp only [c0, cj] at this; clear * - this h2 h5c; omega),
              Multiset.count_cons_self, Multiset.count_cons_of_ne (by intro he; have := congrArg S5Item.deg he; dsimp only [c0] at this; clear * - this hc0'_4 h5c; omega),
              hcnt1] at h1
            have hpos : 1 ≤ (cn : Multiset S5Item).count c0 := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (by rw [← hcn0_eq]; exact List.getElem_mem _))
            clear * - h1 hpos; omega
        clear * - hge4 hle4; omega
      · left
        have hle5 := (hcn_rng _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))).2
        rcases List.getElem_of_mem (hc0_in_cn_if_ne hhc0) with ⟨i, hi, hi_eq⟩
        have hge5 : 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
          cases i with
          | zero => rw [hi_eq, hc0_5]
          | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
            dsimp only [s5LexItems] at hrel; rw [hi_eq, hc0_5] at hrel; clear * - hrel; omega
        clear * - hle5 hge5; omega
    · left
      have hle5 := (hcn_rng _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))).2
      rcases List.getElem_of_mem (hc0_in_cn_if_ne (by clear * - hc_ge1; omega)) with ⟨i, hi, hi_eq⟩
      have hge5 : 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        cases i with
        | zero => rw [hi_eq, hc0_5]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
          dsimp only [s5LexItems] at hrel; rw [hi_eq, hc0_5] at hrel; clear * - hrel; omega
      clear * - hle5 hge5; omega
    · left
      have hle5 := (hcn_rng _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))).2
      rcases List.getElem_of_mem (hc0_in_cn_if_ne (by clear * - hc_ge1; omega)) with ⟨i, hi, hi_eq⟩
      have hge5 : 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        cases i with
        | zero => rw [hi_eq, hc0_5]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
          dsimp only [s5LexItems] at hrel; rw [hi_eq, hc0_5] at hrel; clear * - hrel; omega
      clear * - hle5 hge5; omega
    · right
      have hk4n : (cn.filter (fun z => decide (z.deg = 4))).length + 1 = k4 := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 4)).card) hcneq
        have hc0'_3 : c0'.deg = 3 := by dsimp only [c0', bj, cj, c0]; rw [h3b, h2, h4c]
        have hcj_n4 : ¬ (cj.deg = 4) := by dsimp only [cj]; clear * - h2; omega
        have hc0_4' : c0.deg = 4 := h4c
        have hc0'_n4 : ¬ (c0'.deg = 4) := by clear * - hc0'_3; omega
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
          hcj_n4, hc0_4', hc0'_n4, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, Multiset.card_zero] at h1
        dsimp only [k4]; clear * - h1; omega
      have hex4 : ∃ z ∈ cn, z.deg = 4 := by
        have hex := List.exists_mem_of_ne_nil (cn.filter (fun z => decide (z.deg = 4))) (List.ne_nil_of_length_pos (by clear * - hk4n hk4_2; omega))
        rcases hex with ⟨z, hzf⟩
        rcases List.mem_filter.mp hzf with ⟨hz, hzp⟩; exact ⟨z, hz, by simpa using hzp⟩
      rcases hex4 with ⟨z4, hz4_in, hz4_d⟩
      have hge4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        rcases List.getElem_of_mem hz4_in with ⟨i, hi, hi_eq⟩
        cases i with
        | zero => rw [hi_eq, hz4_d]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
          dsimp only [s5LexItems] at hrel; rw [hi_eq, hz4_d] at hrel; clear * - hrel; omega
      have hle4 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 4 := by
        rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with he | hm
        · rw [he]; dsimp only [c0', c0]; clear * - h4c; omega
        · rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
          cases i with
          | zero => rw [← hi_eq, hc0_4]
          | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; rw [← hi_eq]; clear * - this hc0_4; omega
      clear * - hge4 hle4; omega
  have hcn_c5u0 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 → (cn[0]'(by clear * - hM4 hcnl; omega)).u1 = u0_init := fun hcn0_5 => by
    have hcf0_5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 := by
      rcases hc0_54 with h5 | h4
      · exact h5
      · exfalso
        rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with he | hm
        · have hdeg := congrArg S5Item.deg he; rw [hcn0_5] at hdeg; dsimp only [c0'] at hdeg
          have hle5 := (hcfrng c0 (List.getElem_mem _)).2; clear * - hle5 hdeg hcj_lt; omega
        · rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
          cases i with
          | zero => rw [← hi_eq] at hcn0_5; clear * - hcn0_5 h4; omega
          | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; rw [hi_eq] at this; clear * - this hcn0_5 h4; omega
    have hcn0_cf : cn[0]'(by clear * - hM4 hcnl; omega) ∈ cf := by
      rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with he | hm
      · exfalso; have hdeg := congrArg S5Item.deg he; rw [hcn0_5] at hdeg; dsimp only [c0'] at hdeg
        have hle5 := (hcfrng c0 (List.getElem_mem _)).2; clear * - hle5 hdeg hcj_lt; omega
      · exact hm
    have hle_u0 : (cn[0]'(by clear * - hM4 hcnl; omega)).u1 ≤ u0_init := by
      rcases List.getElem_of_mem hcn0_cf with ⟨i, hi, hi_eq⟩
      have hO0_i := hcf5O0 _ (List.getElem_mem (l := cf) (n := i) hi) (by rw [hi_eq]; exact hcn0_5)
      have hO0_0 := hcf5O0 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hcf0_5
      have hsp_i := s5Item_dF_eq_u1_add_O (cf[i]'hi) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
      have hsp_0 := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
      have hle : (cf[i]'hi).dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF := by
        cases i with
        | zero => exact le_rfl
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcflex 0 (j + 1) (by clear * - hM4 hcfl; omega) hi (by omega)
          rw [hi_eq]; dsimp only [s5LexItems] at hrel; rw [hi_eq] at hrel; clear * - hrel hcf0_5 hcn0_5; omega
      rw [← hi_eq]; have h0eq := hc5u0 hcf0_5; clear * - hle hO0_i hO0_0 hsp_i hsp_0 h0eq; omega
    have hge_u0 : u0_init ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).u1 := by
      have hhc_ne0 : hc ≠ 0 := fun hhc0 => by
        rcases hcase with ⟨_, _, _, _, h2, h5c, hi5_last⟩ | ⟨_, _, _, _, _, _, _, _, hc_ge1, _⟩ | ⟨_, _, _, _, _, _, hc_ge1, _⟩ | ⟨h4, _⟩
        · rcases List.getElem_of_mem hcn0_cf with ⟨i, hi, hi_eq⟩
          have hi0 : i = 0 := by have := hi5_last i (by clear * - hi hcfl; omega) (by rw [hi_eq]; exact hcn0_5); clear * - this hhc0; omega
          have hcn0_eq : cn[0]'(by clear * - hM4 hcnl; omega) = c0 := by rw [← hi_eq]; dsimp only [c0]; simp [hhc0, hi0]
          have hcnt1 : (cf : Multiset S5Item).count c0 = 1 := by
            rw [Multiset.coe_count, List.count_eq_length_filter]
            have hlen : (cf.filter (· == c0)).length = (Finset.univ.filter (fun m : Fin M => cf[m.val]'(by clear * - m hcfl; omega) = c0)).card := by
              have hof : cf = List.ofFn (fun m : Fin M => cf[m.val]'(by clear * - m hcfl; omega)) := by
                apply List.ext_getElem (by simp [hcfl]); intro m hm' _; simp
              conv_lhs => rw [hof]
              rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
              congr 1; ext m; simp [Function.comp]
            rw [hlen]
            have hsub : Finset.univ.filter (fun m : Fin M => cf[m.val]'(by clear * - m hcfl; omega) = c0) = {⟨0, by clear * - hM4; omega⟩} := by
              ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro he; exact Fin.ext (by dsimp only; have := hi5_last m.val m.isLt (by rw [he]; exact h5c); clear * - this hhc0; omega)
              · rintro rfl; dsimp only [c0]; simp [hhc0]
            rw [hsub, Finset.card_singleton]
          have h1 := congrArg (Multiset.count c0) hcneq
          rw [Multiset.count_cons_of_ne (by intro he; have := congrArg S5Item.deg he; dsimp only [c0, cj] at this; clear * - this h2 h5c; omega),
            Multiset.count_cons_self, Multiset.count_cons_of_ne (by intro he; have := congrArg S5Item.deg he; dsimp only [c0, c0'] at this; clear * - this hcj_lt h5c; omega),
            hcnt1] at h1
          have hpos : 1 ≤ (cn : Multiset S5Item).count c0 := Multiset.count_pos.mpr (Multiset.mem_coe.mpr (by rw [← hcn0_eq]; exact List.getElem_mem _))
          clear * - h1 hpos; omega
        · clear * - hc_ge1 hhc0; omega
        · clear * - hc_ge1 hhc0; omega
        · clear * - h4 hcf0_5; omega
      rcases List.getElem_of_mem (hc0_in_cn_if_ne hhc_ne0) with ⟨i, hi, hi_eq⟩
      have hO0_0 := hcn_5O0 _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) hcn0_5
      have hO0_i := hcf5O0 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hcf0_5
      have hsp_0 := s5Item_dF_eq_u1_add_O (cn[0]'(by clear * - hM4 hcnl; omega)) (fun q hq => hcnops1 _ (List.getElem_mem _) q hq)
      have hsp_i := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
      have hge : (cf[0]'(by clear * - hM4 hcfl; omega)).dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := by
        cases i with
        | zero => rw [hi_eq]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
          dsimp only [s5LexItems] at hrel; rw [hi_eq] at hrel; clear * - hrel hcf0_5 hcn0_5; omega
      have h0eq := hc5u0 hcf0_5; clear * - hge hO0_0 hO0_i hsp_0 hsp_i h0eq; omega
    clear * - hle_u0 hge_u0; omega
  have hcn_c4_top : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4 → b4_pop1 = 0 ∧
      ∃ w ∈ cn, w.deg = 4 ∧ u0_init ≤ w.u1 ∧ 2 ≤ s5ItemO w ∧
        ∀ z ∈ cn, z.deg = 4 → 0 < s5ItemO z → s5ItemO z ≤ s5ItemO w := fun hcn0_4 => by
    rcases hc0_54 with hcf0_5 | hcf0_4
    · have hhc0 : hc = 0 := by
        by_contra hne0
        rcases List.getElem_of_mem (hc0_in_cn_if_ne hne0) with ⟨i, hi, hi_eq⟩
        have hge5 : 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
          cases i with
          | zero => rw [hi_eq, hcf0_5]
          | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hi (by omega)
            dsimp only [s5LexItems] at hrel; rw [hi_eq, hcf0_5] at hrel; clear * - hrel; omega
        clear * - hge5 hcn0_4; omega
      have hbr1 : jb = M - 1 ∧ bj.deg = 3 ∧ jc = M - 1 ∧ cj.deg = 2 ∧ c0.deg = 5 := by
        rcases hcase with ⟨_, hjb, h3b, hjc, h2, h5c, _⟩ | ⟨_, _, _, _, _, _, _, _, hc_ge1, _⟩ | ⟨_, _, _, _, _, _, hc_ge1, _⟩ | ⟨h4, _⟩
        · exact ⟨hjb, h3b, hjc, h2, h5c⟩
        · exfalso; clear * - hc_ge1 hhc0; omega
        · exfalso; clear * - hc_ge1 hhc0; omega
        · exfalso; clear * - h4 hcf0_5; omega
      have hb4p0 : b4_pop = 0 := by
        by_contra hp; rcases (hb4p_inv (by clear * - hp; omega)).2.2 with h4l | hnl2
        · have := hbr1.2.1; dsimp only [bj] at this; simp only [hbr1.1] at this; clear * - this h4l; omega
        · have := hbr1.2.2.2.1; dsimp only [cj] at this; simp only [hbr1.2.2.1] at this; exact hnl2 this
      have hb4p1_0 : b4_pop1 = 0 := by dsimp only [b4_pop1]; simp [show ¬ bj.deg = 4 by clear * - hbr1; omega, hb4p0]
      have hc0_O0 : s5ItemO c0 = 0 := hcf5O0 c0 (List.getElem_mem _) hbr1.2.2.2.2
      have hc0'_4 : c0'.deg = 4 := by dsimp only [c0']; rw [hbr1.2.1, hbr1.2.2.2.1, hbr1.2.2.2.2]
      have hc0'_u0 : c0'.u1 = u0_init := by rw [hc0'_u1]; dsimp only [c0]; simp only [hhc0]; exact hc5u0 hcf0_5
      have hDm_le := hDm_d2 cj (List.getElem_mem _) hbr1.2.2.2.1 hb4p0
      refine ⟨hb4p1_0, c0', hc0'_in, hc0'_4, le_of_eq hc0'_u0.symm, by rw [hc0'_O_raw, hc0_O0]; omega, fun z hz hz4 hzO => ?_⟩
      rcases hcn_sub z hz with rfl | hm
      · exact le_rfl
      · have hz_le := (hcf4O z hm hz4 hzO).2; rw [hc0'_O_raw, hc0_O0]; clear * - hz_le hDm_le; omega
    · rcases hc4_top hcf0_4 with ⟨hb4p_0, w, hw_in, hw4, hwu0, hwO2, hwOmax⟩
      have hbr4 : bj.deg = 3 ∧ cj.deg = 2 ∧ c0.deg = 4 ∧ (s5ItemO c0 = 0 ∨ (1 ≤ hc ∧ (∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z) ∧ ∀ z ∈ cf, z.deg = 4 → s5ItemO c0 ≤ s5ItemO z)) := by
        rcases hcase with ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨_, _, h3b, _, h2, h4c, _, h4o⟩
        · exfalso; clear * - h5 hcf0_4; omega
        · exfalso; clear * - h5 hcf0_4; omega
        · exfalso; clear * - h5 hcf0_4; omega
        · exact ⟨h3b, h2, h4c, h4o⟩
      have hb4p1_0 : b4_pop1 = 0 := by dsimp only [b4_pop1]; simp [show ¬ bj.deg = 4 by clear * - hbr4; omega, hb4p_0]
      have hc0'_3 : c0'.deg = 3 := by dsimp only [c0']; rw [hbr4.1, hbr4.2.1, hbr4.2.2.1]
      refine ⟨hb4p1_0, ?_⟩
      rcases hbr4.2.2.2 with hO0 | ⟨hc_ge1, hall4O, _⟩
      · have hne_c0 : w ≠ c0 := fun he => by rw [he] at hwO2; clear * - hwO2 hO0; omega
        have hne_cj : w ≠ cj := fun he => by have := congrArg S5Item.deg he; clear * - this hw4 hbr4; omega
        have h1 := congrArg (Multiset.count w) hcneq
        rw [Multiset.count_cons_of_ne hne_cj, Multiset.count_cons_of_ne hne_c0,
          Multiset.count_cons_of_ne (by intro he; have := congrArg S5Item.deg he; clear * - this hw4 hc0'_3; omega)] at h1
        have hpos : 1 ≤ (cf : Multiset S5Item).count w := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hw_in)
        refine ⟨w, Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hpos; omega)), hw4, hwu0, hwO2, fun z hz hz4 hzO => ?_⟩
        rcases hcn_sub z hz with rfl | hm
        · exfalso; clear * - hz4 hc0'_3; omega
        · exact hwOmax z hm hz4 hzO
      · have hO0_pos := hall4O _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hcf0_4
        have h0_u1 := (hcf4O _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hcf0_4 hO0_pos).1
        have hsp0 := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
        have hspw := s5Item_dF_eq_u1_add_O w (fun q hq => (hcfops w hw_in q hq).1)
        have hc0_ge_w : w.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF := by
          rcases List.getElem_of_mem hw_in with ⟨iw, hiw, hiw_eq⟩
          cases iw with
          | zero => rw [hiw_eq]
          | succ m =>
            have hrel := List.pairwise_iff_getElem.mp hcflex 0 (m + 1) (by clear * - hM4 hcfl; omega) hiw (by omega)
            dsimp only [s5LexItems] at hrel; rw [hiw_eq] at hrel; clear * - hrel hcf0_4 hw4; omega
        have hO0_ge_w : s5ItemO w ≤ s5ItemO (cf[0]'(by clear * - hM4 hcfl; omega)) := by clear * - h0_u1 hwu0 hsp0 hspw hc0_ge_w; omega
        have hO0_le_w := hwOmax _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hcf0_4 hO0_pos
        refine ⟨cf[0]'(by clear * - hM4 hcfl; omega), hc0_in_cn_if_ne (by clear * - hc_ge1; omega), hcf0_4,
          by clear * - hwu0 hO0_le_w hsp0 hspw hc0_ge_w; omega, le_trans hwO2 hO0_ge_w, fun z hz hz4 hzO => ?_⟩
        rcases hcn_sub z hz with rfl | hm
        · exfalso; clear * - hz4 hc0'_3; omega
        · exact le_trans (hwOmax z hm hz4 hzO) hO0_ge_w
  exact ⟨hcn_0_54, hcn_c5u0, hcn_c4_top⟩


private lemma s5_F3A_b4_c5_xb3_loop :
    ∀ (k_steps : ℕ) {M b₁ c₁ sr Dm u0_init b4_pop : ℕ} (bf cf : List S5Item),
      M ≤ k_steps → (hM3 : 3 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
      (hbfl : bf.length = M) → (hcfl : cf.length = M) →
      List.Pairwise s5LexItems bf → List.Pairwise s5LexItems cf →
      (∀ it ∈ bf, it.valid true) → (∀ it ∈ cf, it.valid false) →
      (∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 4) →
      (bf[0]'(by clear * - hM3 hbfl; omega)).deg = 4 →
      (∀ it ∈ bf, it.deg = 3 → it.ops = []) →
      (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 5) →
      ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 5 ∨ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4) →
      (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ cf, it.deg = 5 → s5ItemO it = 0) →
      (∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧ it.deg ≤ 4) →
      (∀ it ∈ cf, it.deg = 4 → 0 < s5ItemO it → it.u1 ≤ u0_init ∧ s5ItemO it ≤ Dm) →
      (∀ it ∈ cf, it.deg = 3 → 0 < s5ItemO it → s5ItemO it ≤ Dm ∨
        (it.u1 ≤ u0_init ∧ ∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z ∧ s5ItemO it ≤ s5ItemO z + Dm)) →
      ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 5 → ∀ it ∈ cf, s5ItemO it ≤ Dm) →
      ((∃ z ∈ cf, z.deg = 4 ∧ s5ItemO z = 0) → ∀ it ∈ cf, s5ItemO it ≤ Dm) →
      (∀ z ∈ cf, z.deg = 2 → s5ItemO z = 0 ∧ z.u1 ≤ u0_init + 1) →
      (∀ z ∈ cf, z.deg = 2 → b4_pop = 0 → Dm ≤ 2 + z.u1) →
      (0 < b4_pop → 2 ≤ (bf.filter (fun z => decide (z.deg = 4))).length ∧
        (∀ it ∈ bf, it.deg = 4 → b4_pop ≤ it.u1) ∧
        ((bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg = 4 ∨ (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg ≠ 2)) →
      ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 5 → (cf[0]'(by clear * - hM3 hcfl; omega)).u1 = u0_init) →
      ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 → b4_pop = 0 ∧
        ∃ w ∈ cf, w.deg = 4 ∧ u0_init ≤ w.u1 ∧ 2 ≤ s5ItemO w ∧
          ∀ z ∈ cf, z.deg = 4 → 0 < s5ItemO z → s5ItemO z ≤ s5ItemO w) →
      (Dm ≤ 2 ∨ ((Dm ≤ 2 + b4_pop ∨ (Dm ≤ 3 + b4_pop + u0_init ∧ Dm ≤ b4_pop + c₁)) ∧
        (b4_pop = 0 → Dm ≤ 3 + u0_init ∧ Dm ≤ c₁) ∧ (∃ y ∈ cf, Dm ≤ s5ItemO y))) →
      (∃ w ∈ cf, 3 ≤ w.deg ∧ u0_init ≤ w.u1) →
      (3 + sr + s5ItemsU1 cf ≤ M + c₁) →
      ((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 5 → 3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁) →
      (3 + sr + s5ItemsDF bf ≤ M + b₁) →
      (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      ∃ (bf' cf' : List S5Item) (M' srf Dmf b4p' : ℕ)
        (hM3' : 3 ≤ M') (_ : M' ≤ M) (hbfl' : bf'.length = M') (hcfl' : cf'.length = M'), 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf' ∧ List.Pairwise s5LexItems cf' ∧
        (∀ it ∈ bf', it.valid true) ∧ (∀ it ∈ cf', it.valid false) ∧
        (∀ it ∈ bf', 3 ≤ it.deg ∧ it.deg ≤ 4) ∧ (bf'[0]'(by clear * - hM3' hbfl'; omega)).deg = 4 ∧
        (∀ it ∈ bf', it.deg = 3 → it.ops = []) ∧
        (∀ it ∈ bf', ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf', 2 ≤ it.deg ∧ it.deg ≤ 5) ∧
        ((cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 5 ∨ (cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 4) ∧
        (∀ it ∈ cf', ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ it ∈ cf', 0 < s5ItemO it → 3 ≤ it.deg ∧ it.deg ≤ 4) ∧
        (∀ it ∈ cf', s5ItemO it ≤ s5ItemO (cf'[0]'(by clear * - hM3' hcfl'; omega)) + Dmf ∧
          ((cf'[0]'(by clear * - hM3' hcfl'; omega)).dF + Dmf < it.dF → s5ItemO it ≤ Dmf)) ∧
        (∀ z ∈ cf', z.deg = 2 → s5ItemO z = 0 ∧ z.u1 ≤ u0_init + 1) ∧
        (0 < b4p' → 2 ≤ (bf'.filter (fun z => decide (z.deg = 4))).length ∧
          (∀ it ∈ bf', it.deg = 4 → b4p' ≤ it.u1)) ∧
        ((cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 5 → (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 = u0_init) ∧
        ((cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 4 → b4p' = 0 ∧ u0_init ≤ (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 ∧
          2 + u0_init ≤ (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF) ∧
        (Dmf ≤ 2 ∨ ((Dmf ≤ 2 + b4p' ∨ (Dmf ≤ 3 + b4p' + u0_init ∧ Dmf ≤ b4p' + c₁)) ∧
          (b4p' = 0 → Dmf ≤ 3 + u0_init ∧ Dmf ≤ c₁) ∧ (∃ y ∈ cf', Dmf ≤ s5ItemO y))) ∧
        (∃ w ∈ cf', 3 ≤ w.deg ∧ u0_init ≤ w.u1) ∧
        (3 + srf + s5ItemsDF bf' ≤ M' + b₁) ∧
        (bf'.map S5Item.deg).sum = (2 * M' + 1) + srf + c₁ ∧
        (bf'.map S5Item.deg).sum + b₁ = (cf'.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' =
          s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
        s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' =
          s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
        srf + s5ItemsDS bf' + s5ItemsDS cf' = sr + s5ItemsDS bf + s5ItemsDS cf ∧
        (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
        srf + 3 ≤ M' + c₁ ∧ srf + 3 ≤ M' + b₁ ∧
        (M' = 3 ∨ (srf ≤ s5DcapAll bf' cf' ∧ (Dmf ≤ 2 ∨ (cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 5 ∨
          srf ≤ s5DcapInt bf' cf' ∨ Dmf - 2 ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF + (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1))) := by
  intro k_steps
  induction k_steps with
  | zero => intro M _ _ _ _ _ _ _ _ hM0 hM3; exfalso; clear * - hM0 hM3; omega
  | succ k ih =>
    intro M b₁ c₁ sr Dm u0_init b4_pop bf cf hMk hM3 hb1 hc1 hDm1 hbfl hcfl hbflex hcflex hbfall hcfall
      hbfrng hbf0 hbf3clean hbfop1 hcfrng hc0_54 hcfops hcf5O0 hcfOdeg hcf4O hcf3O hnodbl5 hnodbl40
      hcfd2 hDm_d2 hb4p_inv hc5u0 hc4_top hDm_inv hw_u0 hub_c hub_c3 hub_b hs1 hs2 hsrc hsrb
    have hbpw := s5Lex_to_deg_pw hbflex
    have hcpw := s5Lex_to_deg_pw hcflex
    have hc4_c0_props : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 →
        b4_pop = 0 ∧ u0_init ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).u1 ∧
        2 + u0_init ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF := fun hc0_4 => by
      rcases hc4_top hc0_4 with ⟨hb0, w, hw_in, hw4, hwu0, hwO2, hwOmax⟩
      have hspw := s5Item_dF_eq_u1_add_O w (fun op hop => (hcfops w hw_in op hop).1)
      have hsp0 := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM3 hcfl; omega)) (fun op hop => (hcfops _ (List.getElem_mem _) op hop).1)
      have hc0_ge_w : w.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF := by
        rcases List.getElem_of_mem hw_in with ⟨iw, hiw, hiw_eq⟩
        cases iw with
        | zero => rw [hiw_eq]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcflex 0 (j + 1) (by clear * - hM3 hcfl; omega) hiw (by omega)
          dsimp only [s5LexItems] at hrel; rw [hiw_eq] at hrel; clear * - hrel hc0_4 hw4; omega
      have hu1_ge : u0_init ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).u1 := by
        by_cases hO0 : s5ItemO (cf[0]'(by clear * - hM3 hcfl; omega)) = 0
        · clear * - hc0_ge_w hspw hsp0 hO0 hwu0 hwO2; omega
        · have hOmax := hwOmax _ (List.getElem_mem _) hc0_4 (by clear * - hO0; omega)
          clear * - hc0_ge_w hspw hsp0 hOmax hwu0; omega
      exact ⟨hb0, hu1_ge, by clear * - hc0_ge_w hspw hwu0 hwO2; omega⟩
    have hO_term : ∀ it ∈ cf, s5ItemO it ≤ s5ItemO (cf[0]'(by clear * - hM3 hcfl; omega)) + Dm ∧
        ((cf[0]'(by clear * - hM3 hcfl; omega)).dF + Dm < it.dF → s5ItemO it ≤ Dm) := fun it hit => by
      by_cases hle : s5ItemO it ≤ Dm
      · exact ⟨by clear * - hle; omega, fun _ => hle⟩
      · have hgt : Dm < s5ItemO it := by clear * - hle; omega
        have hc0_4 : (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 4 := by
          rcases hc0_54 with h5 | h4
          · exfalso; have := hnodbl5 h5 it hit; clear * - this hgt; omega
          · exact h4
        have h3 : it.deg = 3 := by
          rcases hcfOdeg it hit (by clear * - hgt hDm1; omega) with ⟨hg3, hl4⟩
          by_cases h4i : it.deg = 4
          · exfalso; have := (hcf4O it hit h4i (by clear * - hgt hDm1; omega)).2; clear * - this hgt; omega
          · clear * - hg3 hl4 h4i; omega
        rcases hcf3O it hit h3 (by clear * - hgt hDm1; omega) with hle' | ⟨hiu0, hall4⟩
        · exfalso; clear * - hle' hgt; omega
        · have h0 := hall4 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega)) hc0_4
          refine ⟨h0.2, fun hbig => ?_⟩
          exfalso
          have hu0 := (hc4_c0_props hc0_4).2.1
          have hsp0 := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM3 hcfl; omega)) (fun op hop => (hcfops _ (List.getElem_mem _) op hop).1)
          have hspi := s5Item_dF_eq_u1_add_O it (fun op hop => (hcfops it hit op hop).1)
          clear * - hbig hiu0 hu0 h0 hsp0 hspi; omega
    by_cases hdone : M = 3 ∨ (sr ≤ s5DcapAll bf cf ∧ (Dm ≤ 2 ∨ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 5 ∨
        sr ≤ s5DcapInt bf cf ∨ Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + (cf[0]'(by clear * - hM3 hcfl; omega)).u1))
    · exact ⟨bf, cf, M, sr, Dm, b4_pop, hM3, le_rfl, hbfl, hcfl, hDm1, hbflex, hcflex, hbfall, hcfall,
        hbfrng, hbf0, hbf3clean, hbfop1, hcfrng, hc0_54, hcfops, hcfOdeg, hO_term,
        fun z hz h2 => hcfd2 z hz h2,
        fun hp => ⟨(hb4p_inv hp).1, (hb4p_inv hp).2.1⟩, hc5u0, hc4_c0_props, hDm_inv, hw_u0, hub_b,
        hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hdone⟩
    · push Not at hdone; rcases hdone with ⟨hMne3, hnot_term⟩
      have hM4 : 4 ≤ M := by clear * - hM3 hMne3; omega
      have hid := s5_b4_c5_xb3_dcap_id bf cf (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbfrng hcfrng hbf0
        (by rcases hc0_54 with h | h <;> omega)
      dsimp only at hid
      let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
      let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
      let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
      let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
      let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
      have ha4_pos : 1 ≤ a4 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega), by simp [hbf0]⟩)
      have ha4_leM : a4 ≤ M := by rw [← hbfl]; exact List.length_filter_le _ _
      have hsr_c1 : sr + c₁ = M + a4 - 1 := by clear * - hid hs1; omega
      have hsr_b1 : sr + b₁ = 3 * k5 + 2 * k4 + k3 - 1 := by clear * - hid hs1 hs2; omega
      have hsr_gt_int : s5DcapInt bf cf < sr := by
        by_cases hover : s5DcapAll bf cf < sr
        · clear * - hover hid; omega
        · have hle : sr ≤ s5DcapAll bf cf := by clear * - hover; omega
          have h4cond := hnot_term hle
          clear * - h4cond; omega
      have hsr_ge1 : 1 ≤ sr := by clear * - hsr_gt_int; omega
      have hstep_choice := s5_b4_c5_xb3_step_choice bf cf hM4 hb1 hc1 hbfl hcfl hbflex hcflex
        hbfrng hbf0 hcfrng hc0_54 hcfops hcf4O hc4_top hub_c3 hs1 hs2 hsr_gt_int
        (fun hc0_5 => by by_contra hle; exact (hnot_term (by clear * - hle; omega)).2.1 hc0_5)
      rcases hstep_choice with ⟨jb, hc, jc, hjbM, hhcM, hjcM, hjc_ne, hcase⟩
      let bj := bf[jb]'(by clear * - hjbM hbfl; omega)
      let cj := cf[jc]'(by clear * - hjcM hcfl; omega)
      let c0 := cf[hc]'(by clear * - hhcM hcfl; omega)
      have hcj_O0 : s5ItemO cj = 0 := by
        dsimp only [cj]
        rcases hcase with ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, _, _, hnil, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩
        · exact (hcfd2 _ (List.getElem_mem _) h2).1
        · simp [s5ItemO, hnil]
        · exact (hcfd2 _ (List.getElem_mem _) h2).1
        · exact (hcfd2 _ (List.getElem_mem _) h2).1
      have hcj_op1 : ∀ op ∈ cj.ops, s5OpDF op = 1 := fun op hop => by
        have h1 := (hcfops cj (List.getElem_mem _) op hop).1
        have hno2 : ¬ 2 ≤ s5OpDF op := fun h2 => by
          have hmem : s5OpDF op ∈ (cj.ops.filter (fun q => decide (2 ≤ s5OpDF q))).map s5OpDF :=
            List.mem_map_of_mem ((List.mem_filter (p := fun q => decide (2 ≤ s5OpDF q))).mpr ⟨hop, decide_eq_true h2⟩)
          have hle := List.le_sum_of_mem hmem
          dsimp only [s5ItemO] at hcj_O0; clear * - hle h2 hcj_O0; omega
        clear * - h1 hno2; omega
      have hcj_lt : cj.deg < bj.deg := by
        dsimp only [bj, cj]
        rcases hcase with ⟨_, _, h3, _, h2, _⟩ | ⟨_, h4, _, _, h3, _⟩ | ⟨_, _, h4, _, h2, _⟩ | ⟨_, _, h3, _, h2, _⟩ <;> omega
      have hdiff_le : bj.deg - cj.deg + 3 ≤ c0.deg := by
        dsimp only [bj, cj, c0]
        rcases hcase with ⟨_, _, h3, _, h2, h5, _⟩ | ⟨_, h4, _, _, h3, _, _, h5, _⟩ | ⟨_, _, h4, _, h2, h5, _⟩ | ⟨_, _, h3, _, h2, h4, _⟩ <;> omega
      have hsr_ge_b : bj.deg - 2 ≤ sr := by
        dsimp only [bj]
        rcases hcase with ⟨_, _, h3, _⟩ | ⟨hc0_5, h4, _⟩ | ⟨hc0_5, _, h4, _⟩ | ⟨_, _, h3, _⟩
        · clear * - h3 hsr_ge1; omega
        · have hd1 : 1 ≤ s5DcapAll bf cf := by
            have := hid.2.2.2.1; have hk5_1 : 1 ≤ k5 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega), by simp [hc0_5]⟩)
            clear * - this ha4_pos hk5_1; omega
          have hover : s5DcapAll bf cf < sr := by by_contra hle; exact (hnot_term (by clear * - hle; omega)).2.1 hc0_5
          clear * - h4 hd1 hover; omega
        · have hd1 : 1 ≤ s5DcapAll bf cf := by
            have := hid.2.2.2.1; have hk5_1 : 1 ≤ k5 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega), by simp [hc0_5]⟩)
            clear * - this ha4_pos hk5_1; omega
          have hover : s5DcapAll bf cf < sr := by by_contra hle; exact (hnot_term (by clear * - hle; omega)).2.1 hc0_5
          clear * - h4 hd1 hover; omega
        · clear * - h3 hsr_ge1; omega
      have hjb_ne0 : jb ≠ 0 := by
        rcases hcase with ⟨_, hjb, _⟩ | ⟨_, _, ha4_3, hlast, _⟩ | ⟨_, hjb, _⟩ | ⟨_, hjb, _⟩
        · clear * - hjb hM4; omega
        · have ht := s5_list_deg_count_take (D := 4) hbpw (fun x hx => (hbfrng x hx).2)
          have h1_4 : (bf[1]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
            have hm : bf[1]'(by clear * - hM4 hbfl; omega) ∈ bf.take a4 :=
              List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - ha4_3; omega, by clear * - hM4 hbfl; omega⟩, by simp⟩
            rw [← ht] at hm; simpa using (List.mem_filter.mp hm).2
          have := hlast 1 (by clear * - hM4; omega) h1_4; clear * - this; omega
        · clear * - hjb hM4; omega
        · clear * - hjb hM4; omega
      rcases s5_pk_step_pairC_host bf cf hM4 hbfl hcfl hbfall hcfall hjbM hhcM hjcM hjc_ne
          ⟨0, by clear * - hM4; omega, hjb_ne0.symm, by clear * - hbf0; omega⟩
          (Or.inl (by change 3 ≤ c0.deg - (bj.deg - cj.deg); clear * - hcj_lt hdiff_le; omega))
          hcj_lt (by change bj.deg - cj.deg ≤ c0.deg - 2; clear * - hcj_lt hdiff_le; omega)
          hsr_ge_b hs1 hs2 hsrc hsrb with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbnall, _, hcnlex, hcnall, _, hc0'_in, hbneq, hcneq,
         hs1n, hs2n, hwmn, hcmn, hdsn, hdf_n, hsrcn, hsrbn⟩
      let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
      let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
      let Dm1 := max Dm (2 + bj.u1 + cj.u1)
      let b4_pop1 := if bj.deg = 4 then max b4_pop bj.u1 else b4_pop
      have hDm1_pos : 1 ≤ Dm1 := by dsimp only [Dm1]; omega
      change c0' ∈ cn at hc0'_in
      change (bj ::ₘ (bn : Multiset S5Item)) = (bf : Multiset S5Item) at hbneq
      change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (cf : Multiset S5Item)) at hcneq
      change (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ at hs1n
      change (sr - (bj.deg - 2)) + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS bf + s5ItemsDS cf at hdsn
      change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ at hsrcn
      change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ at hsrbn
      have hbn_sub : ∀ it ∈ bn, it ∈ bf := fun it hit => by
        have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbneq] at hm; exact Multiset.mem_coe.mp hm
      have hbn_rng : ∀ it ∈ bn, 3 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => hbfrng it (hbn_sub it hit)
      have hbn_3cl : ∀ it ∈ bn, it.deg = 3 → it.ops = [] := fun it hit h3 => hbf3clean it (hbn_sub it hit) h3
      have hbf0_in_bn : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bn := by
        by_cases heq : bf[0]'(by clear * - hM4 hbfl; omega) = bj
        · have hcnt2 : 2 ≤ (bf : Multiset S5Item).count bj := by
            rw [Multiset.coe_count, List.count_eq_length_filter]
            have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => bf[i.val]'(by clear * - i hbfl; omega) = bj) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with rfl | rfl; exact heq; rfl
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h; exact hjb_ne0 (congrArg Fin.val h).symm)] at hcard
            have hlen : (bf.filter (· == bj)).length = (Finset.univ.filter (fun i : Fin M => bf[i.val]'(by clear * - i hbfl; omega) = bj)).card := by
              have hof : bf = List.ofFn (fun i : Fin M => bf[i.val]'(by clear * - i hbfl; omega)) := by
                apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
              conv_lhs => rw [hof]
              rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
              congr 1; ext i; simp [Function.comp]
            clear * - hcard hlen; omega
          have h1 := congrArg (Multiset.count bj) hbneq; rw [Multiset.count_cons_self] at h1
          rw [heq]; exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hcnt2; omega))
        · have h1 := congrArg (Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega))) hbneq
          rw [Multiset.count_cons_of_ne heq] at h1
          have hpos : 1 ≤ (bf : Multiset S5Item).count (bf[0]'(by clear * - hM4 hbfl; omega)) :=
            Multiset.count_pos.mpr (Multiset.mem_coe.mpr (List.getElem_mem _))
          exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hpos; omega))
      have hbn0_4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 := by
        have hle4 := (hbn_rng _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))).2
        rcases List.getElem_of_mem hbf0_in_bn with ⟨i, hi, hi_eq⟩
        have hge4 : 4 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
          cases i with
          | zero => rw [hi_eq, hbf0]
          | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hi (by omega)
            dsimp only [s5LexItems] at hrel; rw [hi_eq, hbf0] at hrel; clear * - hrel; omega
        clear * - hle4 hge4; omega
      have hbj_le_b0 : bj.dF ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF := by
        by_cases hbj4 : bj.deg = 4
        · have hrel := List.pairwise_iff_getElem.mp hbflex 0 jb (by clear * - hM4 hbfl; omega) (by clear * - hjbM hbfl; omega) (by clear * - hjb_ne0; omega)
          dsimp only [s5LexItems] at hrel; dsimp only [bj] at hbj4 ⊢; clear * - hrel hbf0 hbj4; omega
        · have hbj3 : bj.deg = 3 := by have := hbfrng bj (List.getElem_mem _); clear * - this hbj4; omega
          simp [S5Item.dF, hbf3clean bj (List.getElem_mem _) hbj3, s5OpsDF]
      have hbd2_vac : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
        exfalso; have := (hbfrng z hz).1; clear * - this h2; omega
      have hDm3_in : 3 ≤ Dm → ∃ y ∈ cf, Dm ≤ s5ItemO y := fun h3 => by
        rcases hDm_inv with h2 | ⟨_, _, hex⟩
        · exfalso; clear * - h2 h3; omega
        · exact hex
      rcases s5_F3A_pairC_step_inv bf cf bn cn hM4 hbfl hcfl hbnl hcnl hbflex hcflex hbnlex hcnlex
          hjbM hhcM hjcM (hbfrng bj (List.getElem_mem _)).1 hsr_ge_b hDm1 hbfop1 hcfops hcj_op1
          hbd2_vac ⟨bf[0]'(by clear * - hM4 hbfl; omega), hbf0_in_bn, by clear * - hbf0; omega, hbj_le_b0⟩
          hub_b hDm3_in hbneq hcneq hc0'_in with
        ⟨_, hcn_sub, _, hc0'_O_raw, hc0'_u1, hbnop1, hcnops, _, hub_bn, _, _, hDm1_ex⟩
      change ∀ it ∈ cn, it = c0' ∨ it ∈ cf at hcn_sub
      change s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 at hc0'_O_raw
      change c0'.u1 = c0.u1 at hc0'_u1
      change ∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ Dm1 at hcnops
      change 3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ at hub_bn
      change 3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y at hDm1_ex
      have hc0'_ge3 : 3 ≤ c0'.deg := by dsimp only [c0']; clear * - hdiff_le; omega
      have hcn_rng : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => by
        rcases hcn_sub it hit with rfl | hm
        · refine ⟨by clear * - hc0'_ge3; omega, ?_⟩
          have := (hcfrng c0 (List.getElem_mem _)).2; dsimp only [c0']; clear * - this; omega
        · exact hcfrng it hm
      have hcn_5O0 : ∀ it ∈ cn, it.deg = 5 → s5ItemO it = 0 := fun it hit h5 => by
        rcases hcn_sub it hit with rfl | hm
        · exfalso; dsimp only [c0'] at h5; have := (hcfrng c0 (List.getElem_mem _)).2; clear * - h5 this hcj_lt; omega
        · exact hcf5O0 it hm h5
      have hcn_Odeg : ∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit hOp => by
        rcases hcn_sub it hit with rfl | hm
        · refine ⟨hc0'_ge3, ?_⟩
          dsimp only [c0']; have := (hcfrng c0 (List.getElem_mem _)).2; clear * - this hcj_lt; omega
        · exact hcfOdeg it hm hOp
      have hcn_4O : ∀ it ∈ cn, it.deg = 4 → 0 < s5ItemO it → it.u1 ≤ u0_init ∧ s5ItemO it ≤ Dm1 := fun it hit h4 hOp => by
        rcases hcn_sub it hit with rfl | hm
        · have hc0_5_both : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 ∧ c0.deg = 5 := by
            rcases hcase with ⟨h05, _, _, _, _, h5, _⟩ | ⟨h05, _, _, _, _, _, _, h5, _⟩ | ⟨_, _, h4b, _, h2, h5, _⟩ | ⟨_, _, h3b, _, h2, h4c, _⟩
            · exact ⟨h05, h5⟩
            · exact ⟨h05, h5⟩
            · exfalso; dsimp only [c0'] at h4; rw [h4b, h2, h5] at h4; omega
            · exfalso; dsimp only [c0'] at h4; rw [h3b, h2, h4c] at h4; omega
          have hc0_O0 : s5ItemO c0 = 0 := hcf5O0 c0 (List.getElem_mem _) hc0_5_both.2
          have hc0_u0 : c0.u1 ≤ u0_init := by
            have hu0_eq := hc5u0 hc0_5_both.1
            by_cases h0 : hc = 0; subst h0; exact le_of_eq hu0_eq
            have hrel := List.pairwise_iff_getElem.mp hcflex 0 hc (by clear * - hM4 hcfl; omega) (by clear * - hhcM hcfl; omega) (by clear * - h0; omega)
            have hO0_0 := hcf5O0 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)) hc0_5_both.1
            have hsp0 := s5Item_dF_eq_u1_add_O (cf[0]'(by clear * - hM4 hcfl; omega)) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
            have hsph := s5Item_dF_eq_u1_add_O c0 (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
            dsimp only [s5LexItems] at hrel; dsimp only [c0, S5Item.u1] at hrel hc0_5_both hO0_0 hc0_O0 hsp0 hsph hu0_eq ⊢
            clear * - hrel hc0_5_both hO0_0 hc0_O0 hsp0 hsph hu0_eq; omega
          refine ⟨by rw [hc0'_u1]; exact hc0_u0, ?_⟩
          dsimp only [Dm1, S5Item.u1] at *; rw [hc0'_O_raw, hc0_O0]; clear * - ; omega
        · have h := hcf4O it hm h4 hOp; exact ⟨h.1, by dsimp only [Dm1]; clear * - h; omega⟩
      have hcn_3O : ∀ it ∈ cn, it.deg = 3 → 0 < s5ItemO it → s5ItemO it ≤ Dm1 ∨
          (it.u1 ≤ u0_init ∧ ∀ z ∈ cn, z.deg = 4 → 0 < s5ItemO z ∧ s5ItemO it ≤ s5ItemO z + Dm1) := fun it hit h3 hOp => by
        rcases hcn_sub it hit with rfl | hm
        · by_cases hc0O : s5ItemO c0 = 0
          · left; dsimp only [Dm1, S5Item.u1] at *; rw [hc0'_O_raw, hc0O]; clear * - ; omega
          · rcases hcase with ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, h4c, _, h40 | ⟨_, hall4O, hOmin⟩⟩
            · exfalso; exact hc0O (hcf5O0 c0 (List.getElem_mem _) h5)
            · exfalso; exact hc0O (hcf5O0 c0 (List.getElem_mem _) h5)
            · exfalso; exact hc0O (hcf5O0 c0 (List.getElem_mem _) h5)
            · exfalso; exact hc0O h40
            · right
              refine ⟨by rw [hc0'_u1]; exact (hcf4O c0 (List.getElem_mem _) h4c (hall4O c0 (List.getElem_mem _) h4c)).1, fun z hz hz4 => ?_⟩
              have hz_cf : z ∈ cf := by
                rcases hcn_sub z hz with rfl | hm'
                · exfalso; clear * - h3 hz4; omega
                · exact hm'
              refine ⟨hall4O z hz_cf hz4, ?_⟩
              have hle := hOmin z hz_cf hz4
              dsimp only [c0, Dm1, S5Item.u1] at hc0'_O_raw hle ⊢
              rw [hc0'_O_raw]; clear * - hle; omega
        · rcases hcf3O it hm h3 hOp with hle | ⟨hiu0, hall⟩
          · left; dsimp only [Dm1]; clear * - hle; omega
          · by_cases h50 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5
            · left; have := hnodbl5 h50 it hm; dsimp only [Dm1]; clear * - this; omega
            · right; refine ⟨hiu0, fun z hz hz4 => ?_⟩
              have hz_cf : z ∈ cf := by
                rcases hcn_sub z hz with rfl | hm'
                · exfalso; rcases hcase with ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨h5, _⟩ | ⟨_, _, h3b, _, h2, h4c, _⟩
                  · exact h50 h5
                  · exact h50 h5
                  · exact h50 h5
                  · dsimp only [c0'] at hz4; rw [h3b, h2, h4c] at hz4; omega
                · exact hm'
              have hz' := hall z hz_cf hz4; exact ⟨hz'.1, by dsimp only [Dm1]; clear * - hz'; omega⟩
      have hcn_nodbl5 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 → ∀ it ∈ cn, s5ItemO it ≤ Dm1 := fun hcn0_5 it hit => by
        have hcf0_5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 := by
          rcases hc0_54 with h5 | h4
          · exact h5
          · exfalso
            rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with he | hm
            · have hdeg := congrArg S5Item.deg he; rw [hcn0_5] at hdeg; dsimp only [c0'] at hdeg
              have hle5 := (hcfrng c0 (List.getElem_mem _)).2; clear * - hle5 hdeg hcj_lt; omega
            · rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
              cases i with
              | zero => rw [← hi_eq] at hcn0_5; clear * - hcn0_5 h4; omega
              | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; rw [hi_eq] at this; clear * - this hcn0_5 h4; omega
        rcases hcn_sub it hit with rfl | hm
        · have hc0_5 : c0.deg = 5 := by
            rcases hcase with ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, h5, _⟩ | ⟨h4, _⟩
            · exact h5
            · exact h5
            · exact h5
            · exfalso; clear * - h4 hcf0_5; omega
          have hO0 := hcf5O0 c0 (List.getElem_mem _) hc0_5
          dsimp only [Dm1, S5Item.u1] at *; rw [hc0'_O_raw, hO0]; clear * - ; omega
        · have := hnodbl5 hcf0_5 it hm; dsimp only [Dm1]; clear * - this; omega
      have hcn_nodbl40 : (∃ z ∈ cn, z.deg = 4 ∧ s5ItemO z = 0) → ∀ it ∈ cn, s5ItemO it ≤ Dm1 := fun ⟨z, hz, hz4, hzO0⟩ it hit => by
        have hz_cf : z ∈ cf := by
          rcases hcn_sub z hz with rfl | hm
          · exfalso; rw [hc0'_O_raw] at hzO0; omega
          · exact hm
        rcases hcn_sub it hit with rfl | hm
        · have hc0_O0 : s5ItemO c0 = 0 := by
            rcases hcase with ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, _, _, h40 | ⟨_, hall4O, _⟩⟩
            · exact hcf5O0 c0 (List.getElem_mem _) h5
            · exact hcf5O0 c0 (List.getElem_mem _) h5
            · exact hcf5O0 c0 (List.getElem_mem _) h5
            · exact h40
            · exfalso; have := hall4O z hz_cf hz4; clear * - this hzO0; omega
          dsimp only [Dm1, S5Item.u1] at *; rw [hc0'_O_raw, hc0_O0]; clear * - ; omega
        · have := hnodbl40 ⟨z, hz_cf, hz4, hzO0⟩ it hm; dsimp only [Dm1]; clear * - this; omega
      have hcn_d2 : ∀ z ∈ cn, z.deg = 2 → s5ItemO z = 0 ∧ z.u1 ≤ u0_init + 1 := fun z hz h2 => by
        rcases hcn_sub z hz with rfl | hm
        · exfalso; clear * - hc0'_ge3 h2; omega
        · exact hcfd2 z hm h2
      have hcn_Dm_d2 : ∀ z ∈ cn, z.deg = 2 → b4_pop1 = 0 → Dm1 ≤ 2 + z.u1 := fun z hz h2 hb4p1_0 => by
        rcases hcn_sub z hz with rfl | hm
        · exfalso; clear * - hc0'_ge3 h2; omega
        · have hb4p0 : b4_pop = 0 := by dsimp only [b4_pop1] at hb4p1_0; split_ifs at hb4p1_0 <;> omega
          have hbj_u1_0 : bj.u1 = 0 := by
            by_cases h4b : bj.deg = 4
            · dsimp only [b4_pop1] at hb4p1_0; simp only [h4b, ↓reduceIte] at hb4p1_0; clear * - hb4p1_0; omega
            · have h3b : bj.deg = 3 := by have := hbfrng bj (List.getElem_mem _); clear * - this h4b; omega
              simp [S5Item.u1, s5ItemU1, hbf3clean bj (List.getElem_mem _) h3b]
          have hprev := hDm_d2 z hm h2 hb4p0
          have hstep_le : cj.u1 ≤ z.u1 := by
            rcases hcase with ⟨_, _, _, hjeq, h2j, _⟩ | ⟨_, _, _, _, _, hnil, _⟩ | ⟨_, _, _, hjeq, h2j, _⟩ | ⟨_, _, _, hjeq, h2j, _⟩
            · rcases List.getElem_of_mem hm with ⟨iz, hiz, rfl⟩
              by_cases he : iz = M - 1
              · dsimp only [cj]; simp [hjeq, he]
              · have hrel := List.pairwise_iff_getElem.mp hcflex iz (M - 1) hiz (by clear * - hM4 hcfl; omega) (by clear * - hiz he hcfl; omega)
                have hOz := (hcfd2 _ (List.getElem_mem _) h2).1
                have hspz := s5Item_dF_eq_u1_add_O (cf[iz]'hiz) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
                have hspj := s5Item_dF_eq_u1_add_O cj (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
                dsimp only [s5LexItems, cj] at hrel hspj h2j hcj_O0 ⊢; simp only [hjeq] at hspj h2j hcj_O0 ⊢
                clear * - hrel h2 h2j hOz hcj_O0 hspz hspj; omega
            · simp [S5Item.u1, s5ItemU1, cj, hnil]
            · rcases List.getElem_of_mem hm with ⟨iz, hiz, rfl⟩
              by_cases he : iz = M - 1
              · dsimp only [cj]; simp [hjeq, he]
              · have hrel := List.pairwise_iff_getElem.mp hcflex iz (M - 1) hiz (by clear * - hM4 hcfl; omega) (by clear * - hiz he hcfl; omega)
                have hOz := (hcfd2 _ (List.getElem_mem _) h2).1
                have hspz := s5Item_dF_eq_u1_add_O (cf[iz]'hiz) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
                have hspj := s5Item_dF_eq_u1_add_O cj (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
                dsimp only [s5LexItems, cj] at hrel hspj h2j hcj_O0 ⊢; simp only [hjeq] at hspj h2j hcj_O0 ⊢
                clear * - hrel h2 h2j hOz hcj_O0 hspz hspj; omega
            · rcases List.getElem_of_mem hm with ⟨iz, hiz, rfl⟩
              by_cases he : iz = M - 1
              · dsimp only [cj]; simp [hjeq, he]
              · have hrel := List.pairwise_iff_getElem.mp hcflex iz (M - 1) hiz (by clear * - hM4 hcfl; omega) (by clear * - hiz he hcfl; omega)
                have hOz := (hcfd2 _ (List.getElem_mem _) h2).1
                have hspz := s5Item_dF_eq_u1_add_O (cf[iz]'hiz) (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
                have hspj := s5Item_dF_eq_u1_add_O cj (fun q hq => (hcfops _ (List.getElem_mem _) q hq).1)
                dsimp only [s5LexItems, cj] at hrel hspj h2j hcj_O0 ⊢; simp only [hjeq] at hspj h2j hcj_O0 ⊢
                clear * - hrel h2 h2j hOz hcj_O0 hspz hspj; omega
          dsimp only [Dm1]; clear * - hprev hstep_le hbj_u1_0; omega
      have hbn_b4p_inv : 0 < b4_pop1 → 2 ≤ (bn.filter (fun z => decide (z.deg = 4))).length ∧
          (∀ it ∈ bn, it.deg = 4 → b4_pop1 ≤ it.u1) ∧
          ((bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg = 4 ∨ (cn[M - 1 - 1]'(by clear * - hM4 hcnl; omega)).deg ≠ 2) := fun hp1 => by
        have hbn_last_mono : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := by
          have hmem := hbn_sub _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))
          rcases List.getElem_of_mem hmem with ⟨i, hi, hi_eq⟩
          rw [← hi_eq]
          by_cases he : i = M - 1; subst he; exact le_rfl
          exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
        have hcn_no2_mono : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≠ 2 → (cn[M - 1 - 1]'(by clear * - hM4 hcnl; omega)).deg ≠ 2 := fun hnl2 h2 => by
          rcases hcn_sub _ (List.getElem_mem (l := cn) (n := M - 1 - 1) (by clear * - hM4 hcnl; omega)) with he | hm
          · have := congrArg S5Item.deg he; clear * - this h2 hc0'_ge3; omega
          · rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
            have hle2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ 2 := by
              by_cases he : i = M - 1; subst he; rw [hi_eq]; omega
              have := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
              rw [hi_eq] at this; clear * - this h2; omega
            have hge2 := (hcfrng _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))).1
            exact hnl2 (by clear * - hle2 hge2; omega)
        by_cases hbj4 : bj.deg = 4
        · have hb4p1_eq : b4_pop1 = max b4_pop bj.u1 := by dsimp only [b4_pop1]; simp [hbj4]
          have ha4n : (bn.filter (fun z => decide (z.deg = 4))).length + 1 = a4 := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 4)).card) hbneq
            simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, hbj4, ↓reduceIte,
              Multiset.card_add, Multiset.card_singleton] at h1
            dsimp only [a4]; clear * - h1; omega
          have hjb_last4 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 → i ≤ jb := by
            rcases hcase with ⟨_, _, h3, _⟩ | ⟨_, _, _, hlast, _⟩ | ⟨_, hjb, _⟩ | ⟨_, _, h3, _⟩
            · exfalso; dsimp only [bj] at hbj4; clear * - h3 hbj4; omega
            · exact hlast
            · intro i hi _; clear * - hi hjb; omega
            · exfalso; dsimp only [bj] at hbj4; clear * - h3 hbj4; omega
          refine ⟨?_, fun it hit h4 => ?_, ?_⟩
          · rcases hcase with ⟨_, _, h3, _⟩ | ⟨_, _, ha4_3, _⟩ | ⟨_, hjb, h4l, _⟩ | ⟨_, _, h3, _⟩
            · exfalso; dsimp only [bj] at hbj4; clear * - h3 hbj4; omega
            · clear * - ha4n ha4_3; omega
            · have ha4_M : a4 = M := by
                have hall4 : ∀ x ∈ bf, x.deg = 4 := fun x hx => by
                  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
                  have hge : 4 ≤ (bf[i]'hi).deg := by
                    by_cases he : i = M - 1; subst he; simp only [hjb] at h4l; omega
                    have := list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
                    simp only [hjb] at h4l; clear * - this h4l; omega
                  have := (hbfrng _ (List.getElem_mem (l := bf) (n := i) hi)).2; clear * - hge this; omega
                dsimp only [a4]; rw [List.filter_eq_self.mpr (fun z hz => by simp [hall4 z hz]), hbfl]
              clear * - ha4n ha4_M hM4; omega
            · exfalso; dsimp only [bj] at hbj4; clear * - h3 hbj4; omega
          · rw [hb4p1_eq]; apply max_le
            · by_cases hp0 : 0 < b4_pop; exact (hb4p_inv hp0).2.1 it (hbn_sub it hit) h4; omega
            · rcases List.getElem_of_mem (hbn_sub it hit) with ⟨i, hi, rfl⟩
              have hle := hjb_last4 i (by clear * - hi hbfl; omega) h4
              have hsp_i := s5Item_dF_eq_u1_add_O (bf[i]'hi) (fun q hq => by rw [hbfop1 _ (List.getElem_mem _) q hq])
              have hsp_j := s5Item_dF_eq_u1_add_O bj (fun q hq => by rw [hbfop1 _ (List.getElem_mem _) q hq])
              have hO_i := (s5Item_u1_only_O0 (bf[i]'hi) (hbfop1 _ (List.getElem_mem _))).1
              have hO_j := (s5Item_u1_only_O0 bj (hbfop1 _ (List.getElem_mem _))).1
              by_cases he : i = jb
              · dsimp only [bj]; simp [he]
              · have hrel := List.pairwise_iff_getElem.mp hbflex i jb hi (by clear * - hjbM hbfl; omega) (by clear * - hle he; omega)
                dsimp only [s5LexItems] at hrel; dsimp only [bj] at hbj4 hsp_j hO_j ⊢; clear * - hrel h4 hbj4 hsp_i hsp_j hO_i hO_j; omega
          · rcases hcase with ⟨_, _, h3, _⟩ | ⟨_, _, _, _, _, _, hnl2, _⟩ | ⟨_, hjb, h4l, _⟩ | ⟨_, _, h3, _⟩
            · exfalso; dsimp only [bj] at hbj4; clear * - h3 hbj4; omega
            · exact Or.inr (hcn_no2_mono hnl2)
            · left; have hle := (hbn_rng _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))).2
              simp only [hjb] at h4l; clear * - hbn_last_mono h4l hle; omega
            · exfalso; dsimp only [bj] at hbj4; clear * - h3 hbj4; omega
        · have hb4p1_eq : b4_pop1 = b4_pop := by dsimp only [b4_pop1]; simp [hbj4]
          rw [hb4p1_eq] at hp1 ⊢
          have hp_old := hb4p_inv hp1
          have ha4n : (bn.filter (fun z => decide (z.deg = 4))).length = a4 := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 4)).card) hbneq
            simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, hbj4, ↓reduceIte,
              Multiset.card_add, Multiset.card_zero] at h1
            dsimp only [a4]; clear * - h1; omega
          refine ⟨by rw [ha4n]; exact hp_old.1, fun it hit h4 => hp_old.2.1 it (hbn_sub it hit) h4, ?_⟩
          rcases hp_old.2.2 with h4l | hnl2
          · left; have hle := (hbn_rng _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))).2
            clear * - hbn_last_mono h4l hle; omega
          · exact Or.inr (hcn_no2_mono hnl2)
      rcases s5_b4_c5_xb3_step_top bf cf cn hM4 hbfl hcfl hcnl hcflex hcnlex hcfrng hc0_54 hcfops hcf5O0 hcf4O
          hDm_d2 hb4p_inv hc5u0 hc4_top jb hc jc hjbM hhcM hjcM hcase hcj_lt hdiff_le hc0'_in hcneq hcn_sub
          hc0'_O_raw hc0'_u1 hcn_rng hcn_5O0 (fun it hit q hq => (hcnops it hit q hq).1) with
        ⟨hcn_0_54, hcn_c5u0, hcn_c4_top⟩
      have hcn_w_u0 : ∃ w ∈ cn, 3 ≤ w.deg ∧ u0_init ≤ w.u1 := by
        rcases hcn_0_54 with h5 | h4
        · exact ⟨cn[0]'(by clear * - hM4 hcnl; omega), List.getElem_mem _, by clear * - h5; omega, le_of_eq (hcn_c5u0 h5).symm⟩
        · rcases hcn_c4_top h4 with ⟨_, w, hw, hw4, hwu0, _⟩
          exact ⟨w, hw, by clear * - hw4; omega, hwu0⟩
      have hu1_eq : s5ItemsU1 cn + cj.u1 = s5ItemsU1 cf := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcneq
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        dsimp only [s5ItemsU1, S5Item.u1] at hc0'_u1 ⊢; rw [hc0'_u1] at h1; clear * - h1; omega
      have hub_cn : 3 + (sr - (bj.deg - 2)) + s5ItemsU1 cn ≤ M - 1 + c₁ := by
        have hbj3 : 3 ≤ bj.deg := (hbfrng bj (List.getElem_mem _)).1
        clear * - hub_c hu1_eq hsr_ge_b hbj3 hM4; omega
      have hub_c3n : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 5 →
          3 + (sr - (bj.deg - 2)) + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length +
          s5ItemsU1 cn ≤ M - 1 + c₁ := fun hcn0_5 => by
        have hcf0_5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 := by
          rcases hc0_54 with h5 | h4
          · exact h5
          · exfalso
            rcases hcn_sub _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with he | hm
            · have hd_eq := congrArg S5Item.deg he; rw [hcn0_5] at hd_eq; dsimp only [c0'] at hd_eq
              have hle5 := (hcfrng c0 (List.getElem_mem _)).2; clear * - hd_eq hle5 hcj_lt; omega
            · rcases List.getElem_of_mem hm with ⟨i, hi, hi_eq⟩
              cases i with
              | zero => rw [← hi_eq] at hcn0_5; clear * - hcn0_5 h4; omega
              | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; rw [hi_eq] at this; clear * - this hcn0_5 h4; omega
        have hk3O_eq : (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length =
            (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + (if c0'.deg = 3 then 1 else 0) := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 3 ∧ 0 < s5ItemO z)).card) hcneq
          have hcj_n : ¬ (cj.deg = 3 ∧ 0 < s5ItemO cj) := fun ⟨_, h⟩ => by clear * - h hcj_O0; omega
          have hc0_n : ¬ (c0.deg = 3 ∧ 0 < s5ItemO c0) := fun ⟨h3, _⟩ => by
            dsimp only [c0] at h3
            rcases hcase with ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, h5, _⟩ | ⟨_, _, _, _, _, h4, _⟩ <;> omega
          have hc0'_Opos : 0 < s5ItemO c0' := by rw [hc0'_O_raw]; omega
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
            hcj_n, hc0_n, ↓reduceIte, Multiset.card_add, Multiset.card_zero] at h1
          by_cases h3 : c0'.deg = 3
          · simp only [h3, hc0'_Opos, and_self, ↓reduceIte, Multiset.card_singleton] at h1 ⊢; clear * - h1; omega
          · simp only [h3, false_and, ↓reduceIte, Multiset.card_zero] at h1 ⊢; clear * - h1; omega
        have hc3 := hub_c3 hcf0_5
        rw [hk3O_eq]
        rcases hcase with ⟨_, _, h3b, _, h2, h5c, _⟩ | ⟨_, h4b, _, _, h3c, _, _, h5c, _⟩ | ⟨_, _, h4b, _, h2, h5c, _⟩ | ⟨h4, _⟩
        · have hc0'_4 : c0'.deg = 4 := by dsimp only [c0', bj, cj, c0]; rw [h3b, h2, h5c]
          dsimp only [bj] at hsr_ge_b ⊢; simp only [show ¬ c0'.deg = 3 by clear * - hc0'_4; omega, ↓reduceIte, h3b] at hsr_ge_b ⊢; clear * - hc3 hu1_eq hsr_ge_b h3b hM4; omega
        · have hc0'_4 : c0'.deg = 4 := by dsimp only [c0', bj, cj, c0]; rw [h4b, h3c, h5c]
          dsimp only [bj] at hsr_ge_b ⊢; simp only [show ¬ c0'.deg = 3 by clear * - hc0'_4; omega, ↓reduceIte, h4b] at hsr_ge_b ⊢; clear * - hc3 hu1_eq hsr_ge_b h4b hM4; omega
        · dsimp only [bj] at hsr_ge_b ⊢; rw [h4b] at hsr_ge_b
          by_cases h3 : c0'.deg = 3 <;> (simp only [h3, ↓reduceIte, h4b]; clear * - hc3 hu1_eq hsr_ge_b h4b hM4; omega)
        · exfalso; clear * - h4 hcf0_5; omega
      have hDm1_inv : Dm1 ≤ 2 ∨ ((Dm1 ≤ 2 + b4_pop1 ∨ (Dm1 ≤ 3 + b4_pop1 + u0_init ∧ Dm1 ≤ b4_pop1 + c₁)) ∧
          (b4_pop1 = 0 → Dm1 ≤ 3 + u0_init ∧ Dm1 ≤ c₁) ∧ (∃ y ∈ cn, Dm1 ≤ s5ItemO y)) :=
        s5_b4_c5_xb3_step_Dm1 bf cf cn hM4 hc1 hbfl hcfl hcflex hbf3clean hc0_54 hcfops hcfd2 hDm_inv hw_u0 hub_c
          jb jc hjbM hjcM hcj_O0 ha4_pos hsr_c1 (fun ha1 hm1 => by
            dsimp only [a4, k5, k4, k2] at hid hsr_c1
            have h45 : 1 ≤ (cf.filter (fun z => decide (z.deg = 5))).length + (cf.filter (fun z => decide (z.deg = 4))).length := by clear * - hm1; omega
            rw [hm1] at hid; rw [ha1] at hsr_c1; clear * - hid hsr_c1 hsr_gt_int h45; omega)
          (by rcases hcase with ⟨_, _, h3b, hjeq, h2, _⟩ | ⟨_, h4b, _, _, _, hnil, _⟩ | ⟨_, _, h4b, hjeq, h2, _⟩ | ⟨_, _, h3b, hjeq, h2, _⟩
              · exact Or.inl ⟨h3b, hjeq, h2⟩
              · exact Or.inr ⟨h4b, Or.inl hnil⟩
              · exact Or.inr ⟨h4b, Or.inr ⟨hjeq, h2⟩⟩
              · exact Or.inl ⟨h3b, hjeq, h2⟩)
          hDm1_ex
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hDm1_pos
          hbnl hcnl hbnlex hcnlex hbnall hcnall hbn_rng hbn0_4 hbn_3cl hbnop1 hcn_rng hcn_0_54
          hcnops hcn_5O0 hcn_Odeg hcn_4O hcn_3O hcn_nodbl5 hcn_nodbl40 hcn_d2 hcn_Dm_d2 hbn_b4p_inv
          hcn_c5u0 hcn_c4_top hDm1_inv hcn_w_u0 hub_cn hub_c3n hub_bn hs1n hs2n hsrcn hsrbn with
        ⟨bf', cf', M', srf, Dmf, b4p', hM3', hM'le, hbfl', hcfl', hDm'1, hbflex', hcflex', hbfall', hcfall',
         hbfrng', hbf0', hbf3cl', hbfop1', hcfrng', hc0_54', hcfops', hcfOdeg', hO_term', hcfd2', hb4p', hc5u0',
         hc4_c0', hDm'inv, hw_u0', hub_b', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hdone'⟩
      exact ⟨bf', cf', M', srf, Dmf, b4p', hM3', by clear * - hM'le hM4; omega, hbfl', hcfl', hDm'1,
        hbflex', hcflex', hbfall', hcfall', hbfrng', hbf0', hbf3cl', hbfop1', hcfrng', hc0_54', hcfops', hcfOdeg',
        hO_term', hcfd2', hb4p', hc5u0', hc4_c0', hDm'inv, hw_u0', hub_b', hs1', hs2', hwm'.trans hwmn,
        hcm'.trans hcmn, by clear * - hds' hdsn; omega, by clear * - hdf' hdf_n hM4; omega, hsrc', hsrb', hdone'⟩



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

/-- Low-regime theta-certificate producer for F3-A b4_c5_xb3 terminal states. -/
def H3 : Prop :=
 ∀ (n p q t s b c k u0 bp : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
 let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
 let u i:=(O i).count 1; let v i:=((O i).filter (2≤·)).sum
 let dc:=(∑ i, min (B i-2) (C i-2))-1; let di:=∑ j:Fin N, min (B j.succ-2) (C j.succ-2)
 2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→1≤k→
 (∀ i, 3≤B i∧B i≤4∧2≤C i∧C i≤5∧∀ x∈O i, 1≤x∧x≤k)→B 0=4→(C 0=5∨C 0=4)→(∀ i, B i=3→a i=0)→
 (∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
 (∀ i, 0<v i→3≤C i∧C i≤4)→(∀ i, v i≤v 0+k∧(f 0+k<f i→v i≤k))→(∀ i, C i=2→v i=0∧u i≤u0+1)→
 (0<bp→2≤(univ.filter (B ·=4)).card∧∀ i, B i=4→bp≤a i)→(C 0=5→u 0=u0)→
 (C 0=4→bp=0∧u0≤u 0∧2+u0≤f 0)→
 (k≤2∨(k≤2+bp∨k≤3+bp+u0∧k≤bp+c)∧(bp=0→k≤3+u0∧k≤c)∧∃ i, k≤v i)→
 (∃ i, 3≤C i∧u0≤u i)→3+s+A≤M+b→(∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→
 p+q+t=2*M+1+A+F+b+c→s+3≤M+c→s+3≤M+b→(M=3∨s≤dc∧(k≤2∨C 0=5∨s≤di∨k-2≤a 0+u 0))→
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

variable [Fact H1] [Fact H2]

omit [Fact H2] in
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


private lemma f3a_n2_pos_of_flat (w : Bool) (L : List (ℕ × List ℕ))
    (hex : ∃ z ∈ L.map (f3aFlatToItem w), z.deg = 2 ∧ z.ops ≠ []) :
    0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty) := by
  rcases hex with ⟨z, hz, hz2, hzne⟩
  rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  have hr2 : r.1 = 2 := hz2
  have hrne : r.2 ≠ [] := fun h0 => hzne ((f3aFlatToItem_props w r).2.1.mpr h0)
  by_contra hle
  have h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0 := by omega
  have hcp := List.countP_eq_zero.mp h0 r hr
  cases hrc : r.2 with
  | nil => exact hrne hrc
  | cons x xs => simp [hr2, hrc] at hcp

private lemma f3a_n2_exists_of_pos (w : Bool) (L : List (ℕ × List ℕ))
    (hpos : 0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty)) :
    ∃ z ∈ L.map (f3aFlatToItem w), z.deg = 2 ∧ z.ops ≠ [] := by
  induction L with
  | nil => simp at hpos
  | cons r tl ih =>
    simp only [List.countP_cons] at hpos
    cases hb : (r.1 == 2 && !r.2.isEmpty)
    · simp only [hb] at hpos
      rcases ih hpos with ⟨z, hz, h2, hne⟩
      exact ⟨z, List.mem_cons_of_mem _ hz, h2, hne⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hb
      exact ⟨f3aFlatToItem w r, List.mem_cons_self, hb.1, fun h0 => hb.2 ((f3aFlatToItem_props w r).2.1.mp h0)⟩


theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro hH1 hH2 hH3 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hb4_f _ hcL2_f _ _ hcd2t _ hcb_g _ hcase
  have : Fact H1 := ⟨hH1⟩
  have : Fact H2 := ⟨hH2⟩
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
  have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    exact (f3aFlatToItem_props true r).2.2.2.2.2.2.2.1 (hokb.2.1 r hr).1 (hokb.2.1 r hr).2
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    exact (f3aFlatToItem_props false r).2.2.2.2.2.2.2.1 (hokc.2.1 r hr).1 (hokc.2.1 r hr).2
  have hbH_eq : bF.headD (0, []) = bF[0]'(by clear * - hM4; omega) := f3a_headD_eq0 bF (0, []) (by clear * - hM4; omega)
  have hcH_eq : cF.headD (0, []) = cF[0]'(by rw [hcFl]; clear * - hM4; omega) := f3a_headD_eq0 cF (0, []) (by rw [hcFl]; clear * - hM4; omega)
  have hbL_eq : bF.getLastD (0, []) = bF[M - 1]'(by clear * - hM4; omega) := f3a_getLastD_eq bF (0, []) (by clear * - hM4; omega)
  have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop
  have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop
  have hBp := s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
  have hCp := s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  rcases hcase with ⟨hn2c_pos, hbL3_f, hc5_f⟩
  have hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 := by rw [hbH_eq] at hb4_f; simpa [bf, f3aFlatToItem] using hb4_f
  have hcf0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 := by rw [hcH_eq] at hc5_f; simpa [cf, f3aFlatToItem] using hc5_f
  have hxb3 : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 3 := by rw [hbL_eq] at hbL3_f; simpa [bf, f3aFlatToItem] using hbL3_f
  have hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1
    · subst he; exact le_of_eq hxb3.symm
    · have := list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega); clear * - this hxb3; omega
  have hdir_c2 := f3a_n2_exists_of_pos false cF hn2c_pos
  have hbf_3cl : ∀ it ∈ bf, it.deg = 3 → it.ops = [] := fun it hit h3 => by
    by_contra hne
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hcb_g hn2c_pos r hr hrne
    rw [hbH_eq, hcH_eq] at h
    have hr3 : r.1 = 3 := h3
    have hb4' : (bF[0]'(by clear * - hM4; omega)).1 = 4 := by rw [hbH_eq] at hb4_f; exact hb4_f
    have hc5' : (cF[0]'(by rw [hcFl]; clear * - hM4; omega)).1 = 5 := by rw [hcH_eq] at hc5_f; exact hc5_f
    clear * - h hr3 hb4' hc5'; omega
  have hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1 := fun z hz h2 hne => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have pr := f3aFlatToItem_props false r
    have hrne : r.2 ≠ [] := fun h0 => hne (pr.2.1.mpr h0)
    have h1 := hcd2t r hr h2 hrne (by rw [hcH_eq, hbL_eq]; rw [hcH_eq] at hc5_f; rw [hbL_eq] at hbL3_f; clear * - hc5_f hbL3_f; omega)
    rw [hcH_eq] at h1
    have p0 := f3aFlatToItem_props false (cF[0]'(by rw [hcFl]; clear * - hM4; omega))
    simp only [cf, List.getElem_map]; rw [pr.2.2.1, p0.2.2.1]; exact h1
  have hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
  have hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
  have hsumf' : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
  have hub_b' : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [hbfdf]; exact hubb
  have hub_c' : 3 + sr + s5ItemsU1 cf ≤ M + c₁ := by rw [hcfu1]; exact hubc
  have hsrc' : sr + 3 ≤ M + c₁ := by clear * - hub_c'; omega
  have hsrb' : sr + 3 ≤ M + b₁ := by clear * - hub_b'; omega
  let u0 := (cf[0]'(by clear * - hM4 hcfl; omega)).u1
  have hbfrng : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨hbf_ge3 it hit, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => clear * - hbf0; omega | succ j =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hcfrng : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => by
    refine ⟨(hcf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => clear * - hcf0; omega | succ j =>
      have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hcf0; omega
  have hcf_O0 : ∀ it ∈ cf, s5ItemO it = 0 := fun it hit => (s5Item_u1_only_O0 it (hCp.2.1 it hit)).1
  have hcf_u1_eq : ∀ it ∈ cf, it.dF = it.u1 := fun it hit => by
    have hsp := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hCp.2.1 it hit op hop])
    rw [hcf_O0 it hit] at hsp; clear * - hsp; omega
  have hk3O_0 : (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length = 0 :=
    List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by simp [hcf_O0 z hz]))
  rcases s5_F3A_b4_c5_xb3_loop M (u0_init := u0) (b4_pop := 0) bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbfrng hbf0 hbf_3cl hBp.2.1 hcfrng (Or.inl hcf0)
      (fun it hit op hop => by rw [hCp.2.1 it hit op hop]; omega)
      (fun it hit _ => hcf_O0 it hit)
      (fun it hit hO => by exfalso; rw [hcf_O0 it hit] at hO; omega)
      (fun it hit _ hO => by exfalso; rw [hcf_O0 it hit] at hO; omega)
      (fun it hit _ hO => by exfalso; rw [hcf_O0 it hit] at hO; omega)
      (fun _ it hit => by rw [hcf_O0 it hit]; omega) (fun _ it hit => by rw [hcf_O0 it hit]; omega)
      (fun z hz h2 => by
        by_cases hne : z.ops = []
        · exact ⟨hcf_O0 z hz, by simp [S5Item.u1, s5ItemU1, hne]⟩
        · have hle := hcf_d2t z hz h2 hne
          rw [hcf_u1_eq z hz, hcf_u1_eq _ (List.getElem_mem _)] at hle
          exact ⟨hcf_O0 z hz, hle⟩)
      (fun _ _ _ => by omega) (fun h => by exfalso; omega) (fun _ => rfl)
      (fun h4 => by exfalso; clear * - h4 hcf0; omega) (Or.inl (by omega))
      ⟨cf[0]'(by clear * - hM4 hcfl; omega), List.getElem_mem _, by clear * - hcf0; omega, le_rfl⟩
      hub_c' (fun _ => by rw [hk3O_0]; clear * - hub_c'; omega) hub_b' hs1' hs2' hsrc' hsrb' with
    ⟨bf', cf', M', srf, Dmf, b4p', hM3', _, hbfl', hcfl', hDm'1, hbflex', hcflex', hbfall', hcfall',
     hbfrng', hbf0', hbf3cl', hbfop1', hcfrng', hc0_54', hcfops', hcfOdeg', hO_term', hcfd2', hb4p', hc5u0',
     hc4_c0', hDm'inv, hw_u0', hub_b', hs1'', hs2'', hwm', hcm', hds', hdf', hsrc'', hsrb'', hdone'⟩
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by clear * - hsumf' hdf'; omega
  have hd' : p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf = p + q + t + srf + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hds'; omega
  have hsol : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS bf' + s5ItemsDS cf') 1 ∧
      fullCycleType y = s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hlow : M' + 1 ≤ t ∧ M' ≤ p + q - 2
    · refine s5_realize_dmge3_cert_H2 hM3' bf' cf' hbfl' hcfl' hbfall' hcfall' hbfop1' hd' ?_
      set n := M' - 3
      have hn3 : n + 3 = M' := by clear * - hM3'; omega
      let bi (i : Fin (n + 3)) : S5Item := bf'[i.val]'(by clear * - hbfl' hn3 i; omega)
      let ci (i : Fin (n + 3)) : S5Item := cf'[i.val]'(by clear * - hcfl' hn3 i; omega)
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
      have hA_eq : (∑ i : Fin (n + 3), a i) = s5ItemsDF bf' := by
        rw [s5ItemsDF, list_sum_map_eq_fin_sum bf' (hbfl'.trans hn3.symm)]
      have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = s5ItemsDF cf' := by
        simp_rw [hO_sum]; rw [s5ItemsDF, list_sum_map_eq_fin_sum cf' (hcfl'.trans hn3.symm)]
      have hSB_eq : (∑ i : Fin (n + 3), B i) = (bf'.map S5Item.deg).sum := by
        rw [list_sum_map_eq_fin_sum bf' (hbfl'.trans hn3.symm)]
      have hSC_eq : (∑ i : Fin (n + 3), C i) = (cf'.map S5Item.deg).sum := by
        rw [list_sum_map_eq_fin_sum cf' (hcfl'.trans hn3.symm)]
      have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = s5DcapAll bf' cf' := by
        have h1 := s5DcapAll_add_one_eq bf' cf' (by clear * - hM3'; omega) hbfl' hcfl' (by clear * - hbf0'; omega) (by rcases hc0_54' with h | h <;> omega)
        have h2 : (((bf'.map (fun it => it.deg - 2)).zip (cf'.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hbfl', hcfl', hn3]); intro i hi _
          simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
        rw [h2] at h1; clear * - h1; omega
      have hdi_eq : (∑ j : Fin (n + 2), min (B j.succ - 2) (C j.succ - 2)) = s5DcapInt bf' cf' := by
        dsimp only [s5DcapInt]; rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [hbfl', hcfl']; clear * - hn3; omega); intro i hi _
        simp only [List.getElem_map, List.getElem_zip, List.getElem_tail, List.getElem_ofFn, B, C, bi, ci, Fin.val_succ]
      have hbu1_eq : ∀ it ∈ bf', it.u1 = it.dF := fun it hit => by
        have h := s5Item_u1_only_O0 it (hbfop1' it hit)
        have hsp := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hbfop1' it hit op hop])
        clear * - h hsp; omega
      dsimp only [H3] at hH3
      specialize hH3 n p q t srf b₁ c₁ Dmf u0 b4p' B C a O
      simp only [hn3] at hH3
      exact hH3 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hDm'1
        (fun i => ⟨(hbfrng' _ (List.getElem_mem _)).1, (hbfrng' _ (List.getElem_mem _)).2,
          (hcfrng' _ (List.getElem_mem _)).1, (hcfrng' _ (List.getElem_mem _)).2,
          fun x hx => by rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hcfops' _ (List.getElem_mem _) op hop⟩)
        hbf0' hc0_54'
        (fun i h3 => by dsimp only [a, S5Item.dF]; rw [hbf3cl' (bi i) (List.getElem_mem _) h3]; rfl)
        (fun i j hij => ⟨List.pairwise_iff_getElem.mp hbflex' i.val j.val (by clear * - hbfl' hn3 i; omega) (by clear * - hbfl' hn3 j; omega) hij,
          by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hcflex' i.val j.val (by clear * - hcfl' hn3 i; omega) (by clear * - hcfl' hn3 j; omega) hij⟩)
        (fun i hpos => by rw [hO_o2] at hpos; exact hcfOdeg' _ (List.getElem_mem _) hpos)
        (fun i => by simp_rw [hO_o2, hO_sum]; exact hO_term' _ (List.getElem_mem _))
        (fun i h2 => by rw [hO_o2, hO_u1]; exact hcfd2' _ (List.getElem_mem _) h2)
        (fun hpos => by
          rcases hb4p' hpos with ⟨hcnt, hall4⟩
          refine ⟨?_, fun i hi4 => by dsimp only [a]; rw [← hbu1_eq (bi i) (List.getElem_mem _)]; exact hall4 (bi i) (List.getElem_mem _) hi4⟩
          have hcard := card_fin_filter_eq_list_filter_length bf' (hbfl'.trans hn3.symm) (fun z => decide (z.deg = 4))
          rw [← hcard] at hcnt
          simpa [B, bi, decide_eq_true_eq] using hcnt)
        (fun h5 => by rw [hO_u1]; exact hc5u0' h5)
        (fun h4 => by rw [hO_u1, hO_sum]; exact hc4_c0' h4)
        (by
          rcases hDm'inv with h2 | ⟨h1, h2, ⟨y, hy, hyO⟩⟩
          · exact Or.inl h2
          · rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
            exact Or.inr ⟨h1, h2, ⟨⟨i, by clear * - hi hcfl' hn3; omega⟩, by rw [hO_o2]; exact hyO⟩⟩)
        (by
          rcases hw_u0' with ⟨w, hw, hw3, hwu⟩
          rcases List.getElem_of_mem hw with ⟨i, hi, rfl⟩
          exact ⟨⟨i, by clear * - hi hcfl' hn3; omega⟩, hw3, by rw [hO_u1]; exact hwu⟩)
        (by rw [hA_eq]; exact hub_b') (by rw [hSB_eq]; exact hs1'') (by rw [hSB_eq, hSC_eq]; exact hs2'')
        (by rw [hA_eq, hF_eq]; exact hsum_f') hsrc'' hsrb''
        (by
          rcases hdone' with h3 | ⟨hsr, hrest⟩
          · exact Or.inl h3
          · refine Or.inr ⟨by rw [hdc_eq]; exact hsr, ?_⟩
            rcases hrest with h1 | h2 | h3 | h4
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl (by rw [hdi_eq]; exact h3)))
            · exact Or.inr (Or.inr (Or.inr (by rw [hO_u1]; exact h4))))
    · exact s5_originA_hi_regime_close hM3' hp2 hpq hq3 hqt hlow hb1 hc1 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' (by clear * - hbf0'; omega) hcfall' (by rcases hc0_54' with h | h <;> omega)
        (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0'; omega) hs1'' hs2'' hsum_f' hsrc'' hsrb''
        (by rcases hdone' with h3 | ⟨hsr, _⟩; exact Or.inr h3; exact Or.inl hsr) hd'
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩
  rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
  exact hres


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
