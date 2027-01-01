import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H4.R1.H3.R1 for F3-A b4_cge5_clean2

Runs `s5_F3A_b4_cge5_clean2_loop` and dispatches into:
1. `H1`: universal high-regime closer.
2. `H2`: universal theta-certificate realizer.
3. `H3`: pure low-regime theta-certificate producer for terminal states.
4. `H4`: handoff into `b4_c3` when `cf[0].deg = 3` and `s5DcapAll < sr'`.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1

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


private lemma s5ItemsU1_le_dF (L : List S5Item) (h1 : ∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) :
    s5ItemsU1 L ≤ s5ItemsDF L := by
  dsimp only [s5ItemsU1, s5ItemsDF]
  induction L with
  | nil => simp
  | cons a tl ih =>
    have ha := s5Item_dF_eq_u1_add_O a (h1 a (by simp))
    have htl := ih (fun it hit => h1 it (by simp [hit]))
    simp only [List.map_cons, List.sum_cons]
    change a.u1 + (tl.map s5ItemU1).sum ≤ a.dF + (tl.map S5Item.dF).sum
    omega


private lemma s5_item_op1_u1_eq_dF (it : S5Item) (h1 : ∀ op ∈ it.ops, s5OpDF op = 1) :
    it.u1 = it.dF :=
  (s5Item_u1_only_O0 it h1).2


private lemma s5Lex_to_deg_pw {L : List S5Item} (h : List.Pairwise s5LexItems L) :
    List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
  h.imp (fun hab => by dsimp only [s5LexItems] at hab; omega)


private lemma s5_filter_length_eq_finset_card {M : ℕ} (L : List S5Item) (hL : L.length = M)
    (P : S5Item → Prop) [DecidablePred P] :
    (L.filter (fun z => decide (P z))).length =
      (Finset.univ.filter (fun i : Fin M => P (L[i.val]'(by omega)))).card := by
  have hsum_f : ∀ (xs : List S5Item), (xs.filter (fun z => decide (P z))).length =
      (xs.map (fun z => if P z then 1 else 0)).sum := by
    intro xs; induction xs with | nil => rfl | cons x r ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hP : P x
      · simp [hP, ih]; omega
      · simp [hP, ih]
  have hof : L = List.ofFn (fun i : Fin M => L[i.val]'(by omega)) := by
    apply List.ext_getElem (by simp [hL]); intro i hi _; simp
  conv_lhs => rw [hsum_f, hof, List.map_ofFn, List.sum_ofFn]
  rw [Finset.card_filter]; rfl


private lemma s5_count_eq_finset_card {M : ℕ} (L : List S5Item) (hL : L.length = M) (x : S5Item) :
    Multiset.count x (L : Multiset S5Item) =
      (Finset.univ.filter (fun i : Fin M => L[i.val]'(by omega) = x)).card := by
  rw [Multiset.coe_count, List.count_eq_length_filter]
  exact s5_filter_length_eq_finset_card L hL (fun z => z = x)


private lemma s5_card_ms (L1 L2 : List S5Item) (x : S5Item) (P : S5Item → Bool)
    (hms : (x ::ₘ (L1 : Multiset S5Item)) = (L2 : Multiset S5Item)) :
    (L1.filter P).length + (if P x then 1 else 0) = (L2.filter P).length := by
  have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => P z = true)).card) hms
  simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card] at h
  cases hP : P x
  · simp [hP] at h ⊢; clear * - h; omega
  · simp [hP] at h ⊢; clear * - h; omega


private lemma s5_card_ms_c (L1 L2 : List S5Item) (cj c0 c0' : S5Item) (P : S5Item → Bool)
    (hms : (cj ::ₘ c0 ::ₘ (L1 : Multiset S5Item)) = (c0' ::ₘ (L2 : Multiset S5Item))) :
    (L1.filter P).length + (if P cj then 1 else 0) + (if P c0 then 1 else 0) =
      (L2.filter P).length + (if P c0' then 1 else 0) := by
  have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => P z = true)).card) hms
  simp only [Multiset.filter_cons, Multiset.filter_coe] at h
  cases h1 : P cj <;> cases h2 : P c0 <;> cases h3 : P c0' <;> (simp [h1, h2, h3] at h ⊢; clear * - h; omega)


private lemma s5_idx0_lt4 {M : ℕ} {L : List S5Item} (hM4 : 4 ≤ M) (hL : L.length = M) : 0 < L.length := by
  rw [hL]; exact Nat.lt_of_lt_of_le (by decide) hM4


private lemma s5_idx0_lt4_sub1 {M : ℕ} {L : List S5Item} (hM4 : 4 ≤ M) (hL : L.length = M - 1) : 0 < L.length := by
  rw [hL]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (by decide) hM4)


private lemma s5_idx_last4 {M : ℕ} {L : List S5Item} (hM4 : 4 ≤ M) (hL : L.length = M) : M - 1 < L.length := by
  rw [hL]; exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hM4) Nat.zero_lt_one


private lemma s5_idx_last4_sub1 {M : ℕ} {L : List S5Item} (hM4 : 4 ≤ M) (hL : L.length = M - 1) : M - 2 < L.length := by
  rw [hL]; clear * - hM4; omega


private lemma s5_fin_lt_len {M : ℕ} {L : List S5Item} (w : Fin M) (hL : L.length = M) : w.val < L.length := by
  rw [hL]; exact w.isLt


private lemma s5_lt_of_eq {M i : ℕ} {L : List S5Item} (hi : i < M) (hL : L.length = M) : i < L.length := by
  rw [hL]; exact hi


private lemma s5_b4_dcap_eq {M : ℕ} (bf cf : List S5Item) (hM3 : 3 ≤ M)
    (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) bf)
    (hcpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) cf)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb0 : 3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg)
    (hc0 : 3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg) :
    s5DcapAll bf cf + 1 =
      min (bf.filter (fun z => decide (z.deg = 4))).length (cf.filter (fun z => decide (4 ≤ z.deg))).length +
      min (bf.filter (fun z => decide (3 ≤ z.deg))).length (cf.filter (fun z => decide (3 ≤ z.deg))).length := by
  have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hb0 hc0
  rw [h1]
  have hzip_sum : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
      ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hbfl, hcfl])
    intro i hi _; simp
  rw [hzip_sum]
  have hcnt : ∀ (L : List S5Item) (hL : L.length = M) (P : S5Item → Bool),
      (L.filter P).length = (Finset.univ.filter (fun i : Fin M => P (L[i.val]'(by clear * - i hL; omega)) = true)).card := by
    intro L hL P
    have hsum_f : ∀ (xs : List S5Item), (xs.filter P).length = (xs.map (fun z => if P z then 1 else 0)).sum := by
      intro xs; induction xs with | nil => rfl | cons x r ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hP : P x
        · simp [ih]
        · simp [ih]; omega
    have hof : L = List.ofFn (fun i : Fin M => L[i.val]'(by clear * - i hL; omega)) := by
      apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    conv_lhs => rw [hsum_f, hof, List.map_ofFn, List.sum_ofFn]
    rw [Finset.card_filter]; rfl
  have hpref : ∀ (L : List S5Item) (hL : L.length = M) (hpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) L)
      (k : ℕ) (i : Fin M), k ≤ (L[i.val]'(by clear * - i hL; omega)).deg ↔
        i.val < (L.filter (fun z => decide (k ≤ z.deg))).length := by
    intro L hL hpw k i
    rw [hcnt L hL (fun z => decide (k ≤ z.deg))]
    let S := Finset.univ.filter (fun j : Fin M => k ≤ (L[j.val]'(by clear * - j hL; omega)).deg)
    have hS_eq : (Finset.univ.filter (fun j : Fin M => decide (k ≤ (L[j.val]'(by clear * - j hL; omega)).deg) = true)) = S := by
      ext j; simp [S]
    rw [hS_eq]
    have hmono : ∀ j1 j2 : Fin M, j1.val ≤ j2.val → k ≤ (L[j2.val]'(by clear * - j2 hL; omega)).deg →
        k ≤ (L[j1.val]'(by clear * - j1 hL; omega)).deg := fun j1 j2 hle h2 => by
      by_cases he : j1.val = j2.val
      · have : j1 = j2 := Fin.ext he; subst this; exact h2
      · have := list_pairwise_ge_getElem hpw (i := j1.val) (j := j2.val) (by clear * - hle he; omega) (by clear * - j2 hL; omega)
        clear * - this h2; omega
    constructor
    · intro hi
      have hsub : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)) ⊆ S := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono j i (Finset.mem_filter.mp hj).2 hi⟩
      have hcard_le : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)).card = i.val + 1 := by
        have hbij : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)).image Fin.val = Finset.range (i.val + 1) := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; clear * - hj; omega
          · intro hn; exact ⟨⟨n, by clear * - hn i; omega⟩, by dsimp only; clear * - hn; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      have := Finset.card_le_card hsub; rw [hcard_le] at this; clear * - this; omega
    · intro hlt
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin M => j.val < i.val) := fun j hj => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; exact hnot (hmono i j (by clear * - hge; omega) (Finset.mem_filter.mp hj).2)
      have hcard_lt : (Finset.univ.filter (fun j : Fin M => j.val < i.val)).card = i.val := by
        have hbij : (Finset.univ.filter (fun j : Fin M => j.val < i.val)).image Fin.val = Finset.range i.val := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hn; exact ⟨⟨n, by clear * - hn i; omega⟩, hn, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      have := Finset.card_le_card hsub; rw [hcard_lt] at this; clear * - this hlt; omega
  have ha4_eq : (bf.filter (fun z => decide (z.deg = 4))).length = (bf.filter (fun z => decide (4 ≤ z.deg))).length := by
    congr 1; apply List.filter_congr; intro z hz; have := hb2 z hz; simp; clear * - this; omega
  rw [ha4_eq]
  have hterm : ∀ i : Fin M,
      min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) =
      (if 4 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg ∧ 4 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then 1 else 0) +
      (if 3 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg ∧ 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then 1 else 0) := fun i => by
    have hbi := hb2 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
    have hci := hc2 _ (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega))
    by_cases h1 : 4 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg ∧ 4 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg <;>
      by_cases h2 : 3 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg ∧ 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg <;>
      (simp [h1, h2]; clear * - hbi hci h1 h2; omega)
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  have hmin_card : ∀ (k : ℕ),
      (∑ i : Fin M, if k ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg ∧ k ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then 1 else 0) =
      min (bf.filter (fun z => decide (k ≤ z.deg))).length (cf.filter (fun z => decide (k ≤ z.deg))).length := fun k => by
    rw [← Finset.card_filter]
    have heq : (Finset.univ.filter (fun i : Fin M => k ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg ∧ k ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)) =
        Finset.univ.filter (fun i : Fin M => i.val < min (bf.filter (fun z => decide (k ≤ z.deg))).length (cf.filter (fun z => decide (k ≤ z.deg))).length) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpref bf hbfl hbpw k i, hpref cf hcfl hcpw k i, lt_min_iff]
    rw [heq]
    have hleM : min (bf.filter (fun z => decide (k ≤ z.deg))).length (cf.filter (fun z => decide (k ≤ z.deg))).length ≤ M := by
      have := List.length_filter_le (fun z => decide (k ≤ z.deg)) bf; clear * - this hbfl; omega
    have hbij : (Finset.univ.filter (fun i : Fin M => i.val < min (bf.filter (fun z => decide (k ≤ z.deg))).length (cf.filter (fun z => decide (k ≤ z.deg))).length)).image Fin.val =
        Finset.range (min (bf.filter (fun z => decide (k ≤ z.deg))).length (cf.filter (fun z => decide (k ≤ z.deg))).length) := by
      ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hn; exact ⟨⟨n, by clear * - hn hleM; omega⟩, hn, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  rw [hmin_card 4, hmin_card 3]


private lemma s5_b4_clean2_run_step {M b₁ c₁ sr Dm b_hi : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hDm1 : 1 ≤ Dm)
    (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ∧ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ≤ 4)
    (hcf0 : 4 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF + 1)
    (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ it.deg + (bf[M - 1]'(s5_idx_last4 hM4 hbfl)).deg)
    (hDm_le : Dm ≤ 2 + b_hi)
    (hDc_ge : Dm = 1 ∨ s5ItemsU1 cf + Dm ≤ s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr)
    (jb jc : ℕ) (hjbM : jb < M) (hjcM : jc < M) (hjc_ne : jc ≠ 0)
    (h_cl : (cf[jc]'(s5_lt_of_eq hjcM hcfl)).ops = [])
    (hlt : (cf[jc]'(s5_lt_of_eq hjcM hcfl)).deg < (bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg)
    (he : (bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg - (cf[jc]'(s5_lt_of_eq hjcM hcfl)).deg ≤
      (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg - 2)
    (hsr_ge : (bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg - 2 ≤ sr)
    (hb_keep3 : ∃ kb, ∃ hkbM : kb < M, kb ≠ jb ∧ 3 ≤ (bf[kb]'(s5_lt_of_eq hkbM hbfl)).deg)
    (hc_keep3 : 3 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg -
      ((bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg - (cf[jc]'(s5_lt_of_eq hjcM hcfl)).deg))
    (hb_post : (∀ (b_n c_n : List S5Item) (hbnl : b_n.length = M - 1) (hcnl : c_n.length = M - 1),
      List.Pairwise s5LexItems b_n → List.Pairwise s5LexItems c_n →
      ((bf[jb]'(s5_lt_of_eq hjbM hbfl)) ::ₘ (b_n : Multiset S5Item)) = (bf : Multiset S5Item) →
      ((cf[jc]'(s5_lt_of_eq hjcM hcfl)) ::ₘ (cf[0]'(s5_idx0_lt4 hM4 hcfl)) ::ₘ (c_n : Multiset S5Item)) =
        (⟨(cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg -
            ((bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg - (cf[jc]'(s5_lt_of_eq hjcM hcfl)).deg),
          S5Op.pairC (bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg (cf[jc]'(s5_lt_of_eq hjcM hcfl)).deg
            (bf[jb]'(s5_lt_of_eq hjbM hbfl)).ops (cf[jc]'(s5_lt_of_eq hjcM hcfl)).ops ::
            (cf[0]'(s5_idx0_lt4 hM4 hcfl)).ops⟩ ::ₘ (cf : Multiset S5Item)) →
      let sr' := sr - ((bf[jb]'(s5_lt_of_eq hjbM hbfl)).deg - 2)
      let b_hi' := max b_hi (bf[jb]'(s5_lt_of_eq hjbM hbfl)).dF
      ((b_hi' ≤ (b_n[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF) ∨
        ((∀ it ∈ b_n, it.deg = 3 → b_hi' ≤ it.dF) ∧ 3 ≤ (b_n.filter (fun z => decide (z.deg = 3))).length)) ∧
      (((c_n[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (c_n.filter (fun z => decide (4 ≤ z.deg))).length < (b_n.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (c_n[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        2 ≤ (b_n.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ b_n, it.deg = 4 → b_hi' ≤ it.dF) ∧
      ((∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
          3 ≤ (b_n[w1.val]'(s5_fin_lt_len w1 hbnl)).deg ∧
          3 ≤ (b_n[w2.val]'(s5_fin_lt_len w2 hbnl)).deg ∧
          b_hi' ≤ (b_n[w1.val]'(s5_fin_lt_len w1 hbnl)).dF ∧
          b_hi' ≤ (b_n[w2.val]'(s5_fin_lt_len w2 hbnl)).dF) ∨ 2 * b_hi' + 1 ≤ b₁) ∧
      ((bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF ≤ (b_n[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF) ∧
      (((c_n.filter (fun z => decide (4 ≤ z.deg))).length < (b_n.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (c_n[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (c_n.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 c_n ≤ (M - 1) + c₁) ∧
      (((c_n[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (c_n.filter (fun z => decide (4 ≤ z.deg))).length < (b_n.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (c_n[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (c_n.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF b_n ≤ (M - 1) + b₁) ∧
      ((b_n.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
        (∀ it ∈ b_n, 3 ≤ it.deg) ∨
        ((∀ z ∈ b_n, z.deg = 2 → z.ops ≠ []) ∧
          (((c_n[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ 5 ∧
              (c_n.filter (fun z => decide (3 ≤ z.deg))).length ≤ (b_n.filter (fun z => decide (3 ≤ z.deg))).length) ∨
            ∀ it ∈ c_n, it.deg = 3 → s5ItemO it = 0 → it.ops = []))))) :
    ∃ (bn cn : List S5Item) (sr' Dm' b_hi' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (3 ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ∧ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ≤ 4) ∧
      3 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ z ∈ bn, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF + 1) ∧
      (∀ z ∈ cn, z.deg = 2 → z.ops = []) ∧
      (∀ it ∈ cn, it.ops ≠ [] → (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ it.deg + (bn[M - 2]'(s5_idx_last4_sub1 hM4 hbnl)).deg) ∧
      Dm' ≤ 2 + b_hi' ∧
      (Dm' = 1 ∨ s5ItemsU1 cn + Dm' ≤ s5ItemsDF cn) ∧
      ((b_hi' ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF) ∨
        ((∀ it ∈ bn, it.deg = 3 → b_hi' ≤ it.dF) ∧ 3 ≤ (bn.filter (fun z => decide (z.deg = 3))).length)) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        2 ≤ (bn.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bn, it.deg = 4 → b_hi' ≤ it.dF) ∧
      ((∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
          3 ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).deg ∧
          3 ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).deg ∧
          b_hi' ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).dF ∧
          b_hi' ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).dF) ∨ 2 * b_hi' + 1 ≤ b₁) ∧
      ((bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
        (∀ it ∈ bn, 3 ≤ it.deg) ∨
        ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
          (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ 5 ∧
              (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
            ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = []))) ∧
      (((cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cn ≤ (M - 1) + c₁) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bn ≤ (M - 1) + b₁) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS bf + s5ItemsDS cf ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧ 3 + sr' + s5ItemsU1 cn ≤ (M - 1) + c₁ ∧
      ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧ sr' = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
      0 < s5ItemsDF bn + s5ItemsDF cn := by
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_le4 : ∀ it ∈ bf, it.deg ≤ 4 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact hbf0.2 | succ j =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => ⟨hb2 it hit, hb_le4 it hit⟩
  have hcdom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j =>
      exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by exact Nat.zero_lt_succ _) hi
  have hblb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let a3 := (bf.filter (fun z => decide (z.deg = 3))).length
  let a2 := (bf.filter (fun z => decide (z.deg = 2))).length
  let kge4 := (cf.filter (fun z => decide (4 ≤ z.deg))).length
  let kge3 := (cf.filter (fun z => decide (3 ≤ z.deg))).length
  let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
  let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
  have ha_split : a4 + a3 + a2 = M ∧ (bf.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 ∧
      2 * a4 + a3 = 1 + sr + c₁ := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length +
          (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2, h3⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hcases : x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hcases with h | h | h <;> (simp [h]; clear * - h1 h2 h3; omega)
    rcases hpart bf hbrng with ⟨h1, h2, h3⟩
    exact ⟨by clear * - h1 hbfl; omega, h2, by clear * - h3 hs1 hbfl; omega⟩
  have hk_split : kge4 + k3 = kge3 ∧ kge3 + k2 = M ∧ 1 ≤ kge4 := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg) →
        (L.filter (fun z => decide (4 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 3))).length =
          (L.filter (fun z => decide (3 ≤ z.deg))).length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons]
        by_cases h4 : 4 ≤ x.deg
        · simp [h4, show 3 ≤ x.deg by clear * - h4; omega, show ¬ x.deg = 3 by clear * - h4; omega, show ¬ x.deg = 2 by clear * - h4; omega]; clear * - h1 h2; omega
        · by_cases h3 : x.deg = 3
          · simp [h3]; clear * - h1 h2; omega
          · have h2x : x.deg = 2 := by clear * - hx h4 h3; omega
            simp [h2x]; clear * - h1 h2; omega
    rcases hpart cf hc2 with ⟨h1, h2⟩
    have h1k4 : 1 ≤ kge4 := by
      have hm : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cf.filter (fun z => decide (4 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcf0]⟩
      exact List.length_pos_of_mem hm
    exact ⟨h1, by clear * - h2 hcfl; omega, h1k4⟩
  have hdcap_eq : s5DcapAll bf cf + 1 = min a4 kge4 + min (a4 + a3) kge3 := by
    have h := s5_b4_dcap_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbrng hc2 hbf0.1 (by clear * - hcf0; omega)
    rw [ha_split.2.1] at h; exact h
  let bj := bf[jb]'(by clear * - hjbM hbfl; omega)
  let cj := cf[jc]'(by clear * - hjcM hcfl; omega)
  let c0 := cf[0]'(by clear * - hM4 hcfl; omega)
  let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
  let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
  rcases s5_pk_step_pairC_host (hc := 0) bf cf hM4 hbfl hcfl hbf_all hcf_all hjbM (by clear * - hM4; omega) hjcM hjc_ne
      hb_keep3 (Or.inl hc_keep3) hlt he hsr_ge hs1 hs2 hsrc hsrb with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hbnall, hbn0, hcnlex, hcnall, hcn0, hc0'in, hms_b, hms_c,
     hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
  change (bj ::ₘ (bn : Multiset S5Item)) = (bf : Multiset S5Item) at hms_b
  change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (cf : Multiset S5Item)) at hms_c
  change c0' ∈ cn at hc0'in
  have hbn_sub : ∀ it ∈ bn, it ∈ bf := fun it hit =>
    Multiset.mem_coe.mp (hms_b ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit))
  have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ cf := fun it hit => by
    have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit) (b := c0)) (b := cj)
    rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with rfl | h; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp h)
  have hop_df : s5OpDF op = 2 + bj.dF := by
    dsimp only [op, cj]; simp only [s5OpDF, S5Item.dF, h_cl, s5OpsDF]; clear * - ; omega
  let sr' := sr - (bj.deg - 2)
  let b_hi' := max b_hi bj.dF
  let Dm' := max Dm (2 + bj.dF)
  have hc0'3 : 3 ≤ c0'.deg := hc_keep3
  have hcn_le_c0 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ c0.deg := by
    rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | h
    · rw [h]; dsimp only [c0']; clear * - ; omega
    · exact hcdom _ h
  have hbn_tail_ge : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg :=
    hblb _ (hbn_sub _ (List.getElem_mem _))
  have hU1_cn : s5ItemsU1 cn = s5ItemsU1 cf := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hms_c
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcj_u1 : s5ItemU1 cj = 0 := by dsimp only [cj]; simp [s5ItemU1, h_cl]
    have hc0'_u1 : s5ItemU1 c0' = s5ItemU1 c0 := by
      simp only [s5ItemU1, c0', List.filter_cons, hop_df]
      have : ¬ (2 + bj.dF = 1) := by clear * - ; omega
      simp [this]
    dsimp only [s5ItemsU1]; clear * - h1 hcj_u1 hc0'_u1; omega
  have hDF_bn : s5ItemsDF bn + bj.dF = s5ItemsDF bf := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms_b
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [s5ItemsDF]; clear * - h1; omega
  have hDF_cn : s5ItemsDF cn = s5ItemsDF cf + (2 + bj.dF) := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms_c
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcj_df : cj.dF = 0 := by dsimp only [cj]; simp [S5Item.dF, h_cl, s5OpsDF]
    have hc0'_df : c0'.dF = (2 + bj.dF) + c0.dF := by
      simp only [S5Item.dF, c0', s5OpsDF, hop_df]
    dsimp only [s5ItemsDF]; clear * - h1 hcj_df hc0'_df; omega
  have hDc_ge' : Dm' = 1 ∨ s5ItemsU1 cn + Dm' ≤ s5ItemsDF cn := by
    right
    have hge_u1 : s5ItemsU1 cf ≤ s5ItemsDF cf := s5ItemsU1_le_dF cf (fun it hit op hop => (hcf_ops it hit op hop).1)
    rcases hDc_ge with h1 | hge
    · rw [hU1_cn, hDF_cn]; dsimp only [Dm']; clear * - h1 hge_u1; omega
    · rw [hU1_cn, hDF_cn]; dsimp only [Dm']; clear * - hge hge_u1; omega
  have hpost := hb_post bn cn hbnl hcnl hbnlex hcnlex hms_b hms_c
  have hna3' : ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧ sr' = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨hbn3, hcn3, hsr'm, hb1e, hc1e⟩
    have hbj34 : bj.deg = 3 ∨ bj.deg = 4 := by
      have h1 := hb_le4 _ (List.getElem_mem (l := bf) (n := jb) (by clear * - hjbM hbfl; omega))
      have h2 := hc2 _ (List.getElem_mem (l := cf) (n := jc) (by clear * - hjcM hcfl; omega))
      dsimp only [bj]; clear * - h1 h2 hlt; omega
    have hcj23 : cj.deg = 2 ∨ cj.deg = 3 := by
      have h2 := hc2 _ (List.getElem_mem (l := cf) (n := jc) (by clear * - hjcM hcfl; omega))
      dsimp only [bj] at hbj34; dsimp only [cj]; clear * - h2 hbj34 hlt; omega
    have ha4_le1 : a4 ≤ 1 := by
      have h1 := s5_card_ms bn bf bj (fun z => decide (z.deg = 4)) hms_b
      have hbn4z : (bn.filter (fun z => decide (z.deg = 4))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro it hit; simp; have h3 := hbn3 it hit; clear * - h3; omega
      dsimp only [a4]; split_ifs at h1 <;> (clear * - h1 hbn4z; omega)
    have ha2z : a2 = 0 := by
      have h1 := s5_card_ms bn bf bj (fun z => decide (z.deg = 2)) hms_b
      have hbn2z : (bn.filter (fun z => decide (z.deg = 2))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro it hit; simp; have h3 := hbn3 it hit; clear * - h3; omega
      have hbjne2 : bj.deg ≠ 2 := by clear * - hbj34; omega
      dsimp only [a2]; simp only [hbjne2, decide_false, Bool.false_eq_true, ↓reduceIte, hbn2z] at h1; clear * - h1; omega
    have hk2_le1 : k2 ≤ 1 := by
      have h1 := s5_card_ms_c cn cf cj c0 c0' (fun z => decide (z.deg = 2)) hms_c
      have hcn2z : (cn.filter (fun z => decide (z.deg = 2))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro it hit; simp; have h3 := hcn3 it hit; clear * - h3; omega
      have hc0'ne2 : c0'.deg ≠ 2 := by clear * - hc0'3; omega
      have hc0ne2 : c0.deg ≠ 2 := by dsimp only [c0]; clear * - hcf0; omega
      dsimp only [k2]; simp only [hc0ne2, hc0'ne2, decide_false, Bool.false_eq_true, ↓reduceIte, hcn2z] at h1
      split_ifs at h1 <;> (clear * - h1; omega)
    dsimp only [sr'] at hsr'm
    clear * - hdcap_eq hover ha_split hk_split ha4_le1 ha2z hk2_le1 hbj34 hsr'm hb1e hc1e hM4; omega
  refine ⟨bn, cn, sr', Dm', b_hi', hbnl, hcnl, by dsimp only [Dm']; clear * - hDm1; omega,
    hbnlex, hcnlex, hbnall, hcnall,
    ⟨hbn0, hb_le4 _ (hbn_sub _ (List.getElem_mem _))⟩, hcn0,
    fun it hit => hbf_op1 it (hbn_sub it hit),
    fun it hit q hq => by
      rcases hcn_mem it hit with rfl | hmem
      · rcases List.mem_cons.mp hq with rfl | hq0
        · rw [hop_df]; dsimp only [Dm']; clear * - ; omega
        · have := hcf_ops _ (List.getElem_mem _) q hq0; dsimp only [Dm']; clear * - this; omega
      · have := hcf_ops it hmem q hq; dsimp only [Dm']; clear * - this; omega,
    fun z hz hz2 hne => by
      have h1 := hbf_d2t z (hbn_sub z hz) hz2 hne; have h2 := hpost.2.2.2.1; clear * - h1 h2; omega,
    fun z hz hz2 => by
      rcases hcn_mem z hz with rfl | hmem
      · exfalso; clear * - hc0'3 hz2; omega
      · exact hcf_2cl z hmem hz2,
    fun it hit hne => by
      rcases hcn_mem it hit with rfl | hmem
      · dsimp only [c0']
        have hdiff : bj.deg - cj.deg ≤ 2 := by
          have h1 := hb_le4 _ (List.getElem_mem (l := bf) (n := jb) (by clear * - hjbM hbfl; omega))
          have h2 := hc2 _ (List.getElem_mem (l := cf) (n := jc) (by clear * - hjcM hcfl; omega))
          dsimp only [bj, cj]; clear * - h1 h2; omega
        have hbn2 : 2 ≤ (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg := (hbnall _ (List.getElem_mem _)).1
        clear * - hcn_le_c0 hdiff hbn2; omega
      · have h1 := hcf_gap it hmem hne; dsimp only [c0] at hcn_le_c0; clear * - h1 hcn_le_c0 hbn_tail_ge; omega,
    by dsimp only [Dm', b_hi']; clear * - hDm_le; omega, hDc_ge',
    hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.2, hpost.2.2.2.2.1, hpost.2.2.2.2.2.1,
    hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb',
    by have hbj3 : 3 ≤ bj.deg := by
         have := hc2 _ (List.getElem_mem (l := cf) (n := jc) (by clear * - hjcM hcfl; omega)); dsimp only [bj]; clear * - this hlt; omega
       dsimp only [sr', bj]; dsimp only [bj] at hDF_bn hbj3; clear * - hub_b hDF_bn hbj3 hsr_ge; omega,
    by rw [hU1_cn]; have hbj3 : 3 ≤ bj.deg := by
         have := hc2 _ (List.getElem_mem (l := cf) (n := jc) (by clear * - hjcM hcfl; omega)); dsimp only [bj]; clear * - this hlt; omega
       dsimp only [sr', bj]; dsimp only [bj] at hbj3; clear * - hub_c hbj3 hsr_ge; omega,
    hna3', by rw [hDF_cn]; clear * - ; omega⟩


private lemma s5_b4_clean2_br1_cap_eq2 {M b₁ c₁ sr b_hi : ℕ} (bf : List S5Item)
    (hM4 : 4 ≤ M) (hc1 : 1 ≤ c₁) (hbfl : bf.length = M)
    (hbpw : List.Pairwise (fun a b : S5Item => a.deg ≥ b.deg) bf)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg)
    (hbf0 : 3 ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ∧ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ≤ 4)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hCap_b : (∃ w1 w2 : Fin M, w1 ≠ w2 ∧
        3 ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).deg ∧
        3 ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).deg ∧
        b_hi ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).dF ∧
        b_hi ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).dF) ∨ 2 * b_hi + 1 ≤ b₁)
    (h_b_struct : (bf.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
      (∀ it ∈ bf, 3 ≤ it.deg) ∨
      (∀ z ∈ bf, z.deg = 2 → z.ops ≠ []))
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (ha_split : (bf.filter (fun z => decide (z.deg = 4))).length +
        (bf.filter (fun z => decide (z.deg = 3))).length +
        (bf.filter (fun z => decide (z.deg = 2))).length = M ∧
      (bf.filter (fun z => decide (3 ≤ z.deg))).length =
        (bf.filter (fun z => decide (z.deg = 4))).length + (bf.filter (fun z => decide (z.deg = 3))).length ∧
      2 * (bf.filter (fun z => decide (z.deg = 4))).length + (bf.filter (fun z => decide (z.deg = 3))).length = 1 + sr + c₁)
    (hsr_pos : 1 ≤ sr)
    (hsr_ge2_of_a4 : 1 ≤ (bf.filter (fun z => decide (z.deg = 4))).length → 2 ≤ sr)
    (jbF : Fin M)
    (hjb_min_dF : ∀ i : Fin M, 3 ≤ (bf[i.val]'(s5_fin_lt_len i hbfl)).deg →
      (bf[jbF.val]'(s5_fin_lt_len jbF hbfl)).dF ≤ (bf[i.val]'(s5_fin_lt_len i hbfl)).dF)
    (ha34_eq2 : (bf.filter (fun z => decide (z.deg = 4))).length + (bf.filter (fun z => decide (z.deg = 3))).length = 2) :
    2 * max b_hi (bf[jbF.val]'(s5_fin_lt_len jbF hbfl)).dF + 1 ≤ b₁ := by
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let a3 := (bf.filter (fun z => decide (z.deg = 3))).length
  let a2 := (bf.filter (fun z => decide (z.deg = 2))).length
  change a4 + a3 + a2 = M ∧ (bf.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 ∧ 2 * a4 + a3 = 1 + sr + c₁ at ha_split
  change a4 + a3 = 2 at ha34_eq2
  have ha4_eq2 : a4 = 2 ∧ a3 = 0 ∧ sr = 2 ∧ c₁ = 1 := by
    rcases (show a4 = 0 ∨ a4 = 1 ∨ a4 = 2 by clear * - ha34_eq2; omega) with h | h | h
    · clear * - h ha34_eq2 ha_split hsr_pos hc1; omega
    · have hsr2 := hsr_ge2_of_a4 (by clear * - h; omega); clear * - h ha34_eq2 ha_split hsr2 hc1; omega
    · have hsr2 := hsr_ge2_of_a4 (by clear * - h; omega); clear * - h ha34_eq2 ha_split hsr2 hc1; omega
  have hdir : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] := by
    rcases h_b_struct with h1 | h2 | h3
    · exfalso; dsimp only [a4] at ha4_eq2; clear * - h1 ha4_eq2; omega
    · exfalso
      have ha2z : a2 = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp; have h3 := h2 z hz; clear * - h3; omega
      clear * - ha_split ha34_eq2 ha2z hM4; omega
    · exact h3
  have hDF_lb : (bf[0]'(by clear * - hM4 hbfl; omega)).dF + (bf[1]'(by clear * - hM4 hbfl; omega)).dF + a2 ≤ s5ItemsDF bf := by
    have ha4_0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 ∧ (bf[1]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
      have h1 : ∀ i (hi : i < M), 2 ≤ i → (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 := by
        intro i hi hi2; by_contra hne2
        have h3 : 3 ≤ (bf[i]'(by clear * - hi hbfl; omega)).deg := by
          have := hb2 _ (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl; omega)); clear * - this hne2; omega
        have h0 := list_pairwise_ge_getElem hbpw (i := 0) (j := i) (by omega) (by clear * - hi hbfl; omega)
        have h1' := list_pairwise_ge_getElem hbpw (i := 1) (j := i) (by clear * - hi2; omega) (by clear * - hi hbfl; omega)
        let S3 := Finset.univ.filter (fun j : Fin M => 3 ≤ (bf[j.val]'(by clear * - j hbfl; omega)).deg)
        have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin M)) ⊆ S3 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - h3 h0 h1'; omega⟩
        have hcard : S3.card = a4 + a3 := by
          rw [← ha_split.2.1]; exact (s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg)).symm
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> intro h <;> (have := congrArg Fin.val h; dsimp only at this; clear * - this hi2; omega)),
          Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; clear * - this hi2; omega), hcard] at hle
        clear * - hle ha34_eq2; omega
      have h04 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by clear * - ha4_eq2; omega : 0 < a4)) with ⟨w, hw⟩
        have hw4 : w.deg = 4 := by simpa using (List.mem_filter.mp hw).2
        rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨k, hk, rfl⟩
        cases k with | zero => exact hw4 | succ m =>
          have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hw4 hbf0; omega
      have h14 : (bf[1]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
        by_contra hne
        have hcnt : a4 ≤ 1 := by
          dsimp only [a4]; rw [s5_filter_length_eq_finset_card bf hbfl (fun z => z.deg = 4), Finset.card_filter]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M))]
          have hz : ∑ j ∈ Finset.univ.erase (⟨0, by clear * - hM4; omega⟩ : Fin M),
              (if (bf[j.val]'(by clear * - j hbfl; omega)).deg = 4 then 1 else 0) = 0 := by
            refine Finset.sum_eq_zero (fun j hj => ?_)
            have hjpos : 1 ≤ j.val := by
              have hne0 := Finset.ne_of_mem_erase hj; by_contra h; exact hne0 (Fin.ext (by dsimp only; clear * - h; omega))
            by_cases hj1 : j.val = 1
            · simp [hj1, hne]
            · have := h1 j.val j.isLt (by clear * - hjpos hj1; omega); simp [this]
          rw [hz]; split_ifs <;> (clear * - ; omega)
        clear * - hcnt ha4_eq2; omega
      exact ⟨h04, h14⟩
    have hsum_ofFn : s5ItemsDF bf = ∑ j : Fin M, (bf[j.val]'(by clear * - j hbfl; omega)).dF := by
      dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro r hr _; simp
    rw [hsum_ofFn]
    let f0 : Fin M := ⟨0, by clear * - hM4; omega⟩
    let f1 : Fin M := ⟨1, by clear * - hM4; omega⟩
    have hne01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ f0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ f1⟩)]
    have htail_ge : a2 ≤ ∑ j ∈ (Finset.univ.erase f0).erase f1, (bf[j.val]'(by clear * - j hbfl; omega)).dF := by
      have hcard : ((Finset.univ.erase f0).erase f1).card = a2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ f1⟩),
          Finset.card_erase_of_mem (Finset.mem_univ f0), Finset.card_fin]
        clear * - ha_split ha34_eq2; omega
      rw [← hcard]
      calc ((Finset.univ.erase f0).erase f1).card = ∑ _ ∈ (Finset.univ.erase f0).erase f1, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j hj => by
          have hj2 : (bf[j.val]'(by clear * - j hbfl; omega)).deg = 2 := by
            have hne1 := Finset.ne_of_mem_erase hj
            have hne0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            have hjge2 : 2 ≤ j.val := by
              by_contra hlt2
              rcases (show j.val = 0 ∨ j.val = 1 by clear * - hlt2; omega) with h | h
              · exact hne0 (Fin.ext h)
              · exact hne1 (Fin.ext h)
            by_contra hne2
            have h3 : 3 ≤ (bf[j.val]'(by clear * - j hbfl; omega)).deg := by
              have := hb2 _ (List.getElem_mem (l := bf) (n := j.val) (by clear * - j hbfl; omega)); clear * - this hne2; omega
            let S3 := Finset.univ.filter (fun r : Fin M => 3 ≤ (bf[r.val]'(by clear * - r hbfl; omega)).deg)
            have hsub : ({f0, f1, j} : Finset (Fin M)) ⊆ S3 := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f0]; clear * - ha4_0; omega⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [f1]; clear * - ha4_0; omega⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
            have hcard3 : S3.card = a4 + a3 := by
              rw [← ha_split.2.1]; exact (s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg)).symm
            have hle := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hne01, hne0.symm]), Finset.card_pair hne1.symm, hcard3] at hle
            clear * - hle ha34_eq2; omega
          have hne := hdir _ (List.getElem_mem (l := bf) (n := j.val) (by clear * - j hbfl; omega)) hj2
          cases hx : (bf[j.val]'(by clear * - j hbfl; omega)).ops with
          | nil => exact absurd hx hne
          | cons op rest =>
            have h1 := hbf_op1 _ (List.getElem_mem (l := bf) (n := j.val) (by clear * - j hbfl; omega)) op (by simp [hx])
            dsimp only [S5Item.dF]; rw [hx]; simp [s5OpsDF, h1])
    dsimp only [f0, f1] at htail_ge ⊢; clear * - htail_ge; omega
  have hbj_le0 := hjb_min_dF ⟨0, by clear * - hM4; omega⟩ hbf0.1
  have hbj_le1 : (bf[jbF.val]'(by clear * - jbF hbfl; omega)).dF ≤ (bf[1]'(by clear * - hM4 hbfl; omega)).dF := by
    have h13 : 3 ≤ (bf[1]'(by clear * - hM4 hbfl; omega)).deg := by
      by_contra hlt3
      have h12 : (bf[1]'(by clear * - hM4 hbfl; omega)).deg = 2 := by
        have := hb2 _ (List.getElem_mem (l := bf) (n := 1) (by clear * - hM4 hbfl; omega)); clear * - this hlt3; omega
      have hcnt : a4 + a3 ≤ 1 := by
        rw [← ha_split.2.1, s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg), Finset.card_filter]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M))]
        have hz : ∑ j ∈ Finset.univ.erase (⟨0, by clear * - hM4; omega⟩ : Fin M),
            (if 3 ≤ (bf[j.val]'(by clear * - j hbfl; omega)).deg then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hj1 : 1 ≤ j.val := by
            have hne0 := Finset.ne_of_mem_erase hj; by_contra h; exact hne0 (Fin.ext (by dsimp only; clear * - h; omega))
          by_cases he : j.val = 1
          · simp [he, h12]
          · have := list_pairwise_ge_getElem hbpw (i := 1) (j := j.val) (by clear * - hj1 he; omega) (by clear * - j hbfl; omega)
            simp [show ¬ 3 ≤ (bf[j.val]'(by clear * - j hbfl; omega)).deg by clear * - this h12; omega]
        rw [hz]; split_ifs <;> (clear * - ; omega)
      clear * - hcnt ha34_eq2; omega
    exact hjb_min_dF ⟨1, by clear * - hM4; omega⟩ h13
  have hbhi_ub : 2 * b_hi + 1 ≤ b₁ := by
    rcases hCap_b with ⟨w1, w2, hne, h31, h32, hd1, hd2⟩ | hb1ok
    · have hw_le1 : w1.val ≤ 1 ∧ w2.val ≤ 1 := by
        have h12 : ∀ w : Fin M, 3 ≤ (bf[w.val]'(by clear * - w hbfl; omega)).deg → w.val ≤ 1 := fun w hw => by
          by_contra hgt
          have h0 := list_pairwise_ge_getElem hbpw (i := 0) (j := w.val) (by clear * - hgt; omega) (by clear * - w hbfl; omega)
          have h1 := list_pairwise_ge_getElem hbpw (i := 1) (j := w.val) (by clear * - hgt; omega) (by clear * - w hbfl; omega)
          let S3 := Finset.univ.filter (fun r : Fin M => 3 ≤ (bf[r.val]'(by clear * - r hbfl; omega)).deg)
          have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩, w} : Finset (Fin M)) ⊆ S3 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hw h0; omega⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; clear * - hw h1; omega⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          have hcard3 : S3.card = a4 + a3 := by
            rw [← ha_split.2.1]; exact (s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg)).symm
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; constructor <;> intro h <;> (have := congrArg Fin.val h; dsimp only at this; clear * - this hgt; omega)),
            Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp only at this; clear * - this hgt; omega), hcard3] at hle
          clear * - hle ha34_eq2; omega
        exact ⟨h12 w1 h31, h12 w2 h32⟩
      have hsum_01 : 2 * b_hi ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF + (bf[1]'(by clear * - hM4 hbfl; omega)).dF := by
        have hne_v : w1.val ≠ w2.val := fun h => hne (Fin.ext h)
        rcases (show w1.val = 0 ∧ w2.val = 1 ∨ w1.val = 1 ∧ w2.val = 0 by clear * - hw_le1 hne_v; omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hw1' : w1 = ⟨0, by clear * - hM4; omega⟩ := Fin.ext h1
          have hw2' : w2 = ⟨1, by clear * - hM4; omega⟩ := Fin.ext h2
          subst hw1' hw2'; dsimp only at hd1 hd2; clear * - hd1 hd2; omega
        · have hw1' : w1 = ⟨1, by clear * - hM4; omega⟩ := Fin.ext h1
          have hw2' : w2 = ⟨0, by clear * - hM4; omega⟩ := Fin.ext h2
          subst hw1' hw2'; dsimp only at hd1 hd2; clear * - hd1 hd2; omega
      clear * - hsum_01 hDF_lb hub_b ha_split ha34_eq2 ha4_eq2; omega
    · exact hb1ok
  dsimp only at hbj_le0 hbj_le1; clear * - hbhi_ub hbj_le0 hbj_le1 hDF_lb hub_b ha_split ha34_eq2 ha4_eq2; omega


private lemma s5_b4_clean2_step_br1 {M b₁ c₁ sr Dm b_hi : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hc1 : 1 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ∧ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ≤ 4)
    (hcf0 : 4 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF + 1)
    (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ it.deg + (bf[M - 1]'(s5_idx_last4 hM4 hbfl)).deg)
    (hDm_le : Dm ≤ 2 + b_hi)
    (hDc_ge : Dm = 1 ∨ s5ItemsU1 cf + Dm ≤ s5ItemsDF cf)
    (hb_hi_ex : (b_hi ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF) ∨
      ((∀ it ∈ bf, it.deg = 3 → b_hi ≤ it.dF) ∧ 3 ≤ (bf.filter (fun z => decide (z.deg = 3))).length))
    (hb4_hi : ((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg = 3 ∨
        (cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
        5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg) →
      2 ≤ (bf.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bf, it.deg = 4 → b_hi ≤ it.dF)
    (hCap_b : (∃ w1 w2 : Fin M, w1 ≠ w2 ∧
        3 ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).deg ∧
        3 ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).deg ∧
        b_hi ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).dF ∧
        b_hi ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).dF) ∨ 2 * b_hi + 1 ≤ b₁)
    (h_b_struct : (bf.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
      (∀ it ∈ bf, 3 ≤ it.deg) ∨
      ((∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) ∧
        (((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ 5 ∧
            (cf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bf.filter (fun z => decide (3 ≤ z.deg))).length) ∨
          ∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → it.ops = [])))
    (hub_c3 : ((cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
        5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg) →
      3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁)
    (hub_bO : ((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg = 3 ∨
        (cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
        5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg) →
      3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bf ≤ M + b₁)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr)
    (hc0_5 : 5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg)
    (hk2_pos : 1 ≤ (cf.filter (fun z => decide (z.deg = 2))).length) :
    ∃ (bn cn : List S5Item) (sr' Dm' b_hi' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (3 ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ∧ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ≤ 4) ∧
      3 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ z ∈ bn, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF + 1) ∧
      (∀ z ∈ cn, z.deg = 2 → z.ops = []) ∧
      (∀ it ∈ cn, it.ops ≠ [] → (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ it.deg + (bn[M - 2]'(s5_idx_last4_sub1 hM4 hbnl)).deg) ∧
      Dm' ≤ 2 + b_hi' ∧
      (Dm' = 1 ∨ s5ItemsU1 cn + Dm' ≤ s5ItemsDF cn) ∧
      ((b_hi' ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF) ∨
        ((∀ it ∈ bn, it.deg = 3 → b_hi' ≤ it.dF) ∧ 3 ≤ (bn.filter (fun z => decide (z.deg = 3))).length)) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        2 ≤ (bn.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bn, it.deg = 4 → b_hi' ≤ it.dF) ∧
      ((∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
          3 ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).deg ∧
          3 ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).deg ∧
          b_hi' ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).dF ∧
          b_hi' ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).dF) ∨ 2 * b_hi' + 1 ≤ b₁) ∧
      ((bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
        (∀ it ∈ bn, 3 ≤ it.deg) ∨
        ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
          (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ 5 ∧
              (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
            ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = []))) ∧
      (((cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cn ≤ (M - 1) + c₁) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bn ≤ (M - 1) + b₁) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS bf + s5ItemsDS cf ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧ 3 + sr' + s5ItemsU1 cn ≤ (M - 1) + c₁ ∧
      ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧ sr' = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
      0 < s5ItemsDF bn + s5ItemsDF cn := by
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_le4 : ∀ it ∈ bf, it.deg ≤ 4 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact hbf0.2 | succ j =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => ⟨hb2 it hit, hb_le4 it hit⟩
  have hcdom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j =>
      exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by exact Nat.zero_lt_succ _) hi
  have hblb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  have hclb : ∀ it ∈ cf, (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let a3 := (bf.filter (fun z => decide (z.deg = 3))).length
  let a2 := (bf.filter (fun z => decide (z.deg = 2))).length
  let kge4 := (cf.filter (fun z => decide (4 ≤ z.deg))).length
  let kge3 := (cf.filter (fun z => decide (3 ≤ z.deg))).length
  let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
  let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
  let k3O := (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length
  have ha_split : a4 + a3 + a2 = M ∧ (bf.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 ∧
      2 * a4 + a3 = 1 + sr + c₁ := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length +
          (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2, h3⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hcases : x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hcases with h | h | h <;> (simp [h]; clear * - h1 h2 h3; omega)
    rcases hpart bf hbrng with ⟨h1, h2, h3⟩
    exact ⟨by clear * - h1 hbfl; omega, h2, by clear * - h3 hs1 hbfl; omega⟩
  have hk_split : kge4 + k3 = kge3 ∧ kge3 + k2 = M ∧ 1 ≤ kge4 := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg) →
        (L.filter (fun z => decide (4 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 3))).length =
          (L.filter (fun z => decide (3 ≤ z.deg))).length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons]
        by_cases h4 : 4 ≤ x.deg
        · simp [h4, show 3 ≤ x.deg by clear * - h4; omega, show ¬ x.deg = 3 by clear * - h4; omega, show ¬ x.deg = 2 by clear * - h4; omega]; clear * - h1 h2; omega
        · by_cases h3 : x.deg = 3
          · simp [h3]; clear * - h1 h2; omega
          · have h2x : x.deg = 2 := by clear * - hx h4 h3; omega
            simp [h2x]; clear * - h1 h2; omega
    rcases hpart cf hc2 with ⟨h1, h2⟩
    have h1k4 : 1 ≤ kge4 := by
      have hm : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cf.filter (fun z => decide (4 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcf0]⟩
      exact List.length_pos_of_mem hm
    exact ⟨h1, by clear * - h2 hcfl; omega, h1k4⟩
  have hdcap_eq : s5DcapAll bf cf + 1 = min a4 kge4 + min (a4 + a3) kge3 := by
    have h := s5_b4_dcap_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbrng hc2 hbf0.1 (by clear * - hcf0; omega)
    rw [ha_split.2.1] at h; exact h
  have hsr_pos : 1 ≤ sr := by
    have : 1 ≤ a4 + a3 := by
      have hm : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bf.filter (fun z => decide (3 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hbf0.1]⟩
      have := List.length_pos_of_mem hm; rw [ha_split.2.1] at this; exact this
    clear * - hdcap_eq hover hk_split this; omega
  have hsr_ge2_of_a4 : 1 ≤ a4 → 2 ≤ sr := fun ha4p => by clear * - hdcap_eq hover hk_split ha4p; omega
  have hsum_c_le5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 →
      let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
      let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
      k5 + k4 = kge4 ∧ 3 * k5 + 2 * k4 + k3 = 1 + sr + b₁ := fun hle5 => by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length =
          (L.filter (fun z => decide (4 ≤ z.deg))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          3 * (L.filter (fun z => decide (z.deg = 5))).length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hc : x.deg = 5 ∨ x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hc with h | h | h | h <;> (simp [h]; clear * - h1 h2; omega)
    rcases hpart cf (fun it hit => ⟨hc2 it hit, le_trans (hcdom it hit) hle5⟩) with ⟨h1, h2⟩
    exact ⟨h1, by clear * - h2 hs1 hs2 hcfl; omega⟩
  have ha2_le_dF : (∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) → a2 ≤ s5ItemsDF bf := fun hdir => by
    have h : ∀ (L : List S5Item), (∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1) →
        (∀ z ∈ L, z.deg = 2 → z.ops ≠ []) → (L.filter (fun z => decide (z.deg = 2))).length ≤ s5ItemsDF L := by
      intro L hop1 hd; induction L with
      | nil => simp [s5ItemsDF]
      | cons x r ih =>
        have ihr := ih (fun z hz => hop1 z (by simp [hz])) (fun z hz => hd z (by simp [hz]))
        simp only [List.filter_cons, s5ItemsDF, List.map_cons, List.sum_cons]
        by_cases h2 : x.deg = 2
        · simp only [h2, decide_true, ↓reduceIte, List.length_cons]
          have hne := hd x (by simp) h2
          cases hx : x.ops with | nil => exact absurd hx hne | cons op rest =>
            have h1 := hop1 x (by simp) op (by simp [hx])
            have hdf : 1 ≤ x.dF := by dsimp only [S5Item.dF]; rw [hx]; simp [s5OpsDF, h1]
            dsimp only [s5ItemsDF] at ihr; clear * - hdf ihr; omega
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [s5ItemsDF] at ihr; clear * - ihr; omega
    exact h bf hbf_op1 hdir
  have hstruct_lt : (∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) →
      (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 → kge3 ≤ a4 + a3 → kge3 < a4 + a3 := fun hdir hle5 hle => by
    by_contra hnot
    have heq : kge3 = a4 + a3 := by clear * - hle hnot; omega
    rcases hsum_c_le5 hle5 with ⟨h54, hsumc⟩
    have ha2d := ha2_le_dF hdir
    by_cases hle4 : a4 ≤ kge4
    · clear * - hdcap_eq hover ha_split hc1 hle4 heq; omega
    · clear * - hdcap_eq hover ha_split hk_split h54 hsumc ha2d hub_b hle4 heq; omega
  have hrun_step := s5_b4_clean2_run_step bf cf hM4 hDm1 hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap hDm_le hDc_ge hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hcard_ms := s5_card_ms
  have hcard_ms_c := s5_card_ms_c
  have h2ge3_to_fin : ∀ (L : List S5Item) (hL : L.length = M - 1) (val : ℕ),
      2 ≤ (L.filter (fun z => decide (3 ≤ z.deg ∧ val ≤ z.dF))).length →
      ∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (L[w1.val]'(by clear * - w1 hL; omega)).deg ∧
        3 ≤ (L[w2.val]'(by clear * - w2 hL; omega)).deg ∧
        val ≤ (L[w1.val]'(by clear * - w1 hL; omega)).dF ∧
        val ≤ (L[w2.val]'(by clear * - w2 hL; omega)).dF := fun L hL val h2 => by
    let S : Finset (Fin (M - 1)) := Finset.univ.filter (fun w : Fin (M - 1) =>
      3 ≤ (L[w.val]'(by clear * - w hL; omega)).deg ∧ val ≤ (L[w.val]'(by clear * - w hL; omega)).dF)
    have hcard : (L.filter (fun z => decide (3 ≤ z.deg ∧ val ≤ z.dF))).length = S.card :=
      s5_filter_length_eq_finset_card L hL (fun z => 3 ≤ z.deg ∧ val ≤ z.dF)
    rcases Finset.one_lt_card.mp (show 1 < S.card by clear * - h2 hcard; omega) with ⟨w1, hw1, w2, hw2, hne⟩
    exact ⟨w1, w2, hne, (Finset.mem_filter.mp hw1).2.1, (Finset.mem_filter.mp hw2).2.1,
      (Finset.mem_filter.mp hw1).2.2, (Finset.mem_filter.mp hw2).2.2⟩
  have hkeep_cap : ∀ (jb : ℕ) (hjbM : jb < M) (bn : List S5Item) (hbnl : bn.length = M - 1),
      ((bf[jb]'(by clear * - hjbM hbfl; omega)) ::ₘ (bn : Multiset S5Item)) = (bf : Multiset S5Item) →
      (bf[jb]'(by clear * - hjbM hbfl; omega)).dF < b_hi →
      (∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).deg ∧
        3 ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).deg ∧
        b_hi ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).dF ∧
        b_hi ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).dF) ∨ 2 * b_hi + 1 ≤ b₁ := fun jb hjbM bn hbnl hms_b hlt_bhi => by
    rcases hCap_b with ⟨w1, w2, hne, h31, h32, hd1, hd2⟩ | hb1ok
    · left
      have hcnt2 : 2 ≤ (bf.filter (fun z => decide (3 ≤ z.deg ∧ b_hi ≤ z.dF))).length := by
        let S : Finset (Fin M) := Finset.univ.filter (fun w : Fin M =>
          3 ≤ (bf[w.val]'(by clear * - w hbfl; omega)).deg ∧ b_hi ≤ (bf[w.val]'(by clear * - w hbfl; omega)).dF)
        have hcard : (bf.filter (fun z => decide (3 ≤ z.deg ∧ b_hi ≤ z.dF))).length = S.card :=
          s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg ∧ b_hi ≤ z.dF)
        rw [hcard]
        have hsub : ({w1, w2} : Finset (Fin M)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
      have hms2 := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg ∧ b_hi ≤ z.dF)) hms_b
      have hfalse : decide (3 ≤ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg ∧ b_hi ≤ (bf[jb]'(by clear * - hjbM hbfl; omega)).dF) = false := by
        simp; intro _; clear * - hlt_bhi; omega
      rw [hfalse] at hms2; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hms2
      exact h2ge3_to_fin bn hbnl b_hi (by clear * - hcnt2 hms2; omega)
    · exact Or.inr hb1ok
  have ha34_ge2 : 2 ≤ a4 + a3 := by
    by_contra hlt2
    have h1 : a4 + a3 ≤ 1 := by clear * - hlt2; omega
    have ha4_le1 : a4 ≤ 1 := by clear * - h1; omega
    rcases (show a4 = 0 ∨ a4 = 1 by clear * - ha4_le1; omega) with ha40 | ha41
    · clear * - ha_split ha40 h1 hsr_pos hc1; omega
    · have hsr2 := hsr_ge2_of_a4 (by clear * - ha41; omega)
      clear * - ha_split ha41 h1 hsr2 hc1; omega
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => 3 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg)
  have hSne : S.Nonempty := ⟨⟨0, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbf0.1⟩⟩
  rcases Finset.exists_min_image S (fun i : Fin M => M * (bf[i.val]'(by clear * - i hbfl; omega)).dF + (M - 1 - i.val)) hSne with
    ⟨jbF, hjb_mem, hjb_min⟩
  have hjb3 : 3 ≤ (bf[jbF.val]'(by clear * - jbF hbfl; omega)).deg := (Finset.mem_filter.mp hjb_mem).2
  have hjb_min_dF : ∀ i : Fin M, 3 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg →
      (bf[jbF.val]'(by clear * - jbF hbfl; omega)).dF ≤ (bf[i.val]'(by clear * - i hbfl; omega)).dF := fun i hi => by
    have h1 := hjb_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    by_contra hgt
    have hlt' : (bf[i.val]'(by clear * - i hbfl; omega)).dF + 1 ≤ (bf[jbF.val]'(by clear * - jbF hbfl; omega)).dF := by clear * - hgt; omega
    have hmul := Nat.mul_le_mul_left M hlt'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hiM := i.isLt; have hjM := jbF.isLt
    clear * - h1 hmul hiM hjM; omega
  have hcf_last2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by
    have hne : (cf.filter (fun z => decide (z.deg = 2))) ≠ [] := by intro h; simp [h] at hk2_pos
    rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
    have hz2 : z.deg = 2 := by simpa using (List.mem_filter.mp hz).2
    have hle := hclb z (List.mem_filter.mp hz).1
    have hge := hc2 _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))
    clear * - hz2 hle hge; omega
  have hcf_last_cl : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops = [] := hcf_2cl _ (List.getElem_mem _) hcf_last2
  have hb_keep3 : ∃ kb, ∃ hkbM : kb < M, kb ≠ jbF.val ∧ 3 ≤ (bf[kb]'(by clear * - hkbM hbfl; omega)).deg := by
    have hcard : S.card = a4 + a3 := by
      rw [← ha_split.2.1]; exact (s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg)).symm
    rcases Finset.one_lt_card.mp (show 1 < S.card by clear * - hcard ha34_ge2; omega) with ⟨x1, hx1, x2, hx2, hne⟩
    by_cases h1 : x1.val = jbF.val
    · exact ⟨x2.val, x2.isLt, fun h => hne (Fin.ext (by clear * - h1 h; omega)), (Finset.mem_filter.mp hx2).2⟩
    · exact ⟨x1.val, x1.isLt, h1, (Finset.mem_filter.mp hx1).2⟩
  have hsr_ge : (bf[jbF.val]'(by clear * - jbF hbfl; omega)).deg - 2 ≤ sr := by
    by_cases h4 : (bf[jbF.val]'(by clear * - jbF hbfl; omega)).deg = 4
    · have ha4p : 1 ≤ a4 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega), by simp [h4]⟩)
      have := hsr_ge2_of_a4 ha4p; clear * - h4 this; omega
    · have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega))
      clear * - h4 this hsr_pos; omega
  refine hrun_step jbF.val (M - 1) jbF.isLt (by clear * - hM4; omega) (by clear * - hM4; omega) hcf_last_cl
    (by rw [hcf_last2]; clear * - hjb3; omega)
    (by rw [hcf_last2]; have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega)); clear * - hc0_5 this; omega)
    hsr_ge hb_keep3
    (by rw [hcf_last2]; have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega)); clear * - hc0_5 this; omega) ?_
  intro bn cn hbnl hcnl hbnlex hcnlex hms_b hms_c
  let bj := bf[jbF.val]'(by clear * - jbF hbfl; omega)
  let c0 := cf[0]'(by clear * - hM4 hcfl; omega)
  let op := S5Op.pairC bj.deg (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg bj.ops (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops
  let c0' : S5Item := ⟨c0.deg - (bj.deg - (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg), op :: c0.ops⟩
  have hbn_sub : ∀ it ∈ bn, it ∈ bf := fun it hit =>
    Multiset.mem_coe.mp (hms_b ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit))
  have hbn_ge3_dF : ∀ it ∈ bn, 3 ≤ it.deg → bj.dF ≤ it.dF := fun it hit h3 => by
    rcases List.getElem_of_mem (hbn_sub it hit) with ⟨i, hi, rfl⟩
    exact hjb_min_dF ⟨i, by clear * - hi hbfl; omega⟩ h3
  have hbn0_ge_bj : bj.dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
    have hbn0_3 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
      rcases hb_keep3 with ⟨kb, hkbM, hne, h3⟩
      have hmem_bn : bf[kb]'(by clear * - hkbM hbfl; omega) ∈ bn := by
        have hm := Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := kb) (by clear * - hkbM hbfl; omega))
        rw [← hms_b] at hm
        rcases Multiset.mem_cons.mp hm with heq | hin
        · by_cases hcnt2 : 2 ≤ Multiset.count (bf[kb]'(by clear * - hkbM hbfl; omega)) (bf : Multiset S5Item)
          · have := congrArg (Multiset.count (bf[kb]'(by clear * - hkbM hbfl; omega))) hms_b
            rw [← heq] at this; simp only [Multiset.count_cons_self] at this
            exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - this hcnt2; omega))
          · exfalso
            let T := Finset.univ.filter (fun j : Fin M => bf[j.val]'(by clear * - j hbfl; omega) = bf[kb]'(by clear * - hkbM hbfl; omega))
            have hsub : ({⟨kb, hkbM⟩, jbF} : Finset (Fin M)) ⊆ T := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
            have hcard_T : T.card = Multiset.count (bf[kb]'(by clear * - hkbM hbfl; omega)) (bf : Multiset S5Item) := by
              exact (s5_count_eq_finset_card bf hbfl (bf[kb]'(by clear * - hkbM hbfl; omega))).symm
            have hpair := Finset.card_le_card hsub
            rw [Finset.card_pair (fun h => hne (congrArg Fin.val h)), hcard_T] at hpair
            exact hcnt2 hpair
        · exact Multiset.mem_coe.mp hin
      rcases List.getElem_of_mem hmem_bn with ⟨i, hi, hi_eq⟩
      have hbnpw := s5Lex_to_deg_pw hbnlex
      cases i with
      | zero => rw [hi_eq]; exact h3
      | succ j => have := list_pairwise_ge_getElem hbnpw (i := 0) (j := j + 1) (by omega) hi; rw [hi_eq] at this; clear * - this h3; omega
    exact hbn_ge3_dF _ (List.getElem_mem _) hbn0_3
  have hbf0_le_bn0 : (bf[0]'(by clear * - hM4 hbfl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
    by_cases hjb0 : jbF.val = 0
    · have hbj_eq : bj = bf[0]'(by clear * - hM4 hbfl; omega) := by dsimp only [bj]; congr 1
      rw [← hbj_eq]; exact hbn0_ge_bj
    · have hbf0_in : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bn := by
        have hm := Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega))
        rw [← hms_b] at hm
        rcases Multiset.mem_cons.mp hm with heq | hin
        · have hcnt2 : 2 ≤ Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega)) (bf : Multiset S5Item) := by
            let T := Finset.univ.filter (fun j : Fin M => bf[j.val]'(by clear * - j hbfl; omega) = bf[0]'(by clear * - hM4 hbfl; omega))
            have hsub : ({⟨0, by clear * - hM4; omega⟩, jbF} : Finset (Fin M)) ⊆ T := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
            have hcard_T : T.card = Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega)) (bf : Multiset S5Item) := by
              exact (s5_count_eq_finset_card bf hbfl (bf[0]'(by clear * - hM4 hbfl; omega))).symm
            have hpair := Finset.card_le_card hsub
            rw [Finset.card_pair (fun h => hjb0 (congrArg Fin.val h).symm), hcard_T] at hpair; exact hpair
          have := congrArg (Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega))) hms_b
          rw [← heq] at this; simp only [Multiset.count_cons_self] at this
          exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - this hcnt2; omega))
        · exact Multiset.mem_coe.mp hin
      rcases List.getElem_of_mem hbf0_in with ⟨i, hi, hi_eq⟩
      cases i with
      | zero => rw [hi_eq]
      | succ j =>
        have hlex0 := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hi (by omega)
        have hbn0_le := hb_le4 _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
        have hbn0_ge : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
          rw [← hi_eq]; dsimp only [s5LexItems] at hlex0; clear * - hlex0; omega
        have hdeg_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by
          have := hb_le4 _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
          by_cases h4 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4
          · clear * - h4 this hbn0_ge; omega
          · have hbf0_3 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 3 := by clear * - hbf0 h4; omega
            have hbn0_le3 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 3 := by
              rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k, hk, hkeq⟩
              rw [← hkeq]; cases k with | zero => clear * - hbf0_3; omega | succ m =>
                have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hbf0_3; omega
            clear * - hbf0_3 hbn0_ge hbn0_le3; omega
        rw [hi_eq] at hlex0; dsimp only [s5LexItems] at hlex0; clear * - hlex0 hdeg_eq; omega
  have hb_hi_ex' : max b_hi bj.dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF ∨
      ((∀ it ∈ bn, it.deg = 3 → max b_hi bj.dF ≤ it.dF) ∧ 3 ≤ (bn.filter (fun z => decide (z.deg = 3))).length) := by
    rcases hb_hi_ex with h0 | ⟨h3all, _⟩
    · left; clear * - h0 hbf0_le_bn0 hbn0_ge_bj; omega
    · by_cases hbn0_3 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 3
      · left; have h1 := h3all _ (hbn_sub _ (List.getElem_mem _)) hbn0_3; clear * - h1 hbn0_ge_bj; omega
      · left
        have hbf0_4 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
          have := hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))
          have h4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 := by
            have h1 := hb_le4 _ this
            have h2 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
              have := hbn0_ge_bj; by_contra hlt3
              have := hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))
              rcases hb_keep3 with ⟨kb, hkbM, hne, h3⟩
              have hbnpw := s5Lex_to_deg_pw hbnlex
              have hcard_ge : 1 ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length := by
                have hms := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg)) hms_b
                simp only [hjb3, decide_true, ↓reduceIte, ha_split.2.1] at hms; clear * - hms ha34_ge2; omega
              rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcard_ge) with ⟨w, hw⟩
              rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨k, hk, rfl⟩
              have hw3 : 3 ≤ (bn[k]'hk).deg := by simpa using (List.mem_filter.mp hw).2
              cases k with | zero => exact hlt3 hw3 | succ m =>
                exact hlt3 (le_trans hw3 (list_pairwise_ge_getElem hbnpw (i := 0) (j := m + 1) (by exact Nat.zero_lt_succ _) hk))
            clear * - h1 h2 hbn0_3; omega
          rcases List.getElem_of_mem this with ⟨k, hk, hkeq⟩
          cases k with | zero => rw [hkeq]; exact h4 | succ m =>
            have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hk; rw [hkeq] at this; clear * - this h4 hbf0; omega
        by_cases ha4_ge2 : 2 ≤ a4
        · have h4ok := hb4_hi (Or.inr (Or.inr hc0_5)) ha4_ge2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega)) hbf0_4
          clear * - h4ok hbf0_le_bn0 hbn0_ge_bj; omega
        · have ha4_eq1 : a4 = 1 := by
            have h1 : 1 ≤ a4 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega), by simp [hbf0_4]⟩)
            clear * - h1 ha4_ge2; omega
          have hbj_le_b0 := hjb_min_dF ⟨0, by clear * - hM4; omega⟩ hbf0.1
          have hms4 := hcard_ms bn bf _ (fun z => decide (z.deg = 4)) hms_b
          have hbn4p : 1 ≤ (bn.filter (fun z => decide (z.deg = 4))).length := by
            have h4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 := by
              have h1 := hb_le4 _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
              have hcard_ge : 1 ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length := by
                have hms := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg)) hms_b
                simp only [hjb3, decide_true, ↓reduceIte, ha_split.2.1] at hms; clear * - hms ha34_ge2; omega
              rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcard_ge) with ⟨w, hw⟩
              rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨k, hk, rfl⟩
              have hw3 : 3 ≤ (bn[k]'hk).deg := by simpa using (List.mem_filter.mp hw).2
              have hbnpw := s5Lex_to_deg_pw hbnlex
              have hbn0_3' : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
                cases k with | zero => exact hw3 | succ m => exact le_trans hw3 (list_pairwise_ge_getElem hbnpw (i := 0) (j := m + 1) (by exact Nat.zero_lt_succ _) hk)
              clear * - h1 hbn0_3' hbn0_3; omega
            exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega), by simp [h4]⟩)
          have hbj3 : bj.deg = 3 := by
            have hne4 : bj.deg ≠ 4 := by
              intro h4; dsimp only [bj] at h4; simp only [h4, decide_true, ↓reduceIte] at hms4; dsimp only [a4] at ha4_eq1; clear * - hms4 ha4_eq1 hbn4p; omega
            have hle4 := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega))
            dsimp only [bj] at hne4 ⊢; clear * - hne4 hle4 hjb3; omega
          have hbj_ge := h3all bj (List.getElem_mem _) hbj3
          clear * - hbj_ge hbn0_ge_bj; omega
  have hCap_b' : (∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).deg ∧
        3 ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).deg ∧
        max b_hi bj.dF ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).dF ∧
        max b_hi bj.dF ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).dF) ∨ 2 * max b_hi bj.dF + 1 ≤ b₁ := by
    have hge3_bn : (bn.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 - 1 := by
      have h := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg)) hms_b
      simp only [hjb3, decide_true, ↓reduceIte, ha_split.2.1] at h; clear * - h; omega
    by_cases ha34_ge3 : 3 ≤ a4 + a3
    · by_cases hle : b_hi ≤ bj.dF
      · left; rw [max_eq_right hle]
        have hfeq : (bn.filter (fun z => decide (3 ≤ z.deg ∧ bj.dF ≤ z.dF))).length =
            (bn.filter (fun z => decide (3 ≤ z.deg))).length := by
          congr 1; apply List.filter_congr; intro z hz; simp
          exact fun h3 => hbn_ge3_dF z hz h3
        exact h2ge3_to_fin bn hbnl bj.dF (by rw [hfeq, hge3_bn]; clear * - ha34_ge3; omega)
      · rw [max_eq_left (by clear * - hle; omega)]
        exact hkeep_cap jbF.val jbF.isLt bn hbnl hms_b (by dsimp only [bj] at hle; clear * - hle; omega)
    · right
      exact s5_b4_clean2_br1_cap_eq2 bf hM4 hc1 hbfl hbpw hb2 hbf0 hbf_op1 hCap_b
        (by rcases h_b_struct with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
        hub_b ha_split hsr_pos hsr_ge2_of_a4 jbF hjb_min_dF (by clear * - ha34_ge2 ha34_ge3; omega)
  have hU1_cn : s5ItemsU1 cn = s5ItemsU1 cf := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hms_c
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hcj_u1 : s5ItemU1 (cf[M - 1]'(by clear * - hM4 hcfl; omega)) = 0 := by simp [s5ItemU1, hcf_last_cl]
    have hc0'_u1 : s5ItemU1 c0' = s5ItemU1 c0 := by
      have hop_df : s5OpDF op = 2 + bj.dF := by simp only [op, s5OpDF, S5Item.dF, hcf_last_cl, s5OpsDF]; clear * - ; omega
      simp only [s5ItemU1, c0', List.filter_cons, hop_df, show ¬ (2 + bj.dF = 1) by clear * - ; omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [s5ItemsU1]; dsimp only [c0', c0, op, bj] at hc0'_u1; clear * - h1 hcj_u1 hc0'_u1; omega
  have hDF_bn : s5ItemsDF bn + bj.dF = s5ItemsDF bf := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms_b
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [s5ItemsDF, bj]; clear * - h1; omega
  have hk3O_cn : (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ≤
      k3O + (if bj.deg = 4 then 1 else 0) := by
    have h := hcard_ms_c cn cf _ c0 c0' (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) hms_c
    by_cases h4 : bj.deg = 4
    · simp only [h4, ↓reduceIte]; dsimp only [k3O]; split_ifs at h <;> (clear * - h; omega)
    · have hbj3' : bj.deg = 3 := by
        have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega))
        dsimp only [bj] at h4 ⊢; clear * - h4 this hjb3; omega
      have hc0'ne3 : c0'.deg ≠ 3 := by dsimp only [c0', c0]; rw [hcf_last2, hbj3']; clear * - hc0_5; omega
      simp only [h4, ↓reduceIte, show decide (c0'.deg = 3 ∧ 0 < s5ItemO c0') = false by simp [hc0'ne3], Bool.false_eq_true] at h ⊢
      dsimp only [k3O]; split_ifs at h <;> (clear * - h; omega)
  have hstruct' : (bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
      (∀ it ∈ bn, 3 ≤ it.deg) ∨
      ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
        (((cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 5 ∧
            (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
          ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = [])) := by
    rcases h_b_struct with ha4_le1 | hge3 | ⟨hdir, hle5_or⟩
    · left; have h := hcard_ms bn bf _ (fun z => decide (z.deg = 4)) hms_b
      clear * - h ha4_le1; split_ifs at h <;> omega
    · right; left; exact fun it hit => hge3 it (hbn_sub it hit)
    · right; right
      refine ⟨fun z hz => hdir z (hbn_sub z hz), ?_⟩
      rcases hle5_or with ⟨hle5, hkle⟩ | h3cl
      · left
        have hlt3 := hstruct_lt hdir hle5 (by rw [ha_split.2.1] at hkle; exact hkle)
        have hcn0_le5 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 5 := by
          have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ cf := fun it hit => by
            have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit) (b := c0)) (b := cf[M - 1]'(by clear * - hM4 hcfl; omega))
            rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with rfl | h; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp h)
          rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | h
          · rw [h]; dsimp only [c0', c0]; clear * - hle5; omega
          · exact le_trans (hcdom _ h) hle5
        have hkge3_eq : (cn.filter (fun z => decide (3 ≤ z.deg))).length = kge3 := by
          have h := hcard_ms_c cn cf _ c0 c0' (fun z => decide (3 ≤ z.deg)) hms_c
          have hc0'3 : 3 ≤ c0'.deg := by
            dsimp only [c0', c0, bj]; rw [hcf_last2]
            have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega)); clear * - hc0_5 this; omega
          have hc0_3 : 3 ≤ c0.deg := by dsimp only [c0]; clear * - hc0_5; omega
          simp only [hcf_last2, show ¬ (3 ≤ 2) by omega, decide_false, hc0_3, decide_true, hc0'3, Bool.false_eq_true, ↓reduceIte] at h
          dsimp only [kge3]; clear * - h; omega
        have hbnge3 : (bn.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 - 1 := by
          have h := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg)) hms_b
          simp only [hjb3, decide_true, ↓reduceIte, ha_split.2.1] at h; clear * - h; omega
        exact ⟨hcn0_le5, by clear * - hkge3_eq hbnge3 hlt3; omega⟩
      · right; intro it hit h3 hO0
        have hcn_mem : it = c0' ∨ it ∈ cf := by
          have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit) (b := c0)) (b := cf[M - 1]'(by clear * - hM4 hcfl; omega))
          rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with rfl | h; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp h)
        rcases hcn_mem with rfl | hmem
        · exfalso
          have hop_df : s5OpDF op = 2 + bj.dF := by simp only [op, s5OpDF, S5Item.dF, hcf_last_cl, s5OpsDF]; clear * - ; omega
          have hOpos : 2 ≤ s5ItemO c0' := by
            simp only [s5ItemO, c0', List.filter_cons, hop_df, show 2 ≤ 2 + bj.dF by clear * - ; omega, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; clear * - ; omega
          clear * - hO0 hOpos; omega
        · exact h3cl it hmem h3 hO0
  refine ⟨hb_hi_ex', fun _ hbn4ge2 it hit h4 => ?_, hCap_b', hbf0_le_bn0,
    fun _ => by
      have h := hub_c3 (Or.inr hc0_5); rw [hU1_cn]
      by_cases hbj4 : bj.deg = 4
      · simp only [hbj4, ↓reduceIte] at hk3O_cn; dsimp only [bj] at hbj4; dsimp only [k3O] at hk3O_cn; clear * - h hk3O_cn hbj4 hsr_ge hM4; omega
      · have hbj3' : bj.deg = 3 := by
          have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega))
          dsimp only [bj] at hbj4 ⊢; clear * - hbj4 this hjb3; omega
        simp only [hbj4, ↓reduceIte] at hk3O_cn; dsimp only [bj] at hbj3'; dsimp only [k3O] at hk3O_cn; clear * - h hk3O_cn hbj3' hsr_ge hM4; omega,
    fun _ => by
      have h := hub_bO (Or.inr (Or.inr hc0_5))
      by_cases hbj4 : bj.deg = 4
      · simp only [hbj4, ↓reduceIte] at hk3O_cn; dsimp only [bj] at hbj4 hDF_bn; dsimp only [k3O] at hk3O_cn; clear * - h hk3O_cn hDF_bn hbj4 hsr_ge hM4; omega
      · have hbj3' : bj.deg = 3 := by
          have := hb_le4 _ (List.getElem_mem (l := bf) (n := jbF.val) (by clear * - jbF hbfl; omega))
          dsimp only [bj] at hbj4 ⊢; clear * - hbj4 this hjb3; omega
        simp only [hbj4, ↓reduceIte] at hk3O_cn; dsimp only [bj] at hbj3' hDF_bn; dsimp only [k3O] at hk3O_cn; clear * - h hk3O_cn hDF_bn hbj3' hsr_ge hM4; omega,
    hstruct'⟩
  have ha4_ge2 : 2 ≤ a4 := by
    have h := hcard_ms bn bf _ (fun z => decide (z.deg = 4)) hms_b
    clear * - h hbn4ge2; split_ifs at h <;> omega
  have h1 := hb4_hi (Or.inr (Or.inr hc0_5)) ha4_ge2 it (hbn_sub it hit) h4
  have h2 := hbn_ge3_dF it hit (by clear * - h4; omega)
  dsimp only [bj] at h2; clear * - h1 h2; omega


private lemma s5_b4_clean2_step_br2 {M b₁ c₁ sr Dm b_hi : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ∧ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ≤ 4)
    (hcf0 : 4 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF + 1)
    (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ it.deg + (bf[M - 1]'(s5_idx_last4 hM4 hbfl)).deg)
    (hDm_le : Dm ≤ 2 + b_hi)
    (hDc_ge : Dm = 1 ∨ s5ItemsU1 cf + Dm ≤ s5ItemsDF cf)
    (hb_hi_ex : (b_hi ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF) ∨
      ((∀ it ∈ bf, it.deg = 3 → b_hi ≤ it.dF) ∧ 3 ≤ (bf.filter (fun z => decide (z.deg = 3))).length))
    (hCap_b : (∃ w1 w2 : Fin M, w1 ≠ w2 ∧
        3 ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).deg ∧
        3 ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).deg ∧
        b_hi ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).dF ∧
        b_hi ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).dF) ∨ 2 * b_hi + 1 ≤ b₁)
    (h_b_struct : (bf.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
      (∀ it ∈ bf, 3 ≤ it.deg) ∨
      ((∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) ∧
        (((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ 5 ∧
            (cf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bf.filter (fun z => decide (3 ≤ z.deg))).length) ∨
          ∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → it.ops = [])))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr)
    (hc0_4 : (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg = 4)
    (ha4_lt_k4 : (bf.filter (fun z => decide (z.deg = 4))).length < (cf.filter (fun z => decide (4 ≤ z.deg))).length)
    (hk3_lt_a3 : (cf.filter (fun z => decide (3 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length + (bf.filter (fun z => decide (z.deg = 3))).length) :
    ∃ (bn cn : List S5Item) (sr' Dm' b_hi' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (3 ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ∧ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ≤ 4) ∧
      3 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ z ∈ bn, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF + 1) ∧
      (∀ z ∈ cn, z.deg = 2 → z.ops = []) ∧
      (∀ it ∈ cn, it.ops ≠ [] → (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ it.deg + (bn[M - 2]'(s5_idx_last4_sub1 hM4 hbnl)).deg) ∧
      Dm' ≤ 2 + b_hi' ∧
      (Dm' = 1 ∨ s5ItemsU1 cn + Dm' ≤ s5ItemsDF cn) ∧
      ((b_hi' ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF) ∨
        ((∀ it ∈ bn, it.deg = 3 → b_hi' ≤ it.dF) ∧ 3 ≤ (bn.filter (fun z => decide (z.deg = 3))).length)) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        2 ≤ (bn.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bn, it.deg = 4 → b_hi' ≤ it.dF) ∧
      ((∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
          3 ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).deg ∧
          3 ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).deg ∧
          b_hi' ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).dF ∧
          b_hi' ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).dF) ∨ 2 * b_hi' + 1 ≤ b₁) ∧
      ((bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
        (∀ it ∈ bn, 3 ≤ it.deg) ∨
        ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
          (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ 5 ∧
              (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
            ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = []))) ∧
      (((cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cn ≤ (M - 1) + c₁) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bn ≤ (M - 1) + b₁) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS bf + s5ItemsDS cf ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧ 3 + sr' + s5ItemsU1 cn ≤ (M - 1) + c₁ ∧
      ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧ sr' = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
      0 < s5ItemsDF bn + s5ItemsDF cn := by
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_le4 : ∀ it ∈ bf, it.deg ≤ 4 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact hbf0.2 | succ j =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => ⟨hb2 it hit, hb_le4 it hit⟩
  have hcdom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j =>
      exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by exact Nat.zero_lt_succ _) hi
  have hblb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  have hclb : ∀ it ∈ cf, (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let a3 := (bf.filter (fun z => decide (z.deg = 3))).length
  let a2 := (bf.filter (fun z => decide (z.deg = 2))).length
  let kge4 := (cf.filter (fun z => decide (4 ≤ z.deg))).length
  let kge3 := (cf.filter (fun z => decide (3 ≤ z.deg))).length
  let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
  let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
  have ha_split : a4 + a3 + a2 = M ∧ (bf.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 ∧
      2 * a4 + a3 = 1 + sr + c₁ := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length +
          (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2, h3⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hcases : x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hcases with h | h | h <;> (simp [h]; clear * - h1 h2 h3; omega)
    rcases hpart bf hbrng with ⟨h1, h2, h3⟩
    exact ⟨by clear * - h1 hbfl; omega, h2, by clear * - h3 hs1 hbfl; omega⟩
  have hk_split : kge4 + k3 = kge3 ∧ kge3 + k2 = M ∧ 1 ≤ kge4 := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg) →
        (L.filter (fun z => decide (4 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 3))).length =
          (L.filter (fun z => decide (3 ≤ z.deg))).length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons]
        by_cases h4 : 4 ≤ x.deg
        · simp [h4, show 3 ≤ x.deg by clear * - h4; omega, show ¬ x.deg = 3 by clear * - h4; omega, show ¬ x.deg = 2 by clear * - h4; omega]; clear * - h1 h2; omega
        · by_cases h3 : x.deg = 3
          · simp [h3]; clear * - h1 h2; omega
          · have h2x : x.deg = 2 := by clear * - hx h4 h3; omega
            simp [h2x]; clear * - h1 h2; omega
    rcases hpart cf hc2 with ⟨h1, h2⟩
    have h1k4 : 1 ≤ kge4 := by
      have hm : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cf.filter (fun z => decide (4 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcf0]⟩
      exact List.length_pos_of_mem hm
    exact ⟨h1, by clear * - h2 hcfl; omega, h1k4⟩
  have hdcap_eq : s5DcapAll bf cf + 1 = min a4 kge4 + min (a4 + a3) kge3 := by
    have h := s5_b4_dcap_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbrng hc2 hbf0.1 (by clear * - hcf0; omega)
    rw [ha_split.2.1] at h; exact h
  have hsr_pos : 1 ≤ sr := by
    have : 1 ≤ a4 + a3 := by
      have hm : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bf.filter (fun z => decide (3 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hbf0.1]⟩
      have := List.length_pos_of_mem hm; rw [ha_split.2.1] at this; exact this
    clear * - hdcap_eq hover hk_split this; omega
  have hsum_c_le5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 →
      let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
      let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
      k5 + k4 = kge4 ∧ 3 * k5 + 2 * k4 + k3 = 1 + sr + b₁ := fun hle5 => by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length =
          (L.filter (fun z => decide (4 ≤ z.deg))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          3 * (L.filter (fun z => decide (z.deg = 5))).length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hc : x.deg = 5 ∨ x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hc with h | h | h | h <;> (simp [h]; clear * - h1 h2; omega)
    rcases hpart cf (fun it hit => ⟨hc2 it hit, le_trans (hcdom it hit) hle5⟩) with ⟨h1, h2⟩
    exact ⟨h1, by clear * - h2 hs1 hs2 hcfl; omega⟩
  have hrun_step := s5_b4_clean2_run_step bf cf hM4 hDm1 hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap hDm_le hDc_ge hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hcard_ms := s5_card_ms
  have hcard_ms_c := s5_card_ms_c
  have h2ge3_to_fin : ∀ (L : List S5Item) (hL : L.length = M - 1) (val : ℕ),
      2 ≤ (L.filter (fun z => decide (3 ≤ z.deg ∧ val ≤ z.dF))).length →
      ∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (L[w1.val]'(by clear * - w1 hL; omega)).deg ∧
        3 ≤ (L[w2.val]'(by clear * - w2 hL; omega)).deg ∧
        val ≤ (L[w1.val]'(by clear * - w1 hL; omega)).dF ∧
        val ≤ (L[w2.val]'(by clear * - w2 hL; omega)).dF := fun L hL val h2 => by
    let S : Finset (Fin (M - 1)) := Finset.univ.filter (fun w : Fin (M - 1) =>
      3 ≤ (L[w.val]'(by clear * - w hL; omega)).deg ∧ val ≤ (L[w.val]'(by clear * - w hL; omega)).dF)
    have hcard : (L.filter (fun z => decide (3 ≤ z.deg ∧ val ≤ z.dF))).length = S.card :=
      s5_filter_length_eq_finset_card L hL (fun z => 3 ≤ z.deg ∧ val ≤ z.dF)
    rcases Finset.one_lt_card.mp (show 1 < S.card by clear * - h2 hcard; omega) with ⟨w1, hw1, w2, hw2, hne⟩
    exact ⟨w1, w2, hne, (Finset.mem_filter.mp hw1).2.1, (Finset.mem_filter.mp hw2).2.1,
      (Finset.mem_filter.mp hw1).2.2, (Finset.mem_filter.mp hw2).2.2⟩
  have hkeep_cap : ∀ (jb : ℕ) (hjbM : jb < M) (bn : List S5Item) (hbnl : bn.length = M - 1),
      ((bf[jb]'(by clear * - hjbM hbfl; omega)) ::ₘ (bn : Multiset S5Item)) = (bf : Multiset S5Item) →
      (bf[jb]'(by clear * - hjbM hbfl; omega)).dF < b_hi →
      (∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).deg ∧
        3 ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).deg ∧
        b_hi ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).dF ∧
        b_hi ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).dF) ∨ 2 * b_hi + 1 ≤ b₁ := fun jb hjbM bn hbnl hms_b hlt_bhi => by
    rcases hCap_b with ⟨w1, w2, hne, h31, h32, hd1, hd2⟩ | hb1ok
    · left
      have hcnt2 : 2 ≤ (bf.filter (fun z => decide (3 ≤ z.deg ∧ b_hi ≤ z.dF))).length := by
        let S : Finset (Fin M) := Finset.univ.filter (fun w : Fin M =>
          3 ≤ (bf[w.val]'(by clear * - w hbfl; omega)).deg ∧ b_hi ≤ (bf[w.val]'(by clear * - w hbfl; omega)).dF)
        have hcard : (bf.filter (fun z => decide (3 ≤ z.deg ∧ b_hi ≤ z.dF))).length = S.card :=
          s5_filter_length_eq_finset_card bf hbfl (fun z => 3 ≤ z.deg ∧ b_hi ≤ z.dF)
        rw [hcard]
        have hsub : ({w1, w2} : Finset (Fin M)) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
      have hms2 := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg ∧ b_hi ≤ z.dF)) hms_b
      have hfalse : decide (3 ≤ (bf[jb]'(by clear * - hjbM hbfl; omega)).deg ∧ b_hi ≤ (bf[jb]'(by clear * - hjbM hbfl; omega)).dF) = false := by
        simp; intro _; clear * - hlt_bhi; omega
      rw [hfalse] at hms2; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hms2
      exact h2ge3_to_fin bn hbnl b_hi (by clear * - hcnt2 hms2; omega)
    · exact Or.inr hb1ok
  rcases hsum_c_le5 (by clear * - hc0_4; omega) with ⟨h54, hsumc⟩
  have hk5z : (cf.filter (fun z => decide (z.deg = 5))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp
    have := hcdom z hz; clear * - this hc0_4; omega
  have hk4_ge : a4 + 2 ≤ kge4 := by
    clear * - hdcap_eq hover ha4_lt_k4 hk3_lt_a3 h54 hk5z hsumc hk_split hb1; omega
  have ha3_ge4 : 4 + k3 ≤ a3 := by
    clear * - hdcap_eq hover ha4_lt_k4 hk3_lt_a3 hk4_ge ha_split hk_split hc1; omega
  have hk2_pos : 1 ≤ k2 := by clear * - hk_split ha_split hk3_lt_a3; omega
  have hcf_last2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by
    have hne : (cf.filter (fun z => decide (z.deg = 2))) ≠ [] := by intro h; simp [k2, h] at hk2_pos
    rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
    have hz2 : z.deg = 2 := by simpa using (List.mem_filter.mp hz).2
    have hle := hclb z (List.mem_filter.mp hz).1
    have hge := hc2 _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))
    clear * - hz2 hle hge; omega
  have hcf_last_cl : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops = [] := hcf_2cl _ (List.getElem_mem _) hcf_last2
  let S3 : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => (bf[i.val]'(by clear * - i hbfl; omega)).deg = 3)
  have hS3_card : S3.card = a3 := by
    exact (s5_filter_length_eq_finset_card bf hbfl (fun z => z.deg = 3)).symm
  have hS3_ne : S3.Nonempty := Finset.card_pos.mp (by clear * - hS3_card ha3_ge4; omega)
  rcases Finset.exists_min_image S3 (fun i : Fin M => M * (bf[i.val]'(by clear * - i hbfl; omega)).dF + (M - 1 - i.val)) hS3_ne with
    ⟨jbF, hjb_mem, hjb_min⟩
  have hjb3 : (bf[jbF.val]'(by clear * - jbF hbfl; omega)).deg = 3 := (Finset.mem_filter.mp hjb_mem).2
  have hjb_min_dF : ∀ i : Fin M, (bf[i.val]'(by clear * - i hbfl; omega)).deg = 3 →
      (bf[jbF.val]'(by clear * - jbF hbfl; omega)).dF ≤ (bf[i.val]'(by clear * - i hbfl; omega)).dF := fun i hi => by
    have h1 := hjb_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    by_contra hgt
    have hlt' : (bf[i.val]'(by clear * - i hbfl; omega)).dF + 1 ≤ (bf[jbF.val]'(by clear * - jbF hbfl; omega)).dF := by clear * - hgt; omega
    have hmul := Nat.mul_le_mul_left M hlt'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    have hiM := i.isLt; have hjM := jbF.isLt; clear * - h1 hmul hiM hjM; omega
  have hb_keep3 : ∃ kb, ∃ hkbM : kb < M, kb ≠ jbF.val ∧ 3 ≤ (bf[kb]'(by clear * - hkbM hbfl; omega)).deg := by
    rcases Finset.one_lt_card.mp (show 1 < S3.card by clear * - hS3_card ha3_ge4; omega) with ⟨x1, hx1, x2, hx2, hne⟩
    by_cases h1 : x1.val = jbF.val
    · exact ⟨x2.val, x2.isLt, fun h => hne (Fin.ext (by clear * - h1 h; omega)), by have := (Finset.mem_filter.mp hx2).2; omega⟩
    · exact ⟨x1.val, x1.isLt, h1, by have h3 := (Finset.mem_filter.mp hx1).2; clear * - h3; omega⟩
  refine hrun_step jbF.val (M - 1) jbF.isLt (by clear * - hM4; omega) (by clear * - hM4; omega) hcf_last_cl
    (by rw [hcf_last2, hjb3]; omega) (by rw [hcf_last2, hjb3, hc0_4]; omega) (by rw [hjb3]; clear * - hsr_pos; omega)
    hb_keep3 (by rw [hcf_last2, hjb3, hc0_4]) ?_
  intro bn cn hbnl hcnl hbnlex hcnlex hms_b hms_c
  let bj := bf[jbF.val]'(by clear * - jbF hbfl; omega)
  let c0 := cf[0]'(by clear * - hM4 hcfl; omega)
  let op := S5Op.pairC bj.deg (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg bj.ops (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops
  let c0' : S5Item := ⟨c0.deg - (bj.deg - (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg), op :: c0.ops⟩
  have hbn_sub : ∀ it ∈ bn, it ∈ bf := fun it hit =>
    Multiset.mem_coe.mp (hms_b ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit))
  have ha4_bn : (bn.filter (fun z => decide (z.deg = 4))).length = a4 := by
    have h := hcard_ms bn bf _ (fun z => decide (z.deg = 4)) hms_b
    simp [hjb3] at h; exact h
  have ha3_bn : (bn.filter (fun z => decide (z.deg = 3))).length = a3 - 1 := by
    have h := hcard_ms bn bf _ (fun z => decide (z.deg = 3)) hms_b
    simp [hjb3] at h; clear * - h; omega
  have hk4_cn : (cn.filter (fun z => decide (4 ≤ z.deg))).length = kge4 - 1 := by
    have h := hcard_ms_c cn cf _ c0 c0' (fun z => decide (4 ≤ z.deg)) hms_c
    have hc0'3 : c0'.deg = 3 := by dsimp only [c0', c0, bj]; rw [hc0_4, hjb3, hcf_last2]
    have hc0_4' : c0.deg = 4 := hc0_4
    simp only [hcf_last2, hc0_4', hc0'3, show ¬ (4 ≤ 2) by omega, show 4 ≤ 4 by omega, show ¬ (4 ≤ 3) by omega,
      decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    dsimp only [kge4]; clear * - h; omega
  have hcn0_eq4 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 4 := by
    have hk4p : 1 ≤ (cn.filter (fun z => decide (4 ≤ z.deg))).length := by clear * - hk4_cn hk4_ge; omega
    rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hk4p) with ⟨w, hw⟩
    have hw4 : 4 ≤ w.deg := by simpa using (List.mem_filter.mp hw).2
    rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨i, hi, rfl⟩
    have hcnpw := s5Lex_to_deg_pw hcnlex
    have hge4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
      cases i with | zero => exact hw4 | succ j => exact le_trans hw4 (list_pairwise_ge_getElem hcnpw (i := 0) (j := j + 1) (by exact Nat.zero_lt_succ _) hi)
    have hle4 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 4 := by
      have hcn_mem : (cn[0]'(by clear * - hM4 hcnl; omega)) = c0' ∨ (cn[0]'(by clear * - hM4 hcnl; omega)) ∈ cf := by
        have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))) (b := c0)) (b := cf[M - 1]'(by clear * - hM4 hcfl; omega))
        rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with h | h; exact Or.inl h; exact Or.inr (Multiset.mem_coe.mp h)
      rcases hcn_mem with h | h
      · rw [h]; dsimp only [c0']; rw [hc0_4, hjb3, hcf_last2]; clear * - ; omega
      · have := hcdom _ h; clear * - this hc0_4; omega
    clear * - hge4 hle4; omega
  have hnot_pre : ¬ ((cn[0]'(by clear * - hM4 hcnl; omega)).deg = 3 ∨
      (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
      5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg) := by
    clear * - hcn0_eq4 hk4_cn ha4_bn hk4_ge; omega
  have hbn3_dF : ∀ it ∈ bn, it.deg = 3 → bj.dF ≤ it.dF := fun it hit h3 => by
    rcases List.getElem_of_mem (hbn_sub it hit) with ⟨i, hi, rfl⟩
    exact hjb_min_dF ⟨i, by clear * - hi hbfl; omega⟩ h3
  have hbf0_le_bn0 : (bf[0]'(by clear * - hM4 hbfl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
    by_cases hjb0 : jbF.val = 0
    · have hbj_eq : bj = bf[0]'(by clear * - hM4 hbfl; omega) := by dsimp only [bj]; congr 1
      have hbn0_3 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 3 := by
        have h1 := hb_le4 _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
        have hbf0_3 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 3 := by rw [← hbj_eq]; exact hjb3
        have ha4z : a4 = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp
          rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
          cases k with | zero => omega | succ m => have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hbf0_3; omega
        have hbn4z : (bn.filter (fun z => decide (z.deg = 4))).length = 0 := by rw [ha4_bn, ha4z]
        have hne4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≠ 4 := fun h4 => by
          have : 0 < (bn.filter (fun z => decide (z.deg = 4))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega), decide_eq_true h4⟩)
          clear * - this hbn4z; omega
        have hge3 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
          rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by clear * - ha3_bn ha3_ge4; omega : 0 < (bn.filter (fun z => decide (z.deg = 3))).length)) with ⟨w, hw⟩
          have hw3 : w.deg = 3 := by simpa using (List.mem_filter.mp hw).2
          rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨k, hk, rfl⟩
          have hbnpw := s5Lex_to_deg_pw hbnlex
          cases k with | zero => omega | succ m => have := list_pairwise_ge_getElem hbnpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hw3; omega
        clear * - h1 hne4 hge3; omega
      rw [← hbj_eq]; exact hbn3_dF _ (List.getElem_mem _) hbn0_3
    · have hbf0_in : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bn := by
        have hm := Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega))
        rw [← hms_b] at hm
        rcases Multiset.mem_cons.mp hm with heq | hin
        · have hcnt2 : 2 ≤ Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega)) (bf : Multiset S5Item) := by
            let T := Finset.univ.filter (fun j : Fin M => bf[j.val]'(by clear * - j hbfl; omega) = bf[0]'(by clear * - hM4 hbfl; omega))
            have hsub : ({⟨0, by clear * - hM4; omega⟩, jbF} : Finset (Fin M)) ⊆ T := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
            have hcard_T : T.card = Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega)) (bf : Multiset S5Item) := by
              exact (s5_count_eq_finset_card bf hbfl (bf[0]'(by clear * - hM4 hbfl; omega))).symm
            have hpair := Finset.card_le_card hsub
            rw [Finset.card_pair (fun h => hjb0 (congrArg Fin.val h).symm), hcard_T] at hpair; exact hpair
          have := congrArg (Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega))) hms_b
          rw [← heq] at this; simp only [Multiset.count_cons_self] at this
          exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - this hcnt2; omega))
        · exact Multiset.mem_coe.mp hin
      rcases List.getElem_of_mem hbf0_in with ⟨i, hi, hi_eq⟩
      cases i with
      | zero => rw [hi_eq]
      | succ j =>
        have hlex0 := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hi (by omega)
        have hbn0_le : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by
          rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k, hk, hkeq⟩
          rw [← hkeq]; cases k with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by exact Nat.zero_lt_succ _) hk
        rw [hi_eq] at hlex0; dsimp only [s5LexItems] at hlex0; clear * - hlex0 hbn0_le; omega
  have hb_hi_ex' : max b_hi bj.dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF ∨
      ((∀ it ∈ bn, it.deg = 3 → max b_hi bj.dF ≤ it.dF) ∧ 3 ≤ (bn.filter (fun z => decide (z.deg = 3))).length) := by
    rcases hb_hi_ex with h0 | ⟨h3all, _⟩
    · by_cases hle : bj.dF ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF
      · left; clear * - h0 hle hbf0_le_bn0; omega
      · right; refine ⟨fun it hit h3 => ?_, by clear * - ha3_bn ha3_ge4; omega⟩
        have := hbn3_dF it hit h3; clear * - this h0 hle; omega
    · right; refine ⟨fun it hit h3 => ?_, by clear * - ha3_bn ha3_ge4; omega⟩
      have h1 := h3all it (hbn_sub it hit) h3; have h2 := hbn3_dF it hit h3; clear * - h1 h2; omega
  have hCap_b' : (∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).deg ∧
        3 ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).deg ∧
        max b_hi bj.dF ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).dF ∧
        max b_hi bj.dF ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).dF) ∨ 2 * max b_hi bj.dF + 1 ≤ b₁ := by
    by_cases hle : b_hi ≤ bj.dF
    · left; rw [max_eq_right hle]
      have hge3 : 3 ≤ (bn.filter (fun z => decide (3 ≤ z.deg ∧ bj.dF ≤ z.dF))).length := by
        have hle_f : (bn.filter (fun z => decide (z.deg = 3))).length ≤
            (bn.filter (fun z => decide (3 ≤ z.deg ∧ bj.dF ≤ z.dF))).length := by
          have hsub_len : ∀ (L : List S5Item) (P Q : S5Item → Bool), (∀ x ∈ L, P x = true → Q x = true) →
              (L.filter P).length ≤ (L.filter Q).length := by
            intro L P Q hPQ; induction L with | nil => simp | cons a r ih =>
              have ihr := ih (fun x hx => hPQ x (by simp [hx]))
              simp only [List.filter_cons]
              cases hPa : P a
              · cases hQa : Q a <;> simp <;> (clear * - ihr; omega)
              · rw [hPQ a (by simp) hPa]; simp; clear * - ihr; omega
          exact hsub_len bn _ _ (fun x hx h3 => by
            have hx3 : x.deg = 3 := by simpa using h3
            simp [hx3, hbn3_dF x hx hx3])
        clear * - hle_f ha3_bn ha3_ge4; omega
      exact h2ge3_to_fin bn hbnl bj.dF (by clear * - hge3; omega)
    · rw [max_eq_left (by clear * - hle; omega)]
      exact hkeep_cap jbF.val jbF.isLt bn hbnl hms_b (by dsimp only [bj] at hle; clear * - hle; omega)
  have hstruct' : (bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
      (∀ it ∈ bn, 3 ≤ it.deg) ∨
      ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
        (((cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 5 ∧
            (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
          ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = [])) := by
    rcases h_b_struct with ha4_le1 | hge3 | ⟨hdir, hle5_or⟩
    · left; clear * - ha4_bn ha4_le1; omega
    · right; left; exact fun it hit => hge3 it (hbn_sub it hit)
    · right; right; refine ⟨fun z hz => hdir z (hbn_sub z hz), ?_⟩
      rcases hle5_or with ⟨_, _⟩ | h3cl
      · left
        have hkge3_eq : (cn.filter (fun z => decide (3 ≤ z.deg))).length = kge3 := by
          have h := hcard_ms_c cn cf _ c0 c0' (fun z => decide (3 ≤ z.deg)) hms_c
          have hc0'3 : c0'.deg = 3 := by dsimp only [c0', c0, bj]; rw [hc0_4, hjb3, hcf_last2]
          have hc0_4' : c0.deg = 4 := hc0_4
          simp only [hcf_last2, hc0_4', hc0'3, show ¬ (3 ≤ 2) by omega, show 3 ≤ 4 by omega, show 3 ≤ 3 by omega,
            decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at h
          dsimp only [kge3]; clear * - h; omega
        have hbnge3 : (bn.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 - 1 := by
          have h := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg)) hms_b
          simp only [hjb3, show 3 ≤ 3 by omega, decide_true, ↓reduceIte, ha_split.2.1] at h; clear * - h; omega
        exact ⟨by clear * - hcn0_eq4; omega, by clear * - hkge3_eq hbnge3 hk3_lt_a3; omega⟩
      · right; intro it hit h3 hO0
        have hcn_mem : it = c0' ∨ it ∈ cf := by
          have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit) (b := c0)) (b := cf[M - 1]'(by clear * - hM4 hcfl; omega))
          rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with rfl | h; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp h)
        rcases hcn_mem with rfl | hmem
        · exfalso
          have hop_df : s5OpDF op = 2 + bj.dF := by simp only [op, s5OpDF, S5Item.dF, hcf_last_cl, s5OpsDF]; clear * - ; omega
          have hOpos : 2 ≤ s5ItemO c0' := by
            simp only [s5ItemO, c0', List.filter_cons, hop_df, show 2 ≤ 2 + bj.dF by clear * - ; omega, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; clear * - ; omega
          clear * - hO0 hOpos; omega
        · exact h3cl it hmem h3 hO0
  exact ⟨hb_hi_ex', fun h => absurd h hnot_pre, hCap_b', hbf0_le_bn0,
    fun h => absurd (Or.inr h) hnot_pre, fun h => absurd h hnot_pre, hstruct'⟩


private lemma s5_b4_clean2_step {M b₁ c₁ sr Dm b_hi : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm1 : 1 ≤ Dm)
    (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ∧ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).deg ≤ 4)
    (hcf0 : 4 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF + 1)
    (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ it.deg + (bf[M - 1]'(s5_idx_last4 hM4 hbfl)).deg)
    (hDm_le : Dm ≤ 2 + b_hi)
    (hDc_ge : Dm = 1 ∨ s5ItemsU1 cf + Dm ≤ s5ItemsDF cf)
    (hb_hi_ex : (b_hi ≤ (bf[0]'(s5_idx0_lt4 hM4 hbfl)).dF) ∨
      ((∀ it ∈ bf, it.deg = 3 → b_hi ≤ it.dF) ∧ 3 ≤ (bf.filter (fun z => decide (z.deg = 3))).length))
    (hb4_hi : ((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg = 3 ∨
        (cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
        5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg) →
      2 ≤ (bf.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bf, it.deg = 4 → b_hi ≤ it.dF)
    (hCap_b : (∃ w1 w2 : Fin M, w1 ≠ w2 ∧
        3 ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).deg ∧
        3 ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).deg ∧
        b_hi ≤ (bf[w1.val]'(s5_fin_lt_len w1 hbfl)).dF ∧
        b_hi ≤ (bf[w2.val]'(s5_fin_lt_len w2 hbfl)).dF) ∨ 2 * b_hi + 1 ≤ b₁)
    (h_b_struct : (bf.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
      (∀ it ∈ bf, 3 ≤ it.deg) ∨
      ((∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) ∧
        (((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg ≤ 5 ∧
            (cf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bf.filter (fun z => decide (3 ≤ z.deg))).length) ∨
          ∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → it.ops = [])))
    (hub_c3 : ((cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
        5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg) →
      3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁)
    (hub_bO : ((cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg = 3 ∨
        (cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
        5 ≤ (cf[0]'(s5_idx0_lt4 hM4 hcfl)).deg) →
      3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bf ≤ M + b₁)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr) :
    ∃ (bn cn : List S5Item) (sr' Dm' b_hi' : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm' ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (3 ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ∧ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).deg ≤ 4) ∧
      3 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
      (∀ z ∈ bn, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF + 1) ∧
      (∀ z ∈ cn, z.deg = 2 → z.ops = []) ∧
      (∀ it ∈ cn, it.ops ≠ [] → (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ it.deg + (bn[M - 2]'(s5_idx_last4_sub1 hM4 hbnl)).deg) ∧
      Dm' ≤ 2 + b_hi' ∧
      (Dm' = 1 ∨ s5ItemsU1 cn + Dm' ≤ s5ItemsDF cn) ∧
      ((b_hi' ≤ (bn[0]'(s5_idx0_lt4_sub1 hM4 hbnl)).dF) ∨
        ((∀ it ∈ bn, it.deg = 3 → b_hi' ≤ it.dF) ∧ 3 ≤ (bn.filter (fun z => decide (z.deg = 3))).length)) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        2 ≤ (bn.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bn, it.deg = 4 → b_hi' ≤ it.dF) ∧
      ((∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
          3 ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).deg ∧
          3 ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).deg ∧
          b_hi' ≤ (bn[w1.val]'(s5_fin_lt_len w1 hbnl)).dF ∧
          b_hi' ≤ (bn[w2.val]'(s5_fin_lt_len w2 hbnl)).dF) ∨ 2 * b_hi' + 1 ≤ b₁) ∧
      ((bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
        (∀ it ∈ bn, 3 ≤ it.deg) ∨
        ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
          (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg ≤ 5 ∧
              (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
            ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = []))) ∧
      (((cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cn ≤ (M - 1) + c₁) ∧
      (((cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg = 3 ∨
          (cn.filter (fun z => decide (4 ≤ z.deg))).length < (bn.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cn[0]'(s5_idx0_lt4_sub1 hM4 hcnl)).deg) →
        3 + sr' + (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bn ≤ (M - 1) + b₁) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + sr' + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
      sr' + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS bf + s5ItemsDS cf ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
      sr' + 3 ≤ (M - 1) + c₁ ∧ sr' + 3 ≤ (M - 1) + b₁ ∧
      3 + sr' + s5ItemsDF bn ≤ (M - 1) + b₁ ∧ 3 + sr' + s5ItemsU1 cn ≤ (M - 1) + c₁ ∧
      ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧ sr' = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
      0 < s5ItemsDF bn + s5ItemsDF cn := by
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_le4 : ∀ it ∈ bf, it.deg ≤ 4 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact hbf0.2 | succ j =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => ⟨hb2 it hit, hb_le4 it hit⟩
  have hcdom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j =>
      exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by exact Nat.zero_lt_succ _) hi
  have hblb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let a3 := (bf.filter (fun z => decide (z.deg = 3))).length
  let a2 := (bf.filter (fun z => decide (z.deg = 2))).length
  let kge4 := (cf.filter (fun z => decide (4 ≤ z.deg))).length
  let kge3 := (cf.filter (fun z => decide (3 ≤ z.deg))).length
  let k3 := (cf.filter (fun z => decide (z.deg = 3))).length
  let k2 := (cf.filter (fun z => decide (z.deg = 2))).length
  let k3O := (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length
  have ha_split : a4 + a3 + a2 = M ∧ (bf.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 ∧
      2 * a4 + a3 = 1 + sr + c₁ := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length +
          (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2, h3⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hcases : x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hcases with h | h | h <;> (simp [h]; clear * - h1 h2 h3; omega)
    rcases hpart bf hbrng with ⟨h1, h2, h3⟩
    exact ⟨by clear * - h1 hbfl; omega, h2, by clear * - h3 hs1 hbfl; omega⟩
  have hk_split : kge4 + k3 = kge3 ∧ kge3 + k2 = M ∧ 1 ≤ kge4 := by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg) →
        (L.filter (fun z => decide (4 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 3))).length =
          (L.filter (fun z => decide (3 ≤ z.deg))).length ∧
        (L.filter (fun z => decide (3 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons]
        by_cases h4 : 4 ≤ x.deg
        · simp [h4, show 3 ≤ x.deg by clear * - h4; omega, show ¬ x.deg = 3 by clear * - h4; omega, show ¬ x.deg = 2 by clear * - h4; omega]; clear * - h1 h2; omega
        · by_cases h3 : x.deg = 3
          · simp [h3]; clear * - h1 h2; omega
          · have h2x : x.deg = 2 := by clear * - hx h4 h3; omega
            simp [h2x]; clear * - h1 h2; omega
    rcases hpart cf hc2 with ⟨h1, h2⟩
    have h1k4 : 1 ≤ kge4 := by
      have hm : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cf.filter (fun z => decide (4 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcf0]⟩
      exact List.length_pos_of_mem hm
    exact ⟨h1, by clear * - h2 hcfl; omega, h1k4⟩
  have hdcap_eq : s5DcapAll bf cf + 1 = min a4 kge4 + min (a4 + a3) kge3 := by
    have h := s5_b4_dcap_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbrng hc2 hbf0.1 (by clear * - hcf0; omega)
    rw [ha_split.2.1] at h; exact h
  have hsr_ge2_of_a4 : 1 ≤ a4 → 2 ≤ sr := fun ha4p => by clear * - hdcap_eq hover hk_split ha4p; omega
  have hsum_c_le5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 →
      let k5 := (cf.filter (fun z => decide (z.deg = 5))).length
      let k4 := (cf.filter (fun z => decide (z.deg = 4))).length
      k5 + k4 = kge4 ∧ 3 * k5 + 2 * k4 + k3 = 1 + sr + b₁ := fun hle5 => by
    have hpart : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length =
          (L.filter (fun z => decide (4 ≤ z.deg))).length ∧
        (L.map S5Item.deg).sum = 2 * L.length +
          3 * (L.filter (fun z => decide (z.deg = 5))).length +
          2 * (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length := by
      intro L hL; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2⟩
        simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
        have hc : x.deg = 5 ∨ x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 := by clear * - hx; omega
        rcases hc with h | h | h | h <;> (simp [h]; clear * - h1 h2; omega)
    rcases hpart cf (fun it hit => ⟨hc2 it hit, le_trans (hcdom it hit) hle5⟩) with ⟨h1, h2⟩
    exact ⟨h1, by clear * - h2 hs1 hs2 hcfl; omega⟩
  have ha2_le_dF : (∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) → a2 ≤ s5ItemsDF bf := fun hdir => by
    have h : ∀ (L : List S5Item), (∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1) →
        (∀ z ∈ L, z.deg = 2 → z.ops ≠ []) → (L.filter (fun z => decide (z.deg = 2))).length ≤ s5ItemsDF L := by
      intro L hop1 hd; induction L with
      | nil => simp [s5ItemsDF]
      | cons x r ih =>
        have ihr := ih (fun z hz => hop1 z (by simp [hz])) (fun z hz => hd z (by simp [hz]))
        simp only [List.filter_cons, s5ItemsDF, List.map_cons, List.sum_cons]
        by_cases h2 : x.deg = 2
        · simp only [h2, decide_true, ↓reduceIte, List.length_cons]
          have hne := hd x (by simp) h2
          cases hx : x.ops with | nil => exact absurd hx hne | cons op rest =>
            have h1 := hop1 x (by simp) op (by simp [hx])
            have hdf : 1 ≤ x.dF := by dsimp only [S5Item.dF]; rw [hx]; simp [s5OpsDF, h1]
            dsimp only [s5ItemsDF] at ihr; clear * - hdf ihr; omega
        · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]; dsimp only [s5ItemsDF] at ihr; clear * - ihr; omega
    exact h bf hbf_op1 hdir
  have hrun_step := s5_b4_clean2_run_step bf cf hM4 hDm1 hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap hDm_le hDc_ge hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hcard_ms := s5_card_ms
  have hcard_ms_c := s5_card_ms_c
  have h2ge3_to_fin : ∀ (L : List S5Item) (hL : L.length = M - 1) (val : ℕ),
      2 ≤ (L.filter (fun z => decide (3 ≤ z.deg ∧ val ≤ z.dF))).length →
      ∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
        3 ≤ (L[w1.val]'(by clear * - w1 hL; omega)).deg ∧
        3 ≤ (L[w2.val]'(by clear * - w2 hL; omega)).deg ∧
        val ≤ (L[w1.val]'(by clear * - w1 hL; omega)).dF ∧
        val ≤ (L[w2.val]'(by clear * - w2 hL; omega)).dF := fun L hL val h2 => by
    let S : Finset (Fin (M - 1)) := Finset.univ.filter (fun w : Fin (M - 1) =>
      3 ≤ (L[w.val]'(by clear * - w hL; omega)).deg ∧ val ≤ (L[w.val]'(by clear * - w hL; omega)).dF)
    have hcard : (L.filter (fun z => decide (3 ≤ z.deg ∧ val ≤ z.dF))).length = S.card :=
      s5_filter_length_eq_finset_card L hL (fun z => 3 ≤ z.deg ∧ val ≤ z.dF)
    rcases Finset.one_lt_card.mp (show 1 < S.card by clear * - h2 hcard; omega) with ⟨w1, hw1, w2, hw2, hne⟩
    exact ⟨w1, w2, hne, (Finset.mem_filter.mp hw1).2.1, (Finset.mem_filter.mp hw2).2.1,
      (Finset.mem_filter.mp hw1).2.2, (Finset.mem_filter.mp hw2).2.2⟩
  by_cases hbr1 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg ∧ 1 ≤ k2
  · exact s5_b4_clean2_step_br1 bf cf hM4 hc1 hDm1 hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap hDm_le hDc_ge hb_hi_ex hb4_hi hCap_b h_b_struct hub_c3 hub_bO hs1 hs2 hsrc hsrb hub_b hub_c hover hbr1.1 hbr1.2
  · by_cases hbr2 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 ∧ a4 < kge4 ∧ kge3 < a4 + a3
    · exact s5_b4_clean2_step_br2 bf cf hM4 hb1 hc1 hDm1 hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap hDm_le hDc_ge hb_hi_ex hCap_b h_b_struct hs1 hs2 hsrc hsrb hub_b hub_c hover hbr2.1 hbr2.2.1 hbr2.2.2
    · have hk4_lt_a4 : kge4 < a4 ∧ 3 ≤ a4 ∧ (k2 = 0 ∨ ((cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 ∧ a4 + a3 < kge3)) := by
        by_cases hc5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg
        · have hk2z : k2 = 0 := by clear * - hbr1 hc5; omega
          have hkge3M : kge3 = M := by clear * - hk_split hk2z; omega
          have hlt : kge4 + c₁ < a4 := by clear * - hdcap_eq hover ha_split hkge3M; omega
          exact ⟨by clear * - hlt hc1; omega, by clear * - hlt hk_split hc1; omega, Or.inl hk2z⟩
        · have hc0_4 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 := by clear * - hcf0 hc5; omega
          rcases hsum_c_le5 (by clear * - hc0_4; omega) with ⟨h54, hsumc⟩
          have hk5z : (cf.filter (fun z => decide (z.deg = 5))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp
            have := hcdom z hz; clear * - this hc0_4; omega
          have hlt : kge4 + c₁ < a4 ∧ a4 + a3 < kge3 := by
            clear * - hdcap_eq hover ha_split hk_split h54 hk5z hsumc hb1 hc1 hbr2 hc0_4; omega
          exact ⟨by clear * - hlt hc1; omega, by clear * - hlt hk_split hc1; omega, Or.inr ⟨hc0_4, hlt.2⟩⟩
      rcases hk4_lt_a4 with ⟨hk4_lt, ha4_ge3, hbr3_or⟩
      have hsr_ge2 : 2 ≤ sr := hsr_ge2_of_a4 (by clear * - ha4_ge3; omega)
      have ha4_ltM : a4 - 1 < M := by clear * - ha_split ha4_ge3; omega
      have hjb4 : (bf[a4 - 1]'(by clear * - ha4_ltM hbfl; omega)).deg = 4 := by
        have hpref : ∀ i (hi : i < M), i < a4 → (bf[i]'(by clear * - hi hbfl; omega)).deg = 4 := fun i hi hilt => by
          by_contra hne4
          have hlt4 : (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ 3 := by
            have := hb_le4 _ (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl; omega)); clear * - this hne4; omega
          have hle_i : a4 ≤ i := by
            dsimp only [a4]; rw [s5_filter_length_eq_finset_card bf hbfl (fun z => z.deg = 4)]
            have hsub : (Finset.univ.filter (fun j : Fin M => (bf[j.val]'(by clear * - j hbfl; omega)).deg = 4)) ⊆
                Finset.univ.filter (fun j : Fin M => j.val < i) := by
              intro j hj; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              by_contra hge
              have hj4 := (Finset.mem_filter.mp hj).2
              by_cases he : i = j.val
              · subst he; clear * - hj4 hlt4; omega
              · have := list_pairwise_ge_getElem hbpw (i := i) (j := j.val) (by clear * - hge he; omega) (by clear * - j hbfl; omega)
                clear * - this hj4 hlt4; omega
            have hbij : (Finset.univ.filter (fun j : Fin M => j.val < i)).image Fin.val = Finset.range i := by
              ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
              constructor
              · rintro ⟨j, hj, rfl⟩; exact hj
              · intro hn; exact ⟨⟨n, by clear * - hn hi; omega⟩, hn, rfl⟩
            have hle := Finset.card_le_card hsub
            rw [← Finset.card_image_of_injective (Finset.univ.filter (fun j : Fin M => j.val < i)) Fin.val_injective, hbij, Finset.card_range] at hle; exact hle
          clear * - hle_i hilt; omega
        exact hpref (a4 - 1) ha4_ltM (by clear * - ha4_ge3; omega)
      have hjb_min4 : ∀ it ∈ bf, it.deg = 4 → (bf[a4 - 1]'(by clear * - ha4_ltM hbfl; omega)).dF ≤ it.dF := fun it hit h4 => by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        have hilt : i < a4 := by
          by_contra hge
          have hsub : (Finset.univ.filter (fun j : Fin M => j.val ≤ i)) ⊆
              Finset.univ.filter (fun j : Fin M => (bf[j.val]'(by clear * - j hbfl; omega)).deg = 4) := fun j hj => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_cases he : j.val = i
            · simpa [he] using h4
            · have := list_pairwise_ge_getElem hbpw (i := j.val) (j := i) (by have := (Finset.mem_filter.mp hj).2; clear * - this he; omega) hi
              have hle := hb_le4 _ (List.getElem_mem (l := bf) (n := j.val) (by clear * - j hbfl; omega))
              clear * - this hle h4; omega
          have hcard4 : (Finset.univ.filter (fun j : Fin M => (bf[j.val]'(by clear * - j hbfl; omega)).deg = 4)).card = a4 := by
            exact (s5_filter_length_eq_finset_card bf hbfl (fun z => z.deg = 4)).symm
          have hbij : (Finset.univ.filter (fun j : Fin M => j.val ≤ i)).image Fin.val = Finset.range (i + 1) := by
            ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
            constructor
            · rintro ⟨j, hj, rfl⟩; clear * - hj; omega
            · intro hn; exact ⟨⟨n, by clear * - hn hi hbfl; omega⟩, by dsimp only; clear * - hn; omega, rfl⟩
          have hle := Finset.card_le_card hsub
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range, hcard4] at hle
          clear * - hle hge; omega
        by_cases he : i = a4 - 1
        · subst he; exact le_rfl
        · have hlex := List.pairwise_iff_getElem.mp hbflex i (a4 - 1) hi (by clear * - ha4_ltM hbfl; omega) (by clear * - hilt he; omega)
          dsimp only [s5LexItems] at hlex; clear * - hlex h4 hjb4; omega
      have hex_cl3 : ∃ jc : ℕ, ∃ hjcM : jc < M, jc ≠ 0 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = 3 ∧
          (cf[jc]'(by clear * - hjcM hcfl; omega)).ops = [] := by
        have hpos : 1 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
          rcases hbr3_or with hk2z | ⟨hc0_4, ha34_lt_k3⟩
          · have hsplit3 : (cf.filter (fun z => decide (z.deg = 3))).length ≤
                (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length + k3O + s5ItemsU1 cf := by
              have h : ∀ (L : List S5Item), (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
                  (L.filter (fun z => decide (z.deg = 3))).length ≤
                  (L.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
                  (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 L := by
                intro L hop1; induction L with | nil => simp [s5ItemsU1] | cons x r ih =>
                  have ihr := ih (fun z hz => hop1 z (by simp [hz]))
                  simp only [List.filter_cons, s5ItemsU1, List.map_cons, List.sum_cons]
                  dsimp only [s5ItemsU1] at ihr
                  by_cases h3 : x.deg = 3
                  · simp only [h3, decide_true, ↓reduceIte, List.length_cons]
                    by_cases hcl : x.ops = []
                    · simp only [hcl, true_and, decide_true, ↓reduceIte, List.length_cons]
                      by_cases hO : 0 < s5ItemO x
                      · simp only [hO, decide_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                      · simp only [hO, decide_false, Bool.false_eq_true, ↓reduceIte]; clear * - ihr; omega
                    · simp only [hcl, true_and, decide_false, Bool.false_eq_true, ↓reduceIte]
                      by_cases hO : 0 < s5ItemO x
                      · simp only [hO, decide_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                      · simp only [hO, decide_false, Bool.false_eq_true, ↓reduceIte]
                        have hu1p : 1 ≤ x.u1 := by
                          have hsp := s5Item_dF_eq_u1_add_O x (hop1 x (by simp))
                          cases hxo : x.ops with | nil => exact absurd hxo hcl | cons op rest =>
                            have h1 := hop1 x (by simp) op (by simp [hxo])
                            have hdf : 1 ≤ x.dF := by dsimp only [S5Item.dF]; rw [hxo]; simp only [s5OpsDF]; clear * - h1; omega
                            clear * - hsp hO hdf; omega
                        dsimp only [S5Item.u1] at hu1p; clear * - ihr hu1p; omega
                  · simp only [h3, decide_false, false_and, Bool.false_eq_true, ↓reduceIte]; clear * - ihr; omega
              exact h cf (fun it hit op hop => (hcf_ops it hit op hop).1)
            have hc3 := hub_c3 (Or.inl hk4_lt)
            have hk3_eq : k3 = M - kge4 := by clear * - hk_split hk2z; omega
            have hsr_lb : kge4 + a4 + a3 ≤ sr := by clear * - hdcap_eq hover hk4_lt hk_split hk2z ha_split; omega
            clear * - hsplit3 hc3 hk3_eq hsr_lb ha_split hk_split hc1; omega
          · have hdir_cl3 : (∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) ∧ (∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → it.ops = []) := by
              rcases h_b_struct with ha41 | hge3 | ⟨hdir, hle5_or⟩
              · exfalso; clear * - ha41 ha4_ge3; omega
              · exfalso
                have ha2z : a2 = 0 := by
                  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp; have h3 := hge3 z hz; clear * - h3; omega
                clear * - ha_split hk_split ha34_lt_k3 ha2z; omega
              · rcases hle5_or with ⟨_, hkle⟩ | h3cl
                · exfalso; rw [ha_split.2.1] at hkle; clear * - hkle ha34_lt_k3; omega
                · exact ⟨hdir, h3cl⟩
            have hsplit3 : k3 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length + k3O := by
              have h : ∀ (L : List S5Item), (∀ it ∈ L, it.deg = 3 → s5ItemO it = 0 → it.ops = []) →
                  (L.filter (fun z => decide (z.deg = 3))).length ≤
                  (L.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
                  (L.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length := by
                intro L hcl; induction L with | nil => simp | cons x r ih =>
                  have ihr := ih (fun z hz => hcl z (by simp [hz]))
                  simp only [List.filter_cons]
                  by_cases h3 : x.deg = 3
                  · simp only [h3, decide_true, ↓reduceIte, List.length_cons]
                    by_cases hO : 0 < s5ItemO x
                    · by_cases hnil : x.ops = []
                      · simp only [hnil, hO, true_and, decide_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                      · simp only [hnil, hO, true_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                    · have hnil := hcl x (by simp) h3 (by clear * - hO; omega)
                      simp only [hnil, hO, true_and, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; clear * - ihr; omega
                  · simp only [h3, decide_false, false_and, Bool.false_eq_true, ↓reduceIte]; exact ihr
              exact h cf hdir_cl3.2
            rcases hsum_c_le5 (by clear * - hc0_4; omega) with ⟨h54, hsumc⟩
            have hk5z : (cf.filter (fun z => decide (z.deg = 5))).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp
              have := hcdom z hz; clear * - this hc0_4; omega
            have ha2d := ha2_le_dF hdir_cl3.1
            have hbO := hub_bO (Or.inr (Or.inl hk4_lt))
            have hsr_lb : kge4 + a4 + a3 ≤ sr := by clear * - hdcap_eq hover hk4_lt ha34_lt_k3; omega
            clear * - hsplit3 h54 hk5z hsumc ha2d hbO hsr_lb ha_split hk_split hk4_lt; omega
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
        have hz3 : z.deg = 3 ∧ z.ops = [] := by simpa using (List.mem_filter.mp hz).2
        rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨jc, hjc, rfl⟩
        have hjc_ne : jc ≠ 0 := fun h0 => by subst h0; clear * - hz3 hcf0; omega
        exact ⟨jc, by clear * - hjc hcfl; omega, hjc_ne, hz3.1, hz3.2⟩
      rcases hex_cl3 with ⟨jc, hjcM, hjc_ne, hjc3, hjc_cl⟩
      have hb_keep3 : ∃ kb, ∃ hkbM : kb < M, kb ≠ a4 - 1 ∧ 3 ≤ (bf[kb]'(by clear * - hkbM hbfl; omega)).deg :=
        ⟨0, by clear * - hM4; omega, by clear * - ha4_ge3; omega, hbf0.1⟩
      refine hrun_step (a4 - 1) jc ha4_ltM hjcM hjc_ne hjc_cl
        (by rw [hjb4, hjc3]; omega) (by rw [hjb4, hjc3]; clear * - hcf0; omega) (by rw [hjb4]; exact hsr_ge2)
        hb_keep3 (by rw [hjb4, hjc3]; clear * - hcf0; omega) ?_
      intro bn cn hbnl hcnl hbnlex hcnlex hms_b hms_c
      let bj := bf[a4 - 1]'(by clear * - ha4_ltM hbfl; omega)
      let c0 := cf[0]'(by clear * - hM4 hcfl; omega)
      let op := S5Op.pairC bj.deg (cf[jc]'(by clear * - hjcM hcfl; omega)).deg bj.ops (cf[jc]'(by clear * - hjcM hcfl; omega)).ops
      let c0' : S5Item := ⟨c0.deg - (bj.deg - (cf[jc]'(by clear * - hjcM hcfl; omega)).deg), op :: c0.ops⟩
      have hbn_sub : ∀ it ∈ bn, it ∈ bf := fun it hit =>
        Multiset.mem_coe.mp (hms_b ▸ Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit))
      have ha4_bn : (bn.filter (fun z => decide (z.deg = 4))).length = a4 - 1 := by
        have h := hcard_ms bn bf _ (fun z => decide (z.deg = 4)) hms_b
        simp [hjb4] at h; clear * - h; omega
      have hbf0_eq_bn0 : (bf[0]'(by clear * - hM4 hbfl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
        have hbf0_in : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bn := by
          have hm := Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega))
          rw [← hms_b] at hm
          rcases Multiset.mem_cons.mp hm with heq | hin
          · have hcnt2 : 2 ≤ Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega)) (bf : Multiset S5Item) := by
              let T := Finset.univ.filter (fun j : Fin M => bf[j.val]'(by clear * - j hbfl; omega) = bf[0]'(by clear * - hM4 hbfl; omega))
              have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨a4 - 1, ha4_ltM⟩} : Finset (Fin M)) ⊆ T := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
              have hcard_T : T.card = Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega)) (bf : Multiset S5Item) := by
                exact (s5_count_eq_finset_card bf hbfl (bf[0]'(by clear * - hM4 hbfl; omega))).symm
              have hpair := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this ha4_ge3; omega), hcard_T] at hpair; exact hpair
            have := congrArg (Multiset.count (bf[0]'(by clear * - hM4 hbfl; omega))) hms_b
            rw [← heq] at this; simp only [Multiset.count_cons_self] at this
            exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - this hcnt2; omega))
          · exact Multiset.mem_coe.mp hin
        rcases List.getElem_of_mem hbf0_in with ⟨i, hi, hi_eq⟩
        cases i with
        | zero => rw [hi_eq]
        | succ j =>
          have hlex0 := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hi (by omega)
          have hbn0_le := hb_le4 _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
          have hbf0_4 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 := by
            have := list_pairwise_ge_getElem hbpw (i := 0) (j := a4 - 1) (by clear * - ha4_ge3; omega) (by clear * - ha4_ltM hbfl; omega)
            clear * - this hjb4 hbf0; omega
          rw [hi_eq] at hlex0; dsimp only [s5LexItems] at hlex0; clear * - hlex0 hbn0_le hbf0_4; omega
      have hb4_all_bn : ∀ it ∈ bn, it.deg = 4 → max b_hi bj.dF ≤ it.dF := fun it hit h4 => by
        have h1 := hb4_hi (Or.inr (Or.inl hk4_lt)) (by clear * - ha4_ge3; omega) it (hbn_sub it hit) h4
        have h2 := hjb_min4 it (hbn_sub it hit) h4
        dsimp only [bj]; clear * - h1 h2; omega
      have hbn0_4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 := by
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by clear * - ha4_bn ha4_ge3; omega : 0 < (bn.filter (fun z => decide (z.deg = 4))).length)) with ⟨w, hw⟩
        have hw4 : w.deg = 4 := by simpa using (List.mem_filter.mp hw).2
        rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨k, hk, rfl⟩
        have hbnpw := s5Lex_to_deg_pw hbnlex
        have hle := hb_le4 _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
        cases k with | zero => exact hw4 | succ m => have := list_pairwise_ge_getElem hbnpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hw4 hle; omega
      have hU1_cn : s5ItemsU1 cn = s5ItemsU1 cf := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hms_c
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        have hcj_u1 : s5ItemU1 (cf[jc]'(by clear * - hjcM hcfl; omega)) = 0 := by simp [s5ItemU1, hjc_cl]
        have hc0'_u1 : s5ItemU1 c0' = s5ItemU1 c0 := by
          have hop_df : s5OpDF op = 2 + bj.dF := by simp only [op, s5OpDF, S5Item.dF, hjc_cl, s5OpsDF]; clear * - ; omega
          simp only [s5ItemU1, c0', List.filter_cons, hop_df, show ¬ (2 + bj.dF = 1) by clear * - ; omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [s5ItemsU1]; dsimp only [c0', c0, op, bj] at hc0'_u1; clear * - h1 hcj_u1 hc0'_u1; omega
      have hDF_bn : s5ItemsDF bn + bj.dF = s5ItemsDF bf := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms_b
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        dsimp only [s5ItemsDF, bj]; clear * - h1; omega
      have hk3O_cn : (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ≤ k3O + 1 := by
        have h := hcard_ms_c cn cf _ c0 c0' (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z)) hms_c
        dsimp only [k3O]; split_ifs at h <;> (clear * - h; omega)
      have hCap_b' : (∃ w1 w2 : Fin (M - 1), w1 ≠ w2 ∧
            3 ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).deg ∧
            3 ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).deg ∧
            max b_hi bj.dF ≤ (bn[w1.val]'(by clear * - w1 hbnl; omega)).dF ∧
            max b_hi bj.dF ≤ (bn[w2.val]'(by clear * - w2 hbnl; omega)).dF) ∨ 2 * max b_hi bj.dF + 1 ≤ b₁ := by
        left
        have hsub_len : ∀ (L : List S5Item) (P Q : S5Item → Bool), (∀ x ∈ L, P x = true → Q x = true) →
            (L.filter P).length ≤ (L.filter Q).length := by
          intro L P Q hPQ; induction L with | nil => simp | cons a r ih =>
            have ihr := ih (fun x hx => hPQ x (by simp [hx]))
            simp only [List.filter_cons]
            cases hPa : P a
            · cases hQa : Q a <;> simp <;> (clear * - ihr; omega)
            · rw [hPQ a (by simp) hPa]; simp; clear * - ihr; omega
        have hge2 : 2 ≤ (bn.filter (fun z => decide (3 ≤ z.deg ∧ max b_hi bj.dF ≤ z.dF))).length := by
          have hle := hsub_len bn (fun z => decide (z.deg = 4)) (fun z => decide (3 ≤ z.deg ∧ max b_hi bj.dF ≤ z.dF))
            (fun x hx h4 => by
              have hx4 : x.deg = 4 := by simpa using h4
              exact decide_eq_true ⟨by clear * - hx4; omega, hb4_all_bn x hx hx4⟩)
          clear * - hle ha4_bn ha4_ge3; omega
        exact h2ge3_to_fin bn hbnl (max b_hi bj.dF) hge2
      have hstruct' : (bn.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
          (∀ it ∈ bn, 3 ≤ it.deg) ∨
          ((∀ z ∈ bn, z.deg = 2 → z.ops ≠ []) ∧
            (((cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 5 ∧
                (cn.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bn.filter (fun z => decide (3 ≤ z.deg))).length) ∨
              ∀ it ∈ cn, it.deg = 3 → s5ItemO it = 0 → it.ops = [])) := by
        rcases h_b_struct with ha4_le1 | hge3 | ⟨hdir, hle5_or⟩
        · exfalso; clear * - ha4_le1 ha4_ge3; omega
        · right; left; exact fun it hit => hge3 it (hbn_sub it hit)
        · right; right; refine ⟨fun z hz => hdir z (hbn_sub z hz), ?_⟩
          rcases hle5_or with ⟨hle5, hkle⟩ | h3cl
          · left
            have hcn0_le5 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 5 := by
              have hcn_mem : (cn[0]'(by clear * - hM4 hcnl; omega)) = c0' ∨ (cn[0]'(by clear * - hM4 hcnl; omega)) ∈ cf := by
                have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega))) (b := c0)) (b := cf[jc]'(by clear * - hjcM hcfl; omega))
                rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with h | h; exact Or.inl h; exact Or.inr (Multiset.mem_coe.mp h)
              rcases hcn_mem with h | h
              · rw [h]; dsimp only [c0', c0]; clear * - hle5; omega
              · exact le_trans (hcdom _ h) hle5
            have hkge3_bn : (cn.filter (fun z => decide (3 ≤ z.deg))).length = kge3 - 1 := by
              have h := hcard_ms_c cn cf _ c0 c0' (fun z => decide (3 ≤ z.deg)) hms_c
              have hc0'3 : 3 ≤ c0'.deg := by dsimp only [c0', c0, bj]; rw [hjb4, hjc3]; clear * - hcf0; omega
              have hc0_3 : 3 ≤ c0.deg := by dsimp only [c0]; clear * - hcf0; omega
              simp only [hjc3, show 3 ≤ 3 by omega, decide_true, hc0_3, hc0'3, ↓reduceIte] at h
              dsimp only [kge3]; clear * - h; omega
            have hbnge3 : (bn.filter (fun z => decide (3 ≤ z.deg))).length = a4 + a3 - 1 := by
              have h := hcard_ms bn bf _ (fun z => decide (3 ≤ z.deg)) hms_b
              simp only [hjb4, show 3 ≤ 4 by omega, decide_true, ↓reduceIte, ha_split.2.1] at h; clear * - h; omega
            rw [ha_split.2.1] at hkle
            exact ⟨hcn0_le5, by clear * - hkge3_bn hbnge3 hkle; omega⟩
          · right; intro it hit h3 hO0
            have hcn_mem : it = c0' ∨ it ∈ cf := by
              have hm := Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hit) (b := c0)) (b := cf[jc]'(by clear * - hjcM hcfl; omega))
              rw [hms_c] at hm; rcases Multiset.mem_cons.mp hm with rfl | h; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp h)
            rcases hcn_mem with rfl | hmem
            · exfalso
              have hop_df : s5OpDF op = 2 + bj.dF := by simp only [op, s5OpDF, S5Item.dF, hjc_cl, s5OpsDF]; clear * - ; omega
              have hOpos : 2 ≤ s5ItemO c0' := by
                simp only [s5ItemO, c0', List.filter_cons, hop_df, show 2 ≤ 2 + bj.dF by clear * - ; omega, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]; clear * - ; omega
              clear * - hO0 hOpos; omega
            · exact h3cl it hmem h3 hO0
      exact ⟨Or.inl (hb4_all_bn _ (List.getElem_mem _) hbn0_4),
        fun _ _ it hit h4 => hb4_all_bn it hit h4, hCap_b', hbf0_eq_bn0,
        fun _ => by have h := hub_c3 (Or.inl hk4_lt); rw [hU1_cn, hjb4]; dsimp only [k3O] at hk3O_cn; clear * - h hk3O_cn hsr_ge2 hM4; omega,
        fun _ => by have h := hub_bO (Or.inr (Or.inl hk4_lt)); rw [hjb4]; dsimp only [k3O] at hk3O_cn; clear * - h hk3O_cn hDF_bn hsr_ge2 hM4; omega,
        hstruct'⟩


private lemma s5_F3A_b4_cge5_clean2_loop :
    ∀ (k_steps : ℕ) {M b₁ c₁ sr Dm b_hi : ℕ} (bf cf : List S5Item),
      M ≤ k_steps → ∀ (hM3 : 3 ≤ M), 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
      ∀ (hbfl : bf.length = M) (hcfl : cf.length = M),
      List.Pairwise s5LexItems bf → List.Pairwise s5LexItems cf →
      (∀ it ∈ bf, it.valid true) → (∀ it ∈ cf, it.valid false) →
      (3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg ∧ (bf[0]'(by clear * - hM3 hbfl; omega)).deg ≤ 4) →
      3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg →
      (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF + 1) →
      (∀ z ∈ cf, z.deg = 2 → z.ops = []) →
      (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM3 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg) →
      Dm ≤ 2 + b_hi →
      (Dm = 1 ∨ s5ItemsU1 cf + Dm ≤ s5ItemsDF cf) →
      ((b_hi ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF) ∨
        ((∀ it ∈ bf, it.deg = 3 → b_hi ≤ it.dF) ∧ 3 ≤ (bf.filter (fun z => decide (z.deg = 3))).length)) →
      (((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 3 ∨
          (cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg) →
        2 ≤ (bf.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bf, it.deg = 4 → b_hi ≤ it.dF) →
      ((∃ w1 w2 : Fin M, w1 ≠ w2 ∧
          3 ≤ (bf[w1.val]'(by clear * - w1 hbfl; omega)).deg ∧ 3 ≤ (bf[w2.val]'(by clear * - w2 hbfl; omega)).deg ∧
          b_hi ≤ (bf[w1.val]'(by clear * - w1 hbfl; omega)).dF ∧ b_hi ≤ (bf[w2.val]'(by clear * - w2 hbfl; omega)).dF) ∨ 2 * b_hi + 1 ≤ b₁) →
      ((bf.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
        (∀ it ∈ bf, 3 ≤ it.deg) ∨
        ((∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) ∧
          (((cf[0]'(by clear * - hM3 hcfl; omega)).deg ≤ 5 ∧
              (cf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bf.filter (fun z => decide (3 ≤ z.deg))).length) ∨
            ∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → it.ops = []))) →
      (((cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg) →
        3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁) →
      (((cf[0]'(by clear * - hM3 hcfl; omega)).deg = 3 ∨
          (cf.filter (fun z => decide (4 ≤ z.deg))).length < (bf.filter (fun z => decide (z.deg = 4))).length ∨
          5 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg) →
        3 + sr + (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bf ≤ M + b₁) →
      (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF bf ≤ M + b₁ → 3 + sr + s5ItemsU1 cf ≤ M + c₁ →
      ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
      (s5ItemsDF bf + s5ItemsDF cf = 0 → ¬ ((bf[0]'(by clear * - hM3 hbfl; omega)).deg = 3 ∧ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 3)) →
      ∃ (bf' cf' : List S5Item) (sr' Dm' b_hi' : ℕ) (hbf'3 : 3 ≤ bf'.length) (hcf'l : cf'.length = bf'.length),
        bf'.length ≤ M ∧ 1 ≤ Dm' ∧
        List.Pairwise s5LexItems bf' ∧ List.Pairwise s5LexItems cf' ∧
        (∀ it ∈ bf', it.valid true) ∧ (∀ it ∈ cf', it.valid false) ∧
        (3 ≤ (bf'[0]'(by clear * - hbf'3; omega)).deg ∧ (bf'[0]'(by clear * - hbf'3; omega)).deg ≤ 4) ∧
        3 ≤ (cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg ∧
        (∀ it ∈ bf', ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf', ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ z ∈ bf', z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf'[0]'(by clear * - hbf'3; omega)).dF + 1) ∧
        (∀ z ∈ cf', z.deg = 2 → z.ops = []) ∧
        (∀ it ∈ cf', it.ops ≠ [] → (cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg ≤ it.deg + (bf'[bf'.length - 1]'(by clear * - hbf'3; omega)).deg) ∧
        Dm' ≤ 2 + b_hi' ∧
        (Dm' = 1 ∨ s5ItemsU1 cf' + Dm' ≤ s5ItemsDF cf') ∧
        ((b_hi' ≤ (bf'[0]'(by clear * - hbf'3; omega)).dF) ∨
          ((∀ it ∈ bf', it.deg = 3 → b_hi' ≤ it.dF) ∧ 3 ≤ (bf'.filter (fun z => decide (z.deg = 3))).length)) ∧
        (((cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg = 3 ∨
            (cf'.filter (fun z => decide (4 ≤ z.deg))).length < (bf'.filter (fun z => decide (z.deg = 4))).length ∨
            5 ≤ (cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg) →
          2 ≤ (bf'.filter (fun z => decide (z.deg = 4))).length → ∀ it ∈ bf', it.deg = 4 → b_hi' ≤ it.dF) ∧
        ((∃ w1 w2 : Fin bf'.length, w1 ≠ w2 ∧
            3 ≤ (bf'[w1.val]'(by clear * - w1; omega)).deg ∧ 3 ≤ (bf'[w2.val]'(by clear * - w2; omega)).deg ∧
            b_hi' ≤ (bf'[w1.val]'(by clear * - w1; omega)).dF ∧ b_hi' ≤ (bf'[w2.val]'(by clear * - w2; omega)).dF) ∨ 2 * b_hi' + 1 ≤ b₁) ∧
        ((bf'.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨
          (∀ it ∈ bf', 3 ≤ it.deg) ∨
          ((∀ z ∈ bf', z.deg = 2 → z.ops ≠ []) ∧
            (((cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg ≤ 5 ∧
                (cf'.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bf'.filter (fun z => decide (3 ≤ z.deg))).length) ∨
              ∀ it ∈ cf', it.deg = 3 → s5ItemO it = 0 → it.ops = []))) ∧
        (((cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg = 3 ∨
            (cf'.filter (fun z => decide (4 ≤ z.deg))).length < (bf'.filter (fun z => decide (z.deg = 4))).length ∨
            5 ≤ (cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg) →
          3 + sr' + (cf'.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length + s5ItemsDF bf' ≤ bf'.length + b₁) ∧
        (bf'.map S5Item.deg).sum = (2 * bf'.length + 1) + sr' + c₁ ∧
        (bf'.map S5Item.deg).sum + b₁ = (cf'.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
        s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
        sr' + s5ItemsDS bf' + s5ItemsDS cf' = sr + s5ItemsDS bf + s5ItemsDS cf ∧
        (2 * bf'.length + 1) + s5ItemsDF bf' + s5ItemsDF cf' = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
        sr' + 3 ≤ bf'.length + c₁ ∧ sr' + 3 ≤ bf'.length + b₁ ∧
        3 + sr' + s5ItemsDF bf' ≤ bf'.length + b₁ ∧ 3 + sr' + s5ItemsU1 cf' ≤ bf'.length + c₁ ∧
        ¬ ((∀ it ∈ bf', it.deg = 3) ∧ (∀ it ∈ cf', it.deg = 3) ∧ sr' = bf'.length - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
        (s5ItemsDF bf' + s5ItemsDF cf' = 0 → ¬ ((bf'[0]'(by clear * - hbf'3; omega)).deg = 3 ∧ (cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg = 3)) ∧
        (bf'.length = 3 ∨ sr' ≤ s5DcapAll bf' cf' ∨ (cf'[0]'(by clear * - hbf'3 hcf'l; omega)).deg = 3) := by
  intro k_steps; induction k_steps with
  | zero => intro M _ _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M b₁ c₁ sr Dm b_hi bf cf hMk hM3 hb1 hc1 hDm1 hbfl hcfl hbflex hcflex hbf_all hcf_all
      hbf0 hcf0 hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap hDm_le hDc_ge hb_hi_ex hb4_hi hCap_b
      h_b_struct hub_c3 hub_bO hs1 hs2 hsrc hsrb hub_b hub_c hna3 hnot33
    by_cases hdone : M = 3 ∨ sr ≤ s5DcapAll bf cf ∨ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 3
    · refine ⟨bf, cf, sr, Dm, b_hi, by clear * - hM3 hbfl; omega, by clear * - hbfl hcfl; omega,
        by clear * - hbfl; omega, hDm1, hbflex, hcflex, hbf_all, hcf_all, hbf0, hcf0, hbf_op1, hcf_ops,
        hbf_d2t, hcf_2cl, by simpa [hbfl] using hcf_gap, hDm_le, hDc_ge, hb_hi_ex, hb4_hi, ?_,
        h_b_struct, by simpa [hbfl] using hub_bO, by simpa [hbfl] using hs1, hs2, rfl, rfl, rfl,
        by simp [hbfl], by simpa [hbfl] using hsrc, by simpa [hbfl] using hsrb,
        by simpa [hbfl] using hub_b, by simpa [hbfl] using hub_c, by simpa [hbfl] using hna3, hnot33,
        by simpa [hbfl] using hdone⟩
      rcases hCap_b with ⟨w1, w2, hne, h31, h32, hd1, hd2⟩ | hok
      · left; exact ⟨⟨w1.val, by clear * - w1 hbfl; omega⟩, ⟨w2.val, by clear * - w2 hbfl; omega⟩,
          fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)), h31, h32, hd1, hd2⟩
      · exact Or.inr hok
    · push Not at hdone
      rcases s5_b4_clean2_step bf cf (by clear * - hM3 hdone; omega) hb1 hc1 hDm1 hbfl hcfl hbflex hcflex
          hbf_all hcf_all hbf0 (by clear * - hcf0 hdone; omega) hbf_op1 hcf_ops hbf_d2t hcf_2cl hcf_gap
          hDm_le hDc_ge hb_hi_ex hb4_hi hCap_b h_b_struct hub_c3 hub_bO hs1 hs2 hsrc hsrb hub_b hub_c hdone.2.1 with
        ⟨bn, cn, sr', Dm', b_hi', hbnl, hcnl, hDm1', hbnlex, hcnlex, hbnall, hcnall, hbn0, hcn0,
         hbnop1, hcnops, hbnd2t, hcn2cl, hcngap, hDmle', hDcge', hbhiex', hb4hi', hCapb', hstruct',
         hubc3', hubbO', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hubb', hubc', hna3', hDFpos⟩
      rcases ih bn cn (by clear * - hMk hM3 hdone; omega) (by clear * - hM3 hdone; omega) hb1 hc1 hDm1'
          hbnl hcnl hbnlex hcnlex hbnall hcnall hbn0 hcn0 hbnop1 hcnops hbnd2t hcn2cl hcngap hDmle'
          hDcge' hbhiex' hb4hi' hCapb' hstruct' hubc3' hubbO' hs1' hs2' hsrc' hsrb' hubb' hubc' hna3'
          (fun h0 => by clear * - h0 hDFpos; omega) with
        ⟨bf', cf', sr'', Dm'', b_hi'', hbf'3, hcf'l, hbf'le, hDm1'', hbf'lex, hcf'lex, hbf'all, hcf'all,
         hbf'0, hcf'0, hbf'op1, hcf'ops, hbf'd2t, hcf'2cl, hcf'gap, hDmle'', hDcge'', hbhiex'', hb4hi'',
         hCapb'', hstruct'', hubbO'', hs1'', hs2'', hwm'', hcm'', hds'', hdf'', hsrc'', hsrb'', hubb'',
         hubc'', hna3'', hnot33'', hdone''⟩
      exact ⟨bf', cf', sr'', Dm'', b_hi'', hbf'3, hcf'l, by clear * - hbf'le hM3; omega, hDm1'',
        hbf'lex, hcf'lex, hbf'all, hcf'all, hbf'0, hcf'0, hbf'op1, hcf'ops, hbf'd2t, hcf'2cl, hcf'gap,
        hDmle'', hDcge'', hbhiex'', hb4hi'', hCapb'', hstruct'', hubbO'', hs1'', hs2'',
        hwm''.trans hwm', hcm''.trans hcm', hds''.trans hds', hdf''.trans hdf',
        hsrc'', hsrb'', hubb'', hubc'', hna3'', hnot33'', hdone''⟩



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


private lemma prod7_ext {α β γ δ ε ζ η : Type*} {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    {d₁ d₂ : δ} {e₁ e₂ : ε} {f₁ f₂ : ζ} {g₁ g₂ : η}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) (h5 : e₁ = e₂) (h6 : f₁ = f₂) (h7 : g₁ = g₂) :
    (a₁, b₁, c₁, d₁, e₁, f₁, g₁) = (a₂, b₂, c₂, d₂, e₂, f₂, g₂) := by
  subst h1 h2 h3 h4 h5 h6 h7; rfl

private def s5EvStepU (k : ℕ) (st : List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (z : Bool × ℕ × ℕ) :
    List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) :=
  match z, st with
  | (r, 0, 0), _ => (r, 0, 0, 0, 0, 0, 0) :: st
  | (r, x, y), (sc, f2, _, s2, w2, b2, e2) :: (sw, f1, _, s1, w1, b1, e1) :: (q, f, u, d, w, be, ce) :: tl =>
    let (p1, v, f0) := if r then (x, y, f1) else (y, x, f2); let a := if p1 = 0 then 1 else 2; let df := a + f1 + f2
    if q = r ∧ sw = true ∧ sc = false ∧ df ≤ k ∧ (p1 = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ p1 ∧ p1 < v) then
      (q, f + df, u + (if df = 1 then 1 else 0), d + (v - a) + s1 + s2, w + (v - p1),
       be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else []
  | _, _ => []

private lemma s5EvStepU_step (k : ℕ) (r : Bool) (x y : ℕ) (hxy : ¬(x = 0 ∧ y = 0))
    (sc sw q : Bool) (f2 u2 s2 w2 f1 u1 s1 w1 f u d w : ℕ) (b2 e2 b1 e1 be ce : Multiset ℕ)
    (tl : List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) :
    s5EvStepU k ((sc, f2, u2, s2, w2, b2, e2) :: (sw, f1, u1, s1, w1, b1, e1) :: (q, f, u, d, w, be, ce) :: tl) (r, x, y) =
      let (p1, v, f0) := if r then (x, y, f1) else (y, x, f2); let a := if p1 = 0 then 1 else 2; let df := a + f1 + f2
      if q = r ∧ sw = true ∧ sc = false ∧ df ≤ k ∧ (p1 = 0 ∧ 2 ≤ v ∧ f0 = 0 ∨ 2 ≤ p1 ∧ p1 < v) then
        (q, f + df, u + (if df = 1 then 1 else 0), d + (v - a) + s1 + s2, w + (v - p1),
         be + (if x = 0 then 0 else {x + w1}) + b1 + b2, ce + (if y = 0 then 0 else {y + w2}) + e1 + e2) :: tl else [] := by
  cases x <;> cases y
  · exact (hxy ⟨rfl, rfl⟩).elim
  · rfl
  · rfl
  · rfl

private lemma s5OpsEnc_evalU_aux (Dm : ℕ) :
    ∀ (m : ℕ),
      (∀ op, s5OpNodes op ≤ m → s5OpValid op → s5OpDF op ≤ Dm →
        ∀ (st : List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f u d w : ℕ) (be ce : Multiset ℕ),
          (s5OpEncBody op).foldl (s5EvStepU Dm) ((op.isW, f, u, d, w, be, ce) :: st) =
            (op.isW, f + s5OpDF op, u + (if s5OpDF op = 1 then 1 else 0), d + s5OpDS op,
             w + (if op.isW then s5OpDBW op else s5OpDBC op),
             be + s5OpBExt op, ce + s5OpCExt op) :: st) ∧
      (∀ ops, s5OpsNodes ops ≤ m → ∀ sd, s5OpsValid sd ops → (∀ op ∈ ops, s5OpDF op ≤ Dm) →
        ∀ (st : List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f u d w : ℕ) (be ce : Multiset ℕ),
          (s5OpsEncBody ops).foldl (s5EvStepU Dm) ((sd, f, u, d, w, be, ce) :: st) =
            (sd, f + s5OpsDF ops, u + (ops.filter (fun op => decide (s5OpDF op = 1))).length, d + s5OpsDS ops,
             w + (if sd then s5OpsDBW ops else s5OpsDBC ops),
             be + s5OpsBExt ops, ce + s5OpsCExt ops) :: st) := by
  have hsub_le : ∀ (ops : List S5Op) (op : S5Op), op ∈ ops → s5OpDF op ≤ s5OpsDF ops := by
    intro ops op hop; induction ops with
    | nil => simp at hop
    | cons a tl ih =>
      rcases List.mem_cons.mp hop with rfl | htl
      · simp [s5OpsDF]
      · have := ih htl; simp [s5OpsDF]; omega
  intro m; induction m with
  | zero =>
    refine ⟨fun op hn => by cases op <;> simp [s5OpNodes] at hn,
      fun ops hn sd _ _ st f u d w be ce => by
        cases ops with
        | nil => simp [s5OpsEncBody, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
        | cons op tl => simp [s5OpsNodes] at hn; cases op <;> simp [s5OpNodes] at hn⟩
  | succ m ih =>
    rcases ih with ⟨_, ihs⟩
    have h_enc : ∀ ops, s5OpsNodes ops ≤ m → ∀ sd, s5OpsValid sd ops → (∀ op ∈ ops, s5OpDF op ≤ Dm) →
        ∀ st, (s5OpsEnc sd ops).foldl (s5EvStepU Dm) st =
          (sd, s5OpsDF ops, (ops.filter (fun op => decide (s5OpDF op = 1))).length, s5OpsDS ops,
           if sd then s5OpsDBW ops else s5OpsDBC ops, s5OpsBExt ops, s5OpsCExt ops) :: st := fun ops hn sd hv hle st => by
      simp only [s5OpsEnc, List.foldl_cons, s5EvStepU]
      simpa using ihs ops hn sd hv hle st 0 0 0 0 0 0
    have hop : ∀ op, s5OpNodes op ≤ m + 1 → s5OpValid op → s5OpDF op ≤ Dm →
        ∀ (st : List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) (f u d w : ℕ) (be ce : Multiset ℕ),
          (s5OpEncBody op).foldl (s5EvStepU Dm) ((op.isW, f, u, d, w, be, ce) :: st) =
            (op.isW, f + s5OpDF op, u + (if s5OpDF op = 1 then 1 else 0), d + s5OpDS op,
             w + (if op.isW then s5OpDBW op else s5OpDBC op),
             be + s5OpBExt op, ce + s5OpCExt op) :: st := by
      intro op hn hv hle st f u d w be ce
      cases op with
      | attachC x cs =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv; simp only [s5OpDF] at hle ⊢
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        have hpush : s5EvStepU Dm ((true, f, u, d, w, be, ce) :: st) (true, 0, 0) = (true, 0, 0, 0, 0, 0, 0) :: (true, f, u, d, w, be, ce) :: st := rfl
        rw [hpush, h_enc cs (by omega) false hv.2 (fun q hq => by have := hsub_le cs q hq; omega), s5EvStepU_step _ _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, s5OpDS, s5OpDBW, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, hle, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
        refine congrArg (· :: st) (prod7_ext rfl (by omega) rfl (by omega) (by omega) rfl (by rw [add_assoc, Multiset.singleton_add]))
      | attachW x ws =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv; simp only [s5OpDF] at hle ⊢
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        rw [h_enc ws (by omega) true hv.2 (fun q hq => by have := hsub_le ws q hq; omega)]
        have hpush : s5EvStepU Dm ((true, s5OpsDF ws, (ws.filter (fun op => decide (s5OpDF op = 1))).length, s5OpsDS ws,
            if true = true then s5OpsDBW ws else s5OpsDBC ws, s5OpsBExt ws, s5OpsCExt ws) :: (false, f, u, d, w, be, ce) :: st) (false, 0, 0) =
            (false, 0, 0, 0, 0, 0, 0) :: (true, s5OpsDF ws, (ws.filter (fun op => decide (s5OpDF op = 1))).length, s5OpsDS ws,
            s5OpsDBW ws, s5OpsBExt ws, s5OpsCExt ws) :: (false, f, u, d, w, be, ce) :: st := rfl
        rw [hpush, s5EvStepU_step _ _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, Nat.sub_zero, if_neg hx0, add_zero, s5OpDS, s5OpDBC, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, hle, Or.inl ⟨trivial, hv.1, trivial⟩⟩]
        refine congrArg (· :: st) (prod7_ext rfl (by omega) rfl (by omega) (by omega) (by rw [add_assoc, Multiset.singleton_add]) rfl)
      | pairW x y ws cs =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv; simp only [s5OpDF] at hle ⊢
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        rw [h_enc ws (by omega) true hv.2.2.1 (fun q hq => by have := hsub_le ws q hq; omega),
            h_enc cs (by omega) false hv.2.2.2 (fun q hq => by have := hsub_le cs q hq; omega),
            s5EvStepU_step _ _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        have hy0 : y ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, s5OpDS, s5OpDBW, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, hle, Or.inr ⟨hv.1, hv.2.1⟩⟩]
        refine congrArg (· :: st) (prod7_ext rfl (by omega) rfl (by omega) (by omega)
          (by rw [add_assoc, add_assoc, Multiset.singleton_add]) (by rw [add_assoc, add_assoc, Multiset.singleton_add]))
      | pairC x y ws cs =>
        simp only [s5OpNodes] at hn; simp only [s5OpValid] at hv; simp only [s5OpDF] at hle ⊢
        simp only [s5OpEncBody, List.foldl_append, List.foldl_cons, List.foldl_nil, S5Op.isW]
        rw [h_enc ws (by omega) true hv.2.2.1 (fun q hq => by have := hsub_le ws q hq; omega),
            h_enc cs (by omega) false hv.2.2.2 (fun q hq => by have := hsub_le cs q hq; omega),
            s5EvStepU_step _ _ _ _ (by omega)]
        have hx0 : x ≠ 0 := by omega
        have hy0 : y ≠ 0 := by omega
        simp only [↓reduceIte, Bool.false_eq_true, if_neg hx0, if_neg hy0, s5OpDS, s5OpDBC, s5OpBExt, s5OpCExt]
        rw [if_pos ⟨trivial, trivial, trivial, hle, Or.inr ⟨hv.1, hv.2.1⟩⟩]
        refine congrArg (· :: st) (prod7_ext rfl (by omega) rfl (by omega) (by omega)
          (by rw [add_assoc, add_assoc, Multiset.singleton_add]) (by rw [add_assoc, add_assoc, Multiset.singleton_add]))
    refine ⟨hop, fun ops hn sd hv hle st f u d w be ce => ?_⟩
    cases ops with
    | nil => simp [s5OpsEncBody, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    | cons op tl =>
      simp only [s5OpsNodes] at hn; simp only [s5OpsValid] at hv
      rcases hv with ⟨hw, hvop, hvtl⟩
      have hop_ge : 1 ≤ s5OpNodes op := by cases op <;> simp [s5OpNodes] <;> omega
      simp only [s5OpsEncBody, List.foldl_append]
      rw [ihs tl (by omega) sd hvtl (fun q hq => hle q (by simp [hq])) st f u d w be ce]
      rw [← hw, hop op (by omega) hvop (hle op (by simp)) st, hw]
      simp only [s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt, List.filter_cons]
      refine congrArg (· :: st) (prod7_ext rfl (by omega) ?_ (by omega) ?_ (by ac_rfl) (by ac_rfl))
      · by_cases h1 : s5OpDF op = 1
        · simp [h1]; omega
        · simp [h1]
      · cases sd <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private lemma s5OpsEnc_evalU (Dm : ℕ) (sd : Bool) (ops : List S5Op) (hv : s5OpsValid sd ops) (hle : ∀ op ∈ ops, s5OpDF op ≤ Dm) :
    (s5OpsEnc sd ops).foldl (s5EvStepU Dm) [] =
      [(sd, s5OpsDF ops, (ops.filter (fun op => decide (s5OpDF op = 1))).length, s5OpsDS ops,
        if sd then s5OpsDBW ops else s5OpsDBC ops, s5OpsBExt ops, s5OpsCExt ops)] := by
  simp only [s5OpsEnc, List.foldl_cons, s5EvStepU]
  simpa using (s5OpsEnc_evalU_aux Dm (s5OpsNodes ops)).2 ops le_rfl sd hv hle [] 0 0 0 0 0 0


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

/-- Low-regime theta-certificate producer for F3-A b4_cge5_clean2 terminal states. -/
def H3 : Prop :=
 ∀ (n p q t s b c k bhi : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
 let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
 let u i:=(O i).count 1; let dc:=(∑ i, min (B i-2) (C i-2))-1
 2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→1≤k→
 (∀ i, 2≤B i∧2≤C i∧∀ x∈O i, 1≤x∧x≤k)→3≤B 0→B 0≤4→3≤C 0→
 (∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
 (∀ i, B i=2→a i=0∨a i≤a 0+1)→(∀ i, C i=2→O i=[])→
 (∀ i, O i≠[]→C 0≤C i+B (Fin.last N))→k≤2+bhi→(k=1∨(∑ i, u i)+k≤F)→
 (bhi≤a 0∨(∀ i, B i=3→bhi≤a i)∧3≤(univ.filter (B ·=3)).card)→
 ((∃ i j:Fin M, i≠j∧3≤B i∧3≤B j∧bhi≤a i∧bhi≤a j)∨2*bhi+1≤b)→
 (∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→p+q+t=2*M+1+A+F+b+c→
 s+3≤M+c→3+s+A≤M+b→¬(s=M-2∧b=1∧c=1∧∀ i, B i=3∧C i=3)→(A+F=0→¬(B 0=3∧C 0=3))→
 (s≤dc∨M=3)→
 ∃ (π σ:Perm (Fin M)) (d eb ec gb gc:ℕ) (m:Fin 3→ℕ) (jb jc:Fin N) (r hb hc:Fin N→ℕ) (P:Fin N→Fin 3) (Q:Fin M→Fin 3→ℕ) (T:Fin M→Fin 3→List ℕ),
  let S x:=univ.filter (P ·=x); let K x:=(S x).card+(S (x+2)).card+1+(∑ i, (Q i x+(T i x).sum))+m x
  (∀ i, (∑ x:Fin 3, Q i x)=a (π i)∧(T i 0++T i 1++T i 2).Perm (O (σ i)))∧(d=0∨∃ x, S x=∅)∧
  (0<eb→0<ec→jb≠jc)∧d+eb+ec+∑ x, r x=s∧gb+∑ x, hb x=c∧gc+∑ x, hc x=b∧
  3+d+eb+gb=B (π 0)∧3+d+ec+gc=C (σ 0)∧
  (∀ x, 2+r x+(if x=jc then ec else 0)+hb x=B (π x.succ)∧
   2+r x+(if x=jb then eb else 0)+hc x=C (σ x.succ)∧Q x.succ (P x+2)=0∧T x.succ (P x+2)=[])∧
  (∑ x, m x)=b+c∧K 0=t∧K 1=p∧K 2=q∧∀ x, (∑ y∈S x, (hb y+hc y))≤ m x+m (x+1)

/-- Handoff from F3-A b4_cge5_clean2 into b4_c3 (4-ctor postfix stack with u1 counter and Dm cap). -/
def H4 : Prop :=
 ∀ (n p q t s b c k : ℕ) (D : Bool → Fin (n+4) → ℕ) (E : Bool → Fin (n+4) → List (Bool × ℕ × ℕ)),
 let M:=n+4; let S:=Multiset ℕ; let T:=Bool×ℕ×ℕ×ℕ×ℕ×S×S
 let ev:=List.foldl (fun (st:List T) (z:Bool×ℕ×ℕ) => match z, st with
  | (r,0,0), _ => (r,0,0,0,0,0,0)::st
  | (r,x,y), (sc,f2,_,s2,w2,b2,e2)::(sw,f1,_,s1,w1,b1,e1)::(q,f,u,d,w,be,ce)::tl =>
   let (p1,v,f0):=if r then (x,y,f1) else (y,x,f2); let a:=if p1=0 then 1 else 2; let df:=a+f1+f2
   if q=r∧sw=true∧sc=false∧df≤k∧(p1=0∧2≤v∧f0=0∨2≤p1∧p1<v) then
    (q,f+df,u+(if df=1 then 1 else 0),d+(v-a)+s1+s2,w+(v-p1),
     be+(if x=0 then 0 else {x+w1})+b1+b2,ce+(if y=0 then 0 else {y+w2})+e1+e2)::tl else []
  | _, _ => []) []
 let g r i:=(ev (E r i)).headD (false,0,0,0,0,0,0)
 let dS:=∑ r, ∑ i, (g r i).2.2.2.1; let dF:=∑ r, ∑ i, (g r i).2.1
 2≤p→p≤q→3≤q→q≤t→1≤b→1≤c→1≤k→
 (∀ r i, 2≤D r i∧(ev (E r i)).length=1∧(g r i).1=r)→
 (∀ r (i j:Fin M), i<j→D r i>D r j∨D r i=D r j∧(g r i).2.1≥(g r j).2.1)→
 D true 0=4→D false 0=3→(∑ i, min (D true i-2) (D false i-2))-1<s→
 (∀ i, (g true i).2.2.1=(g true i).2.1)→(∀ i, D false i=2→(g false i).2.1=0)→
 (∀ i, D true i=2→0<(g true i).2.1∧(g true i).2.1≤(g true 0).2.1+1)→
 (∀ i, D true i=4→k-2≤(g true i).2.1)→
 (∀ i, D false i=3→(g false i).2.2.1=(g false i).2.1→(g false i).2.1=0)→
 (∑ i, D true i)=2*M+1+s+c→(∑ i, D true i)+b=(∑ i, D false i)+c→p+q+t=2*M+1+dF+b+c→
 3+s+(univ.filter (fun i=>(g false i).2.2.1<(g false i).2.1)).card+(∑ i, (g true i).2.1)≤M+b→
 3+s+(∑ i, (g false i).2.2.1)≤M+c→
 ∃ x y z:Perm (Fin (p+q+t+s+dS)),
  fullCycleType x=t::ₘp::ₘq::ₘreplicate (s+dS) 1∧
  fullCycleType y=(List.ofFn (fun i=>D true i+(g true i).2.2.2.2.1):S)+(∑ r, ∑ i, (g r i).2.2.2.2.2.1)+replicate b 1∧
  fullCycleType z=(List.ofFn (fun i=>D false i+(g false i).2.2.2.2.1):S)+(∑ r, ∑ i, (g r i).2.2.2.2.2.2)+replicate c 1∧
  x*y*z=1∧Transitive x y z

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


private lemma f3a_n2_zero_of_flat (w : Bool) (L : List (ℕ × List ℕ))
    (h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0) :
    ∀ z ∈ L.map (f3aFlatToItem w), z.deg = 2 → z.ops = [] := by
  intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  have hcp := List.countP_eq_zero.mp h0 r hr; have hr2 : r.1 = 2 := hz2
  have hnil : r.2 = [] := by cases hrc : r.2 with | nil => rfl | cons x xs => simp [hr2, hrc] at hcp
  exact (f3aFlatToItem_props w r).2.1.mpr hnil

private lemma f3a_filter_ge3_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (3 ≤ z.deg))).length =
    L.countP (fun z => decide (3 ≤ z.1)) := by
  induction L with | nil => rfl | cons r tl ih =>
    simp only [List.map_cons, List.filter_cons, List.countP_cons, f3aFlatToItem]
    by_cases h3 : 3 ≤ r.1 <;> simp [h3, ih]


theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hb4_f hc5_f hcL2_f _ hbd2t _ _ _ hcl4 hcase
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
  have hcL_eq : cF.getLastD (0, []) = cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega) := by
    have h := f3a_getLastD_eq cF (0, []) (by rw [hcFl]; clear * - hM4; omega); simpa [hcFl] using h
  have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop
  have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop
  have hBp := s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
  have hCp := s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
  have hbpw := s5Lex_to_deg_pw hbflex
  have hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 := by rw [hbH_eq] at hb4_f; simpa [bf, f3aFlatToItem] using hb4_f
  have hcf0 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by rw [hcH_eq] at hc5_f; simpa [cf, f3aFlatToItem] using hc5_f
  have hcL2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by rw [hcL_eq] at hcL2_f; simpa [cf, f3aFlatToItem] using hcL2_f
  have hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [] := f3a_n2_zero_of_flat false cF hcase.1
  have hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF + 1 := fun z hz h2 hne => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have pr := f3aFlatToItem_props true r
    have hrne : r.2 ≠ [] := fun h0 => hne (pr.2.1.mpr h0)
    have h1 := hbd2t r hr h2 hrne (by rw [hbH_eq, hcL_eq]; rw [hbH_eq] at hb4_f; rw [hcL_eq] at hcL2_f; clear * - hb4_f hcL2_f; omega)
    rw [hbH_eq] at h1
    have p0 := f3aFlatToItem_props true (bF[0]'(by clear * - hM4; omega))
    simp only [bf, List.getElem_map]; rw [pr.2.2.1, p0.2.2.1]; exact h1
  have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hblb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1
    · subst he; exact le_rfl
    · exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  have h_b_struct : (bf.filter (fun z => decide (z.deg = 4))).length ≤ 1 ∨ (∀ it ∈ bf, 3 ≤ it.deg) ∨
      ((∀ z ∈ bf, z.deg = 2 → z.ops ≠ []) ∧ (((cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 ∧
          (cf.filter (fun z => decide (3 ≤ z.deg))).length ≤ (bf.filter (fun z => decide (3 ≤ z.deg))).length) ∨
        ∀ it ∈ cf, it.deg = 3 → s5ItemO it = 0 → it.ops = [])) := by
    by_cases hxb3 : 3 ≤ (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
    · exact Or.inr (Or.inl (fun it hit => le_trans hxb3 (hblb it hit)))
    · have hxb2 : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg = 2 := by
        have := (hbf_all _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM4 hbfl; omega))).1; clear * - this hxb3; omega
      by_cases hb_tail_cl : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).ops = []
      · have hbL2_f : (bF.getLastD (0, [])).1 = 2 := by rw [hbL_eq]; simpa [bf, f3aFlatToItem] using hxb2
        have hbLnil_f : (bF.getLastD (0, [])).2 = [] := by
          rw [hbL_eq]; exact (f3aFlatToItem_props true _).2.1.mp (by simpa [bf] using hb_tail_cl)
        have hcLnil_f : (cF.getLastD (0, [])).2 = [] := by
          have h0 := hcf_2cl _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega)) hcL2
          rw [hcL_eq]; exact (f3aFlatToItem_props false _).2.1.mp (by simpa [cf] using h0)
        have hb1_lt4_f := hcl4 hbL2_f hbLnil_f hcLnil_f
        rw [f3a_tail_headD_eq1 bF (0, []) (by clear * - hM4; omega)] at hb1_lt4_f
        have hb1_lt4 : (bf[1]'(by clear * - hM4 hbfl; omega)).deg < 4 := by simpa [bf, f3aFlatToItem] using hb1_lt4_f
        left
        have hcard := card_fin_filter_eq_list_filter_length bf hbfl (fun z => decide (z.deg = 4))
        rw [← hcard]
        have hsub : univ.filter (fun i : Fin M => decide ((bf[i.val]'(hbfl.symm ▸ i.isLt)).deg = 4) = true) ⊆
            {⟨0, by clear * - hM4; omega⟩} := fun i hi => by
          rw [Finset.mem_singleton]; by_contra hi0
          have hi4 : (bf[i.val]'(hbfl.symm ▸ i.isLt)).deg = 4 := by simpa using (Finset.mem_filter.mp hi).2
          have hi1 : 1 ≤ i.val := by by_contra h; exact hi0 (Fin.ext (by dsimp only; clear * - h; omega))
          by_cases he : i.val = 1
          · simp only [he] at hi4; clear * - hi4 hb1_lt4; omega
          · have := list_pairwise_ge_getElem hbpw (i := 1) (j := i.val) (by clear * - hi1 he; omega) (by clear * - i hbfl; omega)
            clear * - this hi4 hb1_lt4; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hbf_d2_dirty : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] := fun z hz h2 => by
          rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
          have hd_tail : 1 ≤ (bf[M - 1]'(by clear * - hM4 hbfl; omega)).dF := by
            cases hxo : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).ops with
            | nil => exact absurd hxo hb_tail_cl
            | cons op rest =>
              have h1 := hBp.2.1 _ (List.getElem_mem _) op (by rw [hxo]; exact List.mem_cons_self)
              dsimp only [S5Item.dF]; rw [hxo]; simp [s5OpsDF, h1]
          have hd_ge : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).dF ≤ (bf[i]'hi).dF := by
            by_cases he : i = M - 1
            · subst he; exact le_rfl
            · have hlex := List.pairwise_iff_getElem.mp hbflex i (M - 1) hi (by clear * - hM4 hbfl; omega) (by clear * - hi he hbfl; omega)
              dsimp only [s5LexItems] at hlex; clear * - hlex h2 hxb2; omega
          intro hnil; have hd0 : (bf[i]'hi).dF = 0 := by simp [S5Item.dF, hnil, s5OpsDF]
          clear * - hd_tail hd_ge hd0; omega
        right; right; refine ⟨hbf_d2_dirty, ?_⟩
        by_cases hc0_5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5
        · left; refine ⟨by clear * - hc0_5; omega, ?_⟩
          rw [f3a_filter_ge3_eq_countP true bF, f3a_filter_ge3_eq_countP false cF]
          have hnot := hcase.2
          have hc5_eq : (cF.headD (0, [])).1 = 5 := by rw [hcH_eq]; simpa [cf, f3aFlatToItem] using hc0_5
          have hbL2_f : (bF.getLastD (0, [])).1 = 2 := by rw [hbL_eq]; simpa [bf, f3aFlatToItem] using hxb2
          have hbLne_f : (bF.getLastD (0, [])).2 ≠ [] := fun h0 => hb_tail_cl (by
            have h1 := (f3aFlatToItem_props true (bF[M - 1]'(by clear * - hM4; omega))).2.1.mpr (by rw [← hbL_eq]; exact h0)
            simpa [bf] using h1)
          by_contra hlt; exact hnot ⟨hc5_eq, hbL2_f, hbLne_f, by clear * - hlt; omega⟩
        · right; intro it hit h3 _; by_contra hne
          have := hcf_gap it hit hne; clear * - this hcf0 hc0_5 h3 hxb2; omega
  have hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
  have hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
  have hsumf' : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
  have hub_b' : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [hbfdf]; exact hubb
  have hub_c' : 3 + sr + s5ItemsU1 cf ≤ M + c₁ := by rw [hcfu1]; exact hubc
  have hsrc' : sr + 3 ≤ M + c₁ := by clear * - hub_c'; omega
  have hsrb' : sr + 3 ≤ M + b₁ := by clear * - hub_b'; omega
  have hk3O_0 : (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp
    intro _; have h1 := hCp.2.1 z hz; dsimp only [s5ItemO]
    have hf : z.ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] := by
      rw [List.filter_eq_nil_iff]; intro op hop; simp [h1 op hop]
    simp [hf]
  rcases s5_F3A_b4_cge5_clean2_loop M (b_hi := 0) (Dm := 1) bf cf le_rfl (by clear * - hM4; omega)
      hb1 hc1 le_rfl hbfl hcfl hbflex hcflex hbf_all hcf_all ⟨by clear * - hbf0; omega, by clear * - hbf0; omega⟩
      (by clear * - hcf0; omega) hBp.2.1 (fun it hit op hop => by have := hCp.2.1 it hit op hop; omega)
      hbf_d2t hcf_2cl hcf_gap (by omega) (Or.inl rfl) (Or.inl (Nat.zero_le _))
      (fun _ _ _ _ _ => Nat.zero_le _) (Or.inr (by clear * - hb1; omega)) h_b_struct
      (fun _ => by rw [hk3O_0]; clear * - hub_c'; omega) (fun _ => by rw [hk3O_0]; clear * - hub_b'; omega)
      hs1' hs2' hsrc' hsrb' hub_b' hub_c'
      (fun ⟨h3, _, _, _, _⟩ => by have := h3 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega)); clear * - this hbf0; omega)
      (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0; omega) with
    ⟨bf', cf', sr', Dm', b_hi', hM3', hcf'l, _, hDm1', hbf'lex, hcf'lex, hbf'all, hcf'all,
     hbf'0, hcf'0, hbf'op1, hcf'ops, hbf'd2t, hcf'2cl, hcf'gap, hDmle', hDcge', hbhiex', hb4hi',
     hCapb', hstruct', hubbO', hs1'', hs2'', hwm', hcm', hds', hdf', hsrc'', hsrb'', hubb'', hubc'',
     hna3', hnot33', hdone'⟩
  let M' := bf'.length
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by clear * - hsumf' hdf'; omega
  have hd' : p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf = p + q + t + sr' + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hds'; omega
  have hsol : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr' + s5ItemsDS bf' + s5ItemsDS cf') 1 ∧
      fullCycleType y = s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hterm : sr' ≤ s5DcapAll bf' cf' ∨ M' = 3
    · by_cases hlow : M' + 1 ≤ t ∧ M' ≤ p + q - 2
      · refine s5_realize_dmge3_cert_H2 hM3' bf' cf' rfl hcf'l hbf'all hcf'all hbf'op1 hd' ?_
        set n := M' - 3
        have hn3 : n + 3 = M' := by clear * - hM3'; omega
        let bi (i : Fin (n + 3)) : S5Item := bf'[i.val]'(by clear * - hn3 i; omega)
        let ci (i : Fin (n + 3)) : S5Item := cf'[i.val]'(by clear * - hcf'l hn3 i; omega)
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
        have hA_eq : (∑ i : Fin (n + 3), a i) = s5ItemsDF bf' := by rw [s5ItemsDF, list_sum_map_eq_fin_sum bf' hn3.symm]
        have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = s5ItemsDF cf' := by simp_rw [hO_sum]; rw [s5ItemsDF, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn3.symm)]
        have hU1_eq : (∑ i : Fin (n + 3), (O i).count 1) = s5ItemsU1 cf' := by simp_rw [hO_u1]; rw [s5ItemsU1, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn3.symm)]
        have hSB_eq : (∑ i : Fin (n + 3), B i) = (bf'.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum bf' hn3.symm]
        have hSC_eq : (∑ i : Fin (n + 3), C i) = (cf'.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum cf' (hcf'l.trans hn3.symm)]
        have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = s5DcapAll bf' cf' := by
          have h1 := s5DcapAll_add_one_eq bf' cf' (by clear * - hM3'; omega) rfl hcf'l hbf'0.1 hcf'0
          have h2 : (((bf'.map (fun it => it.deg - 2)).zip (cf'.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
              ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
            rw [← List.sum_ofFn]; congr 1
            apply List.ext_getElem (by simp [M', hcf'l, hn3]); intro i hi _
            simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
          rw [h2] at h1; clear * - h1; omega
        dsimp only [H3] at hH3
        specialize hH3 n p q t sr' b₁ c₁ Dm' b_hi' B C a O
        simp only [hn3] at hH3
        exact hH3 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hDm1'
          (fun i => ⟨(hbf'all _ (List.getElem_mem _)).1, (hcf'all _ (List.getElem_mem _)).1, fun x hx => by
            rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hcf'ops _ (List.getElem_mem _) op hop⟩)
          hbf'0.1 hbf'0.2 hcf'0
          (fun i j hij => ⟨List.pairwise_iff_getElem.mp hbf'lex i.val j.val (by clear * - hn3 i; omega) (by clear * - hn3 j; omega) hij,
            by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hcf'lex i.val j.val (by clear * - hcf'l hn3 i; omega) (by clear * - hcf'l hn3 j; omega) hij⟩)
          (fun i h2 => by
            by_cases hnil : (bi i).ops = []
            · exact Or.inl (by dsimp only [a, S5Item.dF]; rw [hnil]; rfl)
            · exact Or.inr (hbf'd2t _ (List.getElem_mem _) h2 hnil))
          (fun i h2 => by dsimp only [O, C, ci] at h2 ⊢; simp [hcf'2cl _ (List.getElem_mem _) h2])
          (fun i hne => by
            have hne' : (ci i).ops ≠ [] := fun h0 => hne (by simp [O, h0])
            simpa [B, C, bi, ci, Fin.last, show n + 2 = M' - 1 by clear * - hn3; omega] using hcf'gap _ (List.getElem_mem _) hne')
          hDmle' (by rcases hDcge' with h1 | h2; exact Or.inl h1; exact Or.inr (by rw [hU1_eq, hF_eq]; exact h2))
          (by
            rcases hbhiex' with h0 | ⟨hall3, hcnt3⟩
            · exact Or.inl h0
            · refine Or.inr ⟨fun i hi3 => hall3 _ (List.getElem_mem _) hi3, ?_⟩
              have hcard := card_fin_filter_eq_list_filter_length bf' hn3.symm (fun z => decide (z.deg = 3))
              rw [← hcard] at hcnt3
              simpa [B, bi, decide_eq_true_eq] using hcnt3)
          (by
            rcases hCapb' with ⟨w1, w2, hne, h31, h32, hd1, hd2⟩ | hb1ok
            · let eM : Fin M' ≃ Fin (n + 3) := finCongr hn3.symm
              exact Or.inl ⟨eM w1, eM w2, fun h => hne (eM.injective h), h31, h32, hd1, hd2⟩
            · exact Or.inr hb1ok)
          (by rw [hSB_eq]; exact hs1'') (by rw [hSB_eq, hSC_eq]; exact hs2'') (by rw [hA_eq, hF_eq]; exact hsum_f')
          hsrc'' (by rw [hA_eq]; exact hubb'')
          (fun ⟨hsr', hb1', hc1', hall⟩ => hna3' ⟨fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, hn3.symm ▸ hi⟩).1,
            fun it hit => by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, (hcf'l.trans hn3.symm) ▸ hi⟩).2, hsr', hb1', hc1'⟩)
          (by rw [hA_eq, hF_eq]; exact hnot33') (by rw [hdc_eq]; exact hterm)
      · exact s5_originA_hi_regime_close hM3' hp2 hpq hq3 hqt hlow hb1 hc1 bf' cf' rfl hcf'l
          hbf'lex hcf'lex hbf'all hbf'0.1 hcf'all hcf'0 hnot33' hs1'' hs2'' hsum_f' hsrc'' hsrb'' hterm hd'
    · push Not at hterm
      have hM4' : 4 ≤ M' := by clear * - hM3' hterm; omega
      have hbpw' := s5Lex_to_deg_pw hbf'lex
      have hcpw' := s5Lex_to_deg_pw hcf'lex
      have hcf'0_3 : (cf'[0]'(by clear * - hM4' hcf'l; omega)).deg = 3 := by
        rcases hdone' with h | h | h
        · exact absurd h hterm.2
        · exact absurd h (not_le_of_gt hterm.1)
        · exact h
      have hbrng' : ∀ it ∈ bf', 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => ⟨(hbf'all it hit).1, by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        cases i with | zero => exact hbf'0.2 | succ j => have := list_pairwise_ge_getElem hbpw' (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf'0; omega⟩
      have hcrng' : ∀ it ∈ cf', 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => ⟨(hcf'all it hit).1, by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        cases i with | zero => clear * - hcf'0_3; omega | succ j => have := list_pairwise_ge_getElem hcpw' (i := 0) (j := j + 1) (by omega) hi; clear * - this hcf'0_3; omega⟩
      have hdcap' := s5_b4_dcap_eq bf' cf' (by clear * - hM4'; omega) rfl hcf'l hbpw' hcpw' hbrng' (fun it hit => (hcrng' it hit).1) hbf'0.1 hcf'0
      have hk4z : (cf'.filter (fun z => decide (4 ≤ z.deg))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp; have := (hcrng' z hz).2; omega
      have hk3_eq : (cf'.filter (fun z => decide (3 ≤ z.deg))).length = 1 + sr' + b₁ := by
        have h : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 3) →
            (L.map S5Item.deg).sum = 2 * L.length + (L.filter (fun z => decide (3 ≤ z.deg))).length := by
          intro L hL; induction L with | nil => simp | cons x r ih =>
            have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
            by_cases h3 : 3 ≤ x.deg <;> (simp [h3]; clear * - hx h3 ihr; omega)
        have := h cf' hcrng'; clear * - this hs1'' hs2'' hcf'l; omega
      have ha_split' : (bf'.filter (fun z => decide (z.deg = 4))).length + (bf'.filter (fun z => decide (z.deg = 3))).length =
          (bf'.filter (fun z => decide (3 ≤ z.deg))).length ∧
          (bf'.filter (fun z => decide (3 ≤ z.deg))).length + (bf'.filter (fun z => decide (z.deg = 2))).length = M' ∧
          2 * (bf'.filter (fun z => decide (z.deg = 4))).length + (bf'.filter (fun z => decide (z.deg = 3))).length = 1 + sr' + c₁ := by
        have h : ∀ (L : List S5Item), (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
            (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length = (L.filter (fun z => decide (3 ≤ z.deg))).length ∧
            (L.filter (fun z => decide (3 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
            (L.map S5Item.deg).sum = 2 * L.length + 2 * (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
          intro L hL; induction L with | nil => simp | cons x r ih =>
            have hx := hL x (by simp); rcases ih (fun z hz => hL z (by simp [hz])) with ⟨h1, h2, h3⟩
            simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
            rcases (show x.deg = 4 ∨ x.deg = 3 ∨ x.deg = 2 by clear * - hx; omega) with h | h | h <;> (simp [h]; clear * - h1 h2 h3; omega)
        rcases h bf' hbrng' with ⟨h1, h2, h3⟩; exact ⟨h1, h2, by clear * - h3 hs1''; omega⟩
      have ha4_ge2 : 2 ≤ (bf'.filter (fun z => decide (z.deg = 4))).length := by
        clear * - hdcap' hterm hk4z hk3_eq ha_split' hb1 hc1; omega
      have hbf'0_4 : (bf'[0]'(by clear * - hM4'; omega)).deg = 4 := by
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (by clear * - ha4_ge2; omega : 0 < (bf'.filter (fun z => decide (z.deg = 4))).length)) with ⟨w, hw⟩
        have hw4 : w.deg = 4 := by simpa using (List.mem_filter.mp hw).2
        rcases List.getElem_of_mem (List.mem_filter.mp hw).1 with ⟨k, hk, rfl⟩
        cases k with | zero => exact hw4 | succ m => have := list_pairwise_ge_getElem hbpw' (i := 0) (j := m + 1) (by omega) hk; clear * - this hw4 hbf'0; omega
      have hdir_cl3 : (∀ z ∈ bf', z.deg = 2 → z.ops ≠ []) ∧ (∀ it ∈ cf', it.deg = 3 → s5ItemO it = 0 → it.ops = []) := by
        rcases hstruct' with ha41 | hge3 | ⟨hdir, hle5_or⟩
        · exfalso; clear * - ha41 ha4_ge2; omega
        · exfalso
          have ha2z : (bf'.filter (fun z => decide (z.deg = 2))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp; have := hge3 z hz; omega
          have hk3_leM : (cf'.filter (fun z => decide (3 ≤ z.deg))).length ≤ M' := by
            have := List.length_filter_le (fun z => decide (3 ≤ z.deg)) cf'; clear * - this hcf'l; omega
          clear * - hdcap' hterm hk4z hk3_eq hk3_leM ha_split' ha2z hb1; omega
        · rcases hle5_or with ⟨_, hkle⟩ | h3cl
          · exfalso; clear * - hdcap' hterm hk4z hk3_eq hkle hb1; omega
          · exact ⟨hdir, h3cl⟩
      set n := M' - 4
      have hn4 : n + 4 = M' := by clear * - hM4'; omega
      let it (r : Bool) (i : Fin (n + 4)) : S5Item :=
        if r then bf'[i.val]'(by clear * - hn4 i; omega) else cf'[i.val]'(by clear * - hcf'l hn4 i; omega)
      let D (r : Bool) (i : Fin (n + 4)) : ℕ := (it r i).deg
      let E (r : Bool) (i : Fin (n + 4)) : List (Bool × ℕ × ℕ) := s5OpsEnc r (it r i).ops
      have hit_v : ∀ r i, (it r i).valid r := fun r i => by cases r; exact hcf'all _ (List.getElem_mem _); exact hbf'all _ (List.getElem_mem _)
      have hit_le : ∀ r i, ∀ op ∈ (it r i).ops, s5OpDF op ≤ Dm' := fun r i op hop => by
        cases r
        · exact (hcf'ops _ (List.getElem_mem _) op hop).2
        · have := hbf'op1 _ (List.getElem_mem _) op hop; clear * - this hDm1'; omega
      have hev : ∀ r i, (E r i).foldl (s5EvStepU Dm') [] =
          [(r, (it r i).dF, (it r i).u1, (it r i).ds, if r then (it r i).dbw else (it r i).dbc, (it r i).bExt, (it r i).cExt)] :=
        fun r i => s5OpsEnc_evalU Dm' r (it r i).ops (hit_v r i).2 (hit_le r i)
      dsimp only [H4] at hH4
      let P_H4 (f : List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ) → Bool × ℕ × ℕ → List (Bool × ℕ × ℕ × ℕ × ℕ × Multiset ℕ × Multiset ℕ)) : Prop :=
        let g r i := ((E r i).foldl f []).headD (false, 0, 0, 0, 0, 0, 0)
        let dS := ∑ r, ∑ i, (g r i).2.2.2.1; let dF := ∑ r, ∑ i, (g r i).2.1
        2 ≤ p → p ≤ q → 3 ≤ q → q ≤ t → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm' →
        (∀ r i, 2 ≤ D r i ∧ ((E r i).foldl f []).length = 1 ∧ (g r i).1 = r) →
        (∀ r (i j : Fin (n + 4)), i < j → D r i > D r j ∨ D r i = D r j ∧ (g r i).2.1 ≥ (g r j).2.1) →
        D true 0 = 4 → D false 0 = 3 → (∑ i, min (D true i - 2) (D false i - 2)) - 1 < sr' →
        (∀ i, (g true i).2.2.1 = (g true i).2.1) → (∀ i, D false i = 2 → (g false i).2.1 = 0) →
        (∀ i, D true i = 2 → 0 < (g true i).2.1 ∧ (g true i).2.1 ≤ (g true 0).2.1 + 1) →
        (∀ i, D true i = 4 → Dm' - 2 ≤ (g true i).2.1) →
        (∀ i, D false i = 3 → (g false i).2.2.1 = (g false i).2.1 → (g false i).2.1 = 0) →
        (∑ i, D true i) = 2 * (n + 4) + 1 + sr' + c₁ → (∑ i, D true i) + b₁ = (∑ i, D false i) + c₁ →
        p + q + t = 2 * (n + 4) + 1 + dF + b₁ + c₁ →
        3 + sr' + (univ.filter (fun i => (g false i).2.2.1 < (g false i).2.1)).card + (∑ i, (g true i).2.1) ≤ (n + 4) + b₁ →
        3 + sr' + (∑ i, (g false i).2.2.1) ≤ (n + 4) + c₁ →
        ∃ x y z : Perm (Fin (p + q + t + sr' + dS)),
          fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr' + dS) 1 ∧
          fullCycleType y = (List.ofFn (fun i => D true i + (g true i).2.2.2.2.1) : Multiset ℕ) + (∑ r, ∑ i, (g r i).2.2.2.2.2.1) + replicate b₁ 1 ∧
          fullCycleType z = (List.ofFn (fun i => D false i + (g false i).2.2.2.2.1) : Multiset ℕ) + (∑ r, ∑ i, (g r i).2.2.2.2.2.2) + replicate c₁ 1 ∧
          x * y * z = 1 ∧ Transitive x y z
      have hH4' : P_H4 (s5EvStepU Dm') := by
        have htr : ∀ f, f = s5EvStepU Dm' → P_H4 f → P_H4 (s5EvStepU Dm') := fun f hf => by subst hf; exact id
        refine htr _ ?_ (hH4 n p q t sr' b₁ c₁ Dm' D E)
        funext st c
        rcases c with ⟨b, _ | x, _ | y⟩ <;>
        rcases st with _ | ⟨⟨_, _, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _, _⟩, _ | ⟨⟨_, _, _, _, _, _, _⟩, tl⟩⟩⟩ <;>
        rfl
      dsimp only [P_H4] at hH4'
      simp only [hev, List.length_singleton, List.headD_cons, true_and] at hH4'
      have hds_eq : (∑ r : Bool, ∑ i : Fin (n + 4), (it r i).ds) = s5ItemsDS bf' + s5ItemsDS cf' := by
        rw [Fintype.sum_bool, s5ItemsDS, s5ItemsDS, list_sum_map_eq_fin_sum bf' hn4.symm, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn4.symm)]; rfl
      have hdf_eq : (∑ r : Bool, ∑ i : Fin (n + 4), (it r i).dF) = s5ItemsDF bf' + s5ItemsDF cf' := by
        rw [Fintype.sum_bool, s5ItemsDF, s5ItemsDF, list_sum_map_eq_fin_sum bf' hn4.symm, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn4.symm)]; rfl
      have hsb_eq : (∑ i : Fin (n + 4), D true i) = (bf'.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum bf' hn4.symm]; rfl
      have hsc_eq : (∑ i : Fin (n + 4), D false i) = (cf'.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum cf' (hcf'l.trans hn4.symm)]; rfl
      have hbf_df_eq : (∑ i : Fin (n + 4), (it true i).dF) = s5ItemsDF bf' := by rw [s5ItemsDF, list_sum_map_eq_fin_sum bf' hn4.symm]; rfl
      have hcf_u1_eq : (∑ i : Fin (n + 4), (it false i).u1) = s5ItemsU1 cf' := by rw [s5ItemsU1, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn4.symm)]; rfl
      have hdc_eq : (∑ i : Fin (n + 4), min (D true i - 2) (D false i - 2)) - 1 = s5DcapAll bf' cf' := by
        have h1 := s5DcapAll_add_one_eq bf' cf' (by clear * - hM4'; omega) rfl hcf'l hbf'0.1 hcf'0
        have h2 : (((bf'.map (fun it => it.deg - 2)).zip (cf'.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin (n + 4), min (D true i - 2) (D false i - 2) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [M', hcf'l, hn4]); intro i hi _
          simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, D, it, ite_true, Bool.false_eq_true, ite_false]
        rw [h2] at h1; clear * - h1; omega
      have hsp_cf : ∀ it ∈ cf', it.dF = it.u1 + s5ItemO it := fun z hz => s5Item_dF_eq_u1_add_O z (fun op hop => (hcf'ops z hz op hop).1)
      have hO_card_eq : (univ.filter (fun i : Fin (n + 4) => (it false i).u1 < (it false i).dF)).card =
          (cf'.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length := by
        have h1 := card_fin_filter_eq_list_filter_length cf' (hcf'l.trans hn4.symm) (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))
        rw [← h1]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        have hsp := hsp_cf _ (List.getElem_mem (l := cf') (n := i.val) (by clear * - hcf'l hn4 i; omega))
        have hcr := hcrng' _ (List.getElem_mem (l := cf') (n := i.val) (by clear * - hcf'l hn4 i; omega))
        constructor
        · intro hlt; refine ⟨?_, by dsimp only [it] at hlt; simp only [Bool.false_eq_true, ↓reduceIte] at hlt; clear * - hlt hsp; omega⟩
          by_contra hne3; have h2 : (cf'[i.val]'(by clear * - hcf'l hn4 i; omega)).deg = 2 := by clear * - hcr hne3; omega
          have h0 : (cf'[i.val]'(by clear * - hcf'l hn4 i; omega)).ops = [] := hcf'2cl _ (List.getElem_mem _) h2
          dsimp only [it] at hlt; simp only [Bool.false_eq_true, ↓reduceIte, S5Item.dF, S5Item.u1, s5ItemU1, h0, s5OpsDF] at hlt; simp at hlt
        · intro ⟨_, hOp⟩; dsimp only [it]; simp only [Bool.false_eq_true, ↓reduceIte]; clear * - hOp hsp; omega
      rcases hH4' hp2 hpq hq3 hqt hb1 hc1 hDm1'
          (fun r i => ⟨(hit_v r i).1, trivial⟩)
          (fun r i j hij => by
            cases r
            · exact List.pairwise_iff_getElem.mp hcf'lex i.val j.val (by clear * - hcf'l hn4 i; omega) (by clear * - hcf'l hn4 j; omega) hij
            · exact List.pairwise_iff_getElem.mp hbf'lex i.val j.val (by clear * - hn4 i; omega) (by clear * - hn4 j; omega) hij)
          hbf'0_4 hcf'0_3 (by rw [hdc_eq]; exact hterm.1)
          (fun i => s5_item_op1_u1_eq_dF _ (hbf'op1 _ (List.getElem_mem _)))
          (fun i h2 => by simp [it, S5Item.dF, hcf'2cl _ (List.getElem_mem _) h2, s5OpsDF])
          (fun i h2 => by
            have hne := hdir_cl3.1 _ (List.getElem_mem (l := bf') (n := i.val) (by clear * - hn4 i; omega)) h2
            refine ⟨?_, hbf'd2t _ (List.getElem_mem _) h2 hne⟩
            cases hxo : (bf'[i.val]'(by clear * - hn4 i; omega)).ops with
            | nil => exact absurd hxo hne
            | cons op rest =>
              have h1 := hbf'op1 _ (List.getElem_mem _) op (by rw [hxo]; exact List.mem_cons_self)
              dsimp only [it, S5Item.dF]; simp only [↓reduceIte, hxo, s5OpsDF, h1]; omega)
          (fun i h4 => by
            have := hb4hi' (Or.inl hcf'0_3) ha4_ge2 _ (List.getElem_mem (l := bf') (n := i.val) (by clear * - hn4 i; omega)) h4
            dsimp only [it]; simp only [↓reduceIte]; clear * - this hDmle'; omega)
          (fun i h3 heq => by
            have hsp := hsp_cf _ (List.getElem_mem (l := cf') (n := i.val) (by clear * - hcf'l hn4 i; omega))
            have hO0 : s5ItemO (cf'[i.val]'(by clear * - hcf'l hn4 i; omega)) = 0 := by
              dsimp only [it] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq; clear * - hsp heq; omega
            have hnil := hdir_cl3.2 _ (List.getElem_mem _) h3 hO0
            dsimp only [it, S5Item.dF]; simp [hnil, s5OpsDF])
          (by rw [hsb_eq, hn4]; exact hs1'') (by rw [hsb_eq, hsc_eq]; exact hs2'') (by rw [hdf_eq, hn4]; clear * - hsum_f'; omega)
          (by rw [hO_card_eq, hbf_df_eq, hn4]; exact hubbO' (Or.inl hcf'0_3))
          (by rw [hcf_u1_eq, hn4]; exact hubc'') with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      have hdim : p + q + t + sr' + (∑ r : Bool, ∑ i : Fin (n + 4), ((E r i).foldl (s5EvStepU Dm') [] |>.headD (false, 0, 0, 0, 0, 0, 0)).2.2.2.1) =
          p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf := by
        simp only [hev, List.headD_cons]; rw [hds_eq]; clear * - hd'; omega
      generalize hd_tot : p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf = d_tot at hdim ⊢
      subst hdim
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hx, hds_eq, add_assoc]
      · rw [hy, Fintype.sum_bool]
        have h1 : (List.ofFn (fun i : Fin (n + 4) => D true i + (if True then (it true i).dbw else (it true i).dbc)) : Multiset ℕ) = s5ItemsWMs bf' := by
          simp only [↓reduceIte]; rw [s5ItemsWMs, list_coe_map_eq_ofFn bf' hn4.symm]; rfl
        have h2 : (∑ i : Fin (n + 4), (it true i).bExt) = s5ItemsBExt bf' := by rw [s5ItemsBExt, list_sum_map_eq_fin_sum bf' hn4.symm]; rfl
        have h3 : (∑ i : Fin (n + 4), (it false i).bExt) = s5ItemsBExt cf' := by rw [s5ItemsBExt, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn4.symm)]; rfl
        rw [h1, h2, h3, ← add_assoc]
      · rw [hz, Fintype.sum_bool]
        have h1 : (List.ofFn (fun i : Fin (n + 4) => D false i + (if false = true then (it false i).dbw else (it false i).dbc)) : Multiset ℕ) = s5ItemsCMs cf' := by
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [s5ItemsCMs, list_coe_map_eq_ofFn cf' (hcf'l.trans hn4.symm)]; rfl
        have h2 : (∑ i : Fin (n + 4), (it true i).cExt) = s5ItemsCExt bf' := by rw [s5ItemsCExt, list_sum_map_eq_fin_sum bf' hn4.symm]; rfl
        have h3 : (∑ i : Fin (n + 4), (it false i).cExt) = s5ItemsCExt cf' := by rw [s5ItemsCExt, list_sum_map_eq_fin_sum cf' (hcf'l.trans hn4.symm)]; rfl
        rw [h1, h2, h3, ← add_assoc]
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩
  rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
  exact hres


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1
