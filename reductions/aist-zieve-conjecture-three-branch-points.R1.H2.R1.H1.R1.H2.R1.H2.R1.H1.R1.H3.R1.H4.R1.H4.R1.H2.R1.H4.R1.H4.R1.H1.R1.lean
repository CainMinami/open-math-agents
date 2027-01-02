import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H4.R1.H1 (fam3_33 / 33_43) Universal Reduction

Reduces the F3-A Family III 33 / 33_43_bgt6 / 33_43_cgt6 branch to the three universal F3-A leaves (HI, DM2, THETA).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1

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


private lemma s5_fam3_pw_ge_getElem_le {L : List ℕ}
    (hpw : List.Pairwise (· ≥ ·) L) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[j]'hj ≤ L[i]'(lt_of_le_of_lt hij hj) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i j (lt_trans hlt hj) hj hlt


private lemma s5_fam3_itemO_cons_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemO ⟨d, op :: ops⟩ = s5ItemO ⟨d, ops⟩ + s5OpDF op := by
  simp only [s5ItemO, List.filter_cons, decide_eq_true_eq, if_pos h2, List.map_cons, List.sum_cons]; omega


private lemma s5_fam3_itemU1_cons_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemU1 ⟨d, op :: ops⟩ = s5ItemU1 ⟨d, ops⟩ := by
  simp only [s5ItemU1, List.filter_cons, decide_eq_true_eq, if_neg (show ¬ (s5OpDF op = 1) by omega)]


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


private lemma s5_fam3_exists_three_idx {M : ℕ} (L : List S5Item) (hL : L.length = M)
    (P : S5Item → Prop) [DecidablePred P]
    (h3 : 3 ≤ (L.filter (fun z => decide (P z))).length) :
    ∃ i j k : Fin M, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      P (L[i.val]'(by clear * - i hL; omega)) ∧
      P (L[j.val]'(by clear * - j hL; omega)) ∧
      P (L[k.val]'(by clear * - k hL; omega)) := by
  let S : Finset (Fin M) := Finset.univ.filter (fun i => P (L[i.val]'(by clear * - i hL; omega)))
  have hcard : S.card = (L.filter (fun z => decide (P z))).length := by
    rw [s5_fam3_filter_len_eq_sum L hL P, Finset.card_filter]
  have h2 : 1 < S.card := by omega
  rcases Finset.one_lt_card.mp h2 with ⟨i, hi, j, hj, hij⟩
  have hrem : (S.erase i |>.erase j).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have h2' : ((S.erase i).erase j).card = (S.erase i).card - 1 := Finset.card_erase_of_mem hj'
    clear * - hcard h3 h1 h2'; omega
  rcases hrem with ⟨k, hk⟩
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hk1 := Finset.mem_erase.mp (Finset.mem_erase.mp hk).2
  exact ⟨i, j, k, hij, hk1.1.symm, hkj.symm,
    (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk1.2).2⟩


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


private lemma s5_F3A_ge5_fam3_33_loop :
    ∀ (k : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item),
      M ≤ k → (hM3 : 3 ≤ M) → 4 ≤ b₁ → 4 ≤ c₁ → b₁ ≤ c₁ → 1 ≤ Dm → Dm ≤ 2 →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 3 ≤ it.deg ∧ it.deg ≤ 6) →
      (∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 6) →
      3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      (∀ z ∈ c, z.deg = 2 → z.u1 = 0 ∧ z.dF = 2 ∧ 0 < s5ItemO z) →
      (0 < (c.filter (fun z => decide (z.deg = 2))).length → ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ 4) →
      (1 ≤ s5ItemsDF c ∨ 5 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b + 2 * (c.filter (fun z => decide (z.deg = 2))).length ≤ M + b₁ →
      3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length +
        (c.filter (fun z => decide (z.deg = 2))).length ≤ M + c₁ →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧ Dmf ≤ 2 ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) ∧
        (∀ z ∈ cf, z.deg = 2 → z.dF = 2) ∧
        (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k; induction k with
  | zero => intro M _ _ _ _ b _ hMk hM3; exfalso; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 hbc hDm1 hDm2 hbl hcl hblex hclex hb_all hc_all
      hb_rng hc_rng hc0 hb_op1 hc_ops hc_d2 hk2_c0 hcdf5 hs1 hs2 hsrc hsrb hub_b2 hub_c2
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · refine ⟨b, c, sr, Dm, by rw [hbl]; exact hM3, by rw [hbl, hcl], by rw [hbl], hDm1, hDm2,
        hblex, hclex, hb_all, hc_all, fun it hit => (hb_rng it hit).1, by simpa only [hcl] using hc0, hb_op1, hc_ops,
        fun z hz h2 => (hc_d2 z hz h2).2.1, by simpa only [hbl] using hcdf5, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl,
        by rw [hbl], by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; omega
      have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_rng it hit).1
      rcases s5_fam3_AB_sums b c hM4 hbl hcl hb2 hc2
          (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; omega)
          hc0 hs1 hs2 with ⟨hAsum, hBsum, _, _⟩
      let k2 := (c.filter (fun z => decide (z.deg = 2))).length
      let kO := (c.filter (fun z => decide (0 < s5ItemO z))).length
      have hk2_sum : (k2 : ℤ) = ∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (1 : ℤ) else 0 := by
        dsimp only [k2]; rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 2)]; push_cast
        apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
      have hB2_ge : (4 : ℤ) + (s5ItemsDF b : ℤ) ≤
          ∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
            if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) := by
        have h2k : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) = 2 * (k2 : ℤ) := by
          rw [hk2_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
        rw [Finset.sum_sub_distrib, hBsum, h2k]; dsimp only [k2] at *; omega
      rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hB2_ge) with ⟨i2, hi2⟩
      have hbi2_rng := hb_rng _ (List.getElem_mem (l := b) (n := i2.val) (by clear * - i2 hbl; omega))
      have hci2_rng := hc_rng _ (List.getElem_mem (l := c) (n := i2.val) (by clear * - i2 hcl; omega))
      have hi2_cases : ((b[i2.val]'(by clear * - i2 hbl; omega)).deg = 4 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 6) ∨
          ((b[i2.val]'(by clear * - i2 hbl; omega)).deg = 3 ∧ 4 ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg) := by
        split_ifs at hi2 with hif <;> (clear * - hbi2_rng hci2_rng hi2 hif; omega)
      -- Helper: sum of (b[i] - c[i]) = c1 - b1 >= 0
      have hdiff_bc : ((c₁ : ℤ) - (b₁ : ℤ)) =
          ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - (((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ)) := by
        have hsb : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ)) = ((b.map S5Item.deg).sum : ℤ) := by
          have : (b.map S5Item.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
          rw [this]; push_cast; rfl
        have hsc : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ)) = ((c.map S5Item.deg).sum : ℤ) := by
          have : (c.map S5Item.deg).sum = ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
          rw [this]; push_cast; rfl
        rw [Finset.sum_sub_distrib, hsb, hsc]; omega
      -- Helper: dirty count in b <= s5ItemsDF b, and dirty count of deg=D (D!=2) in c <= s5ItemsU1 c + (kO - k2)
      have hb_dirty_le : ∀ D, (b.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length ≤ s5ItemsDF b := fun D => by
        have haux : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1) →
            (L.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length ≤ s5ItemsDF L := by
          intro L hL; induction L with | nil => simp [s5ItemsDF] | cons a r ihr =>
            have ihr' := ihr (fun x hx => hL x (by simp [hx]))
            dsimp only [s5ItemsDF] at ihr' ⊢; simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
            by_cases h1 : a.deg = D ∧ a.ops ≠ []
            · rw [if_pos h1, List.length_cons]
              cases hop : a.ops with | nil => exact absurd hop h1.2 | cons q qr =>
                have hq := hL a (by simp) q (by rw [hop]; simp)
                have : 1 ≤ a.dF := by simp [S5Item.dF, s5OpsDF, hop, hq]
                clear * - this ihr'; omega
            · rw [if_neg h1]; clear * - ihr'; omega
        exact haux b hb_op1
      have hc_dirty_le : ∀ D, D ≠ 2 →
          (c.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length + k2 ≤ s5ItemsU1 c + kO := fun D hD2 => by
        have haux : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
            (∀ z ∈ L, z.deg = 2 → 0 < s5ItemO z) →
            (L.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length +
              (L.filter (fun z => decide (z.deg = 2))).length ≤
              s5ItemsU1 L + (L.filter (fun z => decide (0 < s5ItemO z))).length := by
          intro L hL hL2; induction L with | nil => simp [s5ItemsU1] | cons a r ihr =>
            have ihr' := ihr (fun x hx => hL x (by simp [hx])) (fun x hx => hL2 x (by simp [hx]))
            dsimp only [s5ItemsU1] at ihr' ⊢; simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
            by_cases ha2 : a.deg = 2
            · have haO := hL2 a (by simp) ha2
              have haD : ¬ (a.deg = D ∧ a.ops ≠ []) := fun h => hD2 (by clear * - h ha2; omega)
              rw [if_neg haD, if_pos ha2, if_pos haO, List.length_cons, List.length_cons]; clear * - ihr'; omega
            · rw [if_neg ha2]
              by_cases h1 : a.deg = D ∧ a.ops ≠ []
              · rw [if_pos h1, List.length_cons]
                by_cases hO : 0 < s5ItemO a
                · rw [if_pos hO, List.length_cons]; clear * - ihr'; omega
                · rw [if_neg hO]
                  have hsp := s5Item_dF_eq_u1_add_O a (hL a (by simp))
                  have hdf1 : 1 ≤ a.dF := by
                    cases hop : a.ops with | nil => exact absurd hop h1.2 | cons q qr =>
                      have hq := hL a (by simp) q (by rw [hop]; simp)
                      simp [S5Item.dF, s5OpsDF, hop]; omega
                  have hu1 : 1 ≤ a.u1 := by clear * - hsp hdf1 hO; omega
                  dsimp only [S5Item.u1] at hu1; clear * - hu1 ihr'; omega
              · rw [if_neg h1]; split_ifs <;> ((try simp only [List.length_cons]); clear * - ihr'; omega)
        exact haux c (fun it hit op hop => (hc_ops it hit op hop).1) (fun z hz h2 => (hc_d2 z hz h2).2.2)
      -- Split helper for filter count of clean items: clean + dirty = total
      have hfilt_split : ∀ (L : List S5Item) (D : ℕ),
          (L.filter (fun z => decide (z.deg = D ∧ z.ops = []))).length +
          (L.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length =
          (L.filter (fun z => decide (z.deg = D))).length := fun L D => by
        induction L with | nil => simp | cons a r ihr =>
          simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
          by_cases hD : a.deg = D <;> by_cases hnil : a.ops = [] <;>
            simp only [hD, hnil, not_true_eq_false, not_false_eq_true,
              and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
      -- Helper to close a step once we pick clean bj (deg >= 4), clean cj, host hc!
      have hdo_step : ∀ (jb kb hc jc : Fin M),
          kb ≠ jb → jc ≠ hc →
          (b[jb.val]'(by clear * - jb hbl; omega)).ops = [] →
          ((c)[jc.val]'(by clear * - jc hcl; omega)).ops = [] →
          4 ≤ (b[jb.val]'(by clear * - jb hbl; omega)).deg →
          ((c)[jc.val]'(by clear * - jc hcl; omega)).deg < (b[jb.val]'(by clear * - jb hbl; omega)).deg →
          2 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg -
            ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) →
          (3 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg -
            ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) ∨
            (((c)[hc.val]'(by clear * - hc hcl; omega)).ops = [] ∧
              (b[jb.val]'(by clear * - jb hbl; omega)).deg = 6 ∧
              ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 4 ∧
              ∃ kc : Fin M, kc ≠ hc ∧ kc ≠ jc ∧ 3 ≤ ((c)[kc.val]'(by clear * - kc hcl; omega)).deg)) →
          ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length) (hcf_l : cf.length = bf.length),
            bf.length ≤ M ∧ 1 ≤ Dmf ∧ Dmf ≤ 2 ∧
            List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
            (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
            (∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ (cf[0]'(by clear * - hbf3 hcf_l; omega)).deg ∧
            (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
            (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) ∧
            (∀ z ∈ cf, z.deg = 2 → z.dF = 2) ∧
            (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
            (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
            (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
            s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
            s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
            srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
            (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
            srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
            (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
        intro jb kb hc jc hkb_ne hjc_ne hjb_cl hjc_cl hjb4 hlt hc0'2 hc0'3_or
        have hsr_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := by
          have hbj6 := (hb_rng _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))).2
          have h1 : 3 ≤ s5DcapAll b c ∨ 4 ≤ sr := by
            have hsum_b : 3 * M ≤ (b.map S5Item.deg).sum := by
              have hof : (b.map S5Item.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
              rw [hof, show 3 * M = ∑ _ : Fin M, 3 by simp [mul_comm]]
              exact Finset.sum_le_sum (fun i _ => (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1)
            by_cases hk2_0 : k2 = 0
            · left
              have hc3' : ∀ it ∈ c, 3 ≤ it.deg := fun it hit => by
                have h2 := (hc_rng it hit).1; by_contra hlt3
                have heq2 : it.deg = 2 := by omega
                have hm : it ∈ c.filter (fun z => decide (z.deg = 2)) := List.mem_filter.mpr ⟨hit, by simp [heq2]⟩
                exact List.ne_nil_of_mem hm (List.length_eq_zero_iff.mp hk2_0)
              have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl
                (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; omega) hc0
              have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
                  (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
                rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
              have hge : M ≤ s5DcapAll b c + 1 := by
                have hM1 : M = ∑ _ : Fin M, 1 := by simp
                rw [← hzip]; conv_lhs => rw [hM1]
                exact Finset.sum_le_sum (fun i _ => by
                  have h1 := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1
                  have h2 := hc3' _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
                  clear * - h1 h2; omega)
              clear * - hge hM4; omega
            · right
              -- k2 >= 1 => i2 has b[i2] = 3, c[i2] = 4, and from hub_b2: k2 <= M - 4 (in fact 4 <= M, sum A >= 4 => >= 4 copies of (6, 4))
              have h4_64 : 4 ≤ (c.filter (fun z => decide (z.deg = 4))).length := by
                have hci2_4 : ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 4 := by
                  have hle := s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
                  have hc4 := hk2_c0 (by dsimp only [k2] at hk2_0; clear * - hk2_0; omega)
                  rcases hi2_cases with ⟨_, h6⟩ | ⟨_, h4⟩
                  · clear * - hle hc4 h6; omega
                  · clear * - hle hc4 h4; omega
                have hbi2_3 : (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 3 := by
                  rcases hi2_cases with ⟨_, h6⟩ | ⟨h3, _⟩
                  · clear * - h6 hci2_4; omega
                  · exact h3
                have hpt : ∀ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
                    2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                            ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
                    if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) ≤
                    (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) := fun i => by
                  have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
                  have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
                  by_cases hle : i.val ≤ i2.val
                  · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
                    have hc4 := hk2_c0 (by dsimp only [k2] at hk2_0; omega)
                    have hle0 := s5h_getElem_deg_le_zero hcpw (i := i.val) (by clear * - i hcl; omega) (by clear * - hM4 hcl; omega)
                    clear * - hbi hci hge hci2_4 hc4 hle0; split_ifs <;> omega
                  · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
                    clear * - hbi hci hleb hbi2_3; split_ifs <;> omega
                have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
                have hA2_ge : (4 : ℤ) ≤ ∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
                    2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                            ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
                    if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) := by
                  have h2k : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) = 2 * (k2 : ℤ) := by
                    rw [hk2_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
                  have hk2_le_kO : k2 ≤ kO := by
                    dsimp only [k2, kO]; rw [s5_fam3_filter_len_eq_sum c hcl, s5_fam3_filter_len_eq_sum c hcl]
                    exact Finset.sum_le_sum (fun i _ => by split_ifs with h1 h2; exact le_rfl; exact absurd (hc_d2 _ (List.getElem_mem _) h1).2.2 h2; exact Nat.zero_le _; exact le_rfl)
                  rw [Finset.sum_sub_distrib, hAsum, h2k]; dsimp only [k2, kO] at *; omega
                have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) =
                    ((c.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
                  rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
                rw [hcnt] at hs; clear * - hA2_ge hs; omega
              have hdc := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl
                (by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).1; omega) hc0
              have hzip : (∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)
                  (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) = s5DcapAll b c + 1 := by
                rw [hdc, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
              have hge : 4 ≤ s5DcapAll b c + 1 := by
                have h1 : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℕ) else 0) ≤
                    ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) :=
                  Finset.sum_le_sum (fun i _ => by
                    have hbi := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1
                    split_ifs with h4; { clear * - hbi h4; omega }; { omega })
                rw [← s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4), hzip] at h1; clear * - h1 h4_64; omega
              clear * - hge hover; omega
          clear * - hbj6 h1 hover; omega
        have hc_keep3 : 3 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg -
            ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) ∨
            ∃ kc, ∃ hkcM : kc < M, kc ≠ hc.val ∧ kc ≠ jc.val ∧ 3 ≤ ((c)[kc]'(by clear * - hkcM hcl; omega)).deg := by
          rcases hc0'3_or with h3 | ⟨_, _, _, kc, hkhc, hkjc, hkc3⟩
          · exact Or.inl h3
          · exact Or.inr ⟨kc.val, kc.isLt, fun h => hkhc (Fin.ext h), fun h => hkjc (Fin.ext h), hkc3⟩
        rcases s5_pk_step_pairC_host b c hM4 hbl hcl hb_all hc_all jb.isLt hc.isLt jc.isLt
            (fun h => hjc_ne (Fin.ext h))
            ⟨kb.val, kb.isLt, fun h => hkb_ne (Fin.ext h), (hb_rng _ (List.getElem_mem (l := b) (n := kb.val) (by clear * - kb hbl; omega))).1⟩
            hc_keep3 hlt (by have := (hc_rng _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega))).1; clear * - hc0'2 this; omega)
            hsr_ge hs1 hs2 hsrc hsrb with
          ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
           hbn_ms, hcn_ms, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn⟩
        let bj := b[jb.val]'(by clear * - jb hbl; omega)
        let cj := (c)[jc.val]'(by clear * - jc hcl; omega)
        let chc := (c)[hc.val]'(by clear * - hc hcl; omega)
        let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
        let c0' : S5Item := ⟨chc.deg - (bj.deg - cj.deg), op :: chc.ops⟩
        have hbj_df0 : bj.dF = 0 := by simp [bj, S5Item.dF, s5OpsDF, hjb_cl]
        have hbj_u10 : bj.u1 = 0 := by simp [bj, S5Item.u1, s5ItemU1, hjb_cl]
        have hcj_u10 : cj.u1 = 0 := by simp [cj, S5Item.u1, s5ItemU1, hjc_cl]
        have hcj_O0 : s5ItemO cj = 0 := by simp [cj, s5ItemO, hjc_cl]
        have hcj_df0 : cj.dF = 0 := by simp [cj, S5Item.dF, s5OpsDF, hjc_cl]
        have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
          by_cases heq : b[kb.val]'(by clear * - kb hbl; omega) = bj
          · have h2 : 2 ≤ b.count bj := by
              have := List.count_pos_iff.mpr (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
              have hle2 : 2 ≤ (b.filter (fun z => decide (z = bj))).length := by
                rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z = bj)]
                have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if b[i.val]'(by clear * - i hbl; omega) = bj then (1 : ℕ) else 0)
                  (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
                rw [Finset.sum_pair hkb_ne.symm] at hsub; simp only [bj, heq, ↓reduceIte] at hsub; exact hsub
              rw [← s5_fam3_count_eq_filter] at hle2; exact hle2
            have hcnt := congrArg (fun m : Multiset S5Item => m.count bj) hbn_ms
            dsimp only [bj] at hcnt
            simp only [Multiset.count_cons_self, Multiset.coe_count] at hcnt
            rw [heq]; exact List.count_pos_iff.mp (by dsimp only [bj] at h2 ⊢; clear * - hcnt h2; omega)
          · dsimp only [bj] at heq
            have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
            simp only [Multiset.count_cons_of_ne heq, Multiset.coe_count] at hcnt
            exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
        have hinv := s5_F3A_pairC_step_inv (b₁ := b₁) (Dm := 2) b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
          jb.isLt hc.isLt jc.isLt (by clear * - hjb4; omega) hsr_ge (by omega) hb_op1
          hc_ops
          (fun op hop => by simp [hjc_cl] at hop)
          (fun z hz h2 => by exfalso; have h := (hb_rng z hz).1; clear * - h h2; omega)
          ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, (hb_rng _ (List.getElem_mem (l := b) (n := kb.val) (by clear * - kb hbl; omega))).1, by rw [hbj_df0]; omega⟩
          (by clear * - hub_b2; omega)
          (fun h3 => by exfalso; clear * - h3; omega) hbn_ms hcn_ms hc0'_in
        rcases hinv with ⟨hbn_sub, hcn_mem, hop_df, hc0'_O, hc0'_u1, hbn_op1, hcn_ops_Dm1, _, _, _, hcn0_le, _⟩
        have hDm1_eq2 : max 2 (2 + bj.u1 + cj.u1) = 2 := by rw [hbj_u10, hcj_u10]; decide
        have hbn_df_eq : s5ItemsDF bn = s5ItemsDF b := by
          have h := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_ms
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
          dsimp only [s5ItemsDF]; rw [hbj_df0, zero_add] at h; exact h
        have hcn_u1_eq : s5ItemsU1 cn = s5ItemsU1 c := by
          have h := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
          dsimp only [s5ItemsU1]; dsimp only [S5Item.u1] at hcj_u10 hc0'_u1; rw [hcj_u10, zero_add, hc0'_u1] at h; clear * - h; omega
        have hcn_kO_le : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ kO + 1 := by
          have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 0 < s5ItemO z)).card) hcn_ms
          have hcj_not : ¬ (0 < s5ItemO cj) := by rw [hcj_O0]; omega
          dsimp only [cj] at hcj_not
          simp only [Multiset.filter_cons, hcj_not, ↓reduceIte, Multiset.filter_coe,
            Multiset.card_add, Multiset.card_zero, Multiset.coe_card] at h
          dsimp only [kO]
          split_ifs at h <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h; omega)
        have hcj_ne2 : cj.deg ≠ 2 := by
          by_contra h2; have h := (hc_d2 _ (List.getElem_mem (l := c) (n := jc.val) (by clear * - jc hcl; omega)) h2).2.2
          rw [hcj_O0] at h; clear * - h; omega
        have hchc_ne2 : chc.deg ≠ 2 := by
          dsimp only [chc, bj, cj] at *; clear * - hc0'2 hlt; omega
        have hcn_k2_eq : (cn.filter (fun z => decide (z.deg = 2))).length =
            k2 + (if c0'.deg = 2 then 1 else 0) := by
          have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 2)).card) hcn_ms
          dsimp only [cj, chc] at hcj_ne2 hchc_ne2
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add,
            Multiset.card_zero, Multiset.coe_card, if_neg hcj_ne2, if_neg hchc_ne2] at h
          dsimp only [k2, c0', chc, bj, cj] at h ⊢
          split_ifs at h ⊢ <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h; omega)
        have hcn_df_pos : 1 ≤ s5ItemsDF cn := by
          have hle : c0'.dF ≤ s5ItemsDF cn := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hc0'_in)
          have hop2 : s5OpDF op = 2 := by rw [hop_df, hbj_u10, hcj_u10]
          have h2 : 2 ≤ c0'.dF := by simp [c0', S5Item.dF, s5OpsDF, hop2]
          clear * - hle h2; omega
        have hcn_d2 : ∀ z ∈ cn, z.deg = 2 → z.u1 = 0 ∧ z.dF = 2 ∧ 0 < s5ItemO z := fun z hz hz2 => by
          rcases hcn_mem z hz with rfl | hin
          · rcases hc0'3_or with h3 | ⟨hchc_cl, _, _, _⟩
            · exfalso; change c0'.deg = 2 at hz2; dsimp only [c0', chc, bj, cj] at hz2; clear * - h3 hz2; omega
            · have hop2 : s5OpDF op = 2 := by rw [hop_df, hbj_u10, hcj_u10]
              refine ⟨?_, ?_, ?_⟩
              · rw [hc0'_u1]; simp [S5Item.u1, s5ItemU1, hchc_cl]
              · dsimp only [c0', S5Item.dF, s5OpsDF]; rw [hop2]; simp [hchc_cl, s5OpsDF]
              · rw [hc0'_O]; omega
          · exact hc_d2 z hin hz2
        have hkn2_c0 : 0 < (cn.filter (fun z => decide (z.deg = 2))).length →
            (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ 4 := fun hpos => by
          rw [hcn_k2_eq] at hpos
          by_cases h2 : c0'.deg = 2
          · rcases hc0'3_or with h3 | ⟨_, _, hc04, _⟩
            · exfalso; dsimp only [c0', chc, bj, cj] at h2; clear * - h3 h2; omega
            · clear * - hcn0_le hc04; omega
          · rw [if_neg h2, add_zero] at hpos; have h := hk2_c0 hpos; clear * - hcn0_le h; omega
        have hub_b2n : 3 + (sr - (bj.deg - 2)) + s5ItemsDF bn +
            2 * (cn.filter (fun z => decide (z.deg = 2))).length ≤ (M - 1) + b₁ := by
          rw [hbn_df_eq, hcn_k2_eq]
          by_cases h2 : c0'.deg = 2
          · rcases hc0'3_or with h3 | ⟨_, hbj6, _, _⟩
            · exfalso; dsimp only [c0', chc, bj, cj] at h2; clear * - h3 h2; omega
            · rw [if_pos h2]; dsimp only [bj] at hsr_ge ⊢; rw [hbj6] at hsr_ge ⊢
              dsimp only [k2]; clear * - hub_b2 hsr_ge hM4; omega
          · rw [if_neg h2, add_zero]; dsimp only [bj] at hsr_ge ⊢
            dsimp only [k2]; clear * - hub_b2 hjb4 hsr_ge hM4; omega
        have hub_c2n : 3 + (sr - (bj.deg - 2)) + s5ItemsU1 cn +
            (cn.filter (fun z => decide (0 < s5ItemO z))).length +
            (cn.filter (fun z => decide (z.deg = 2))).length ≤ (M - 1) + c₁ := by
          rw [hcn_u1_eq, hcn_k2_eq]
          by_cases h2 : c0'.deg = 2
          · rcases hc0'3_or with h3 | ⟨_, hbj6, _, _⟩
            · exfalso; dsimp only [c0', chc, bj, cj] at h2; clear * - h3 h2; omega
            · rw [if_pos h2]; dsimp only [bj] at hsr_ge ⊢; rw [hbj6] at hsr_ge ⊢
              dsimp only [k2, kO] at hcn_kO_le ⊢; clear * - hub_c2 hcn_kO_le hsr_ge hM4; omega
          · rw [if_neg h2, add_zero]; dsimp only [bj] at hsr_ge ⊢
            dsimp only [k2, kO] at hcn_kO_le ⊢; clear * - hub_c2 hcn_kO_le hjb4 hsr_ge hM4; omega
        rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbc
            (by omega) le_rfl hbnl hcnl hbnlex hcnlex hbn_all hcn_all
            (fun it hit => hb_rng it (hbn_sub it hit))
            (fun it hit => by
              rcases hcn_mem it hit with rfl | hin
              · change 2 ≤ c0'.deg ∧ c0'.deg ≤ 6
                have hchc6 := (hc_rng _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega))).2
                dsimp only [c0', chc, bj, cj]; clear * - hc0'2 hchc6; omega
              · exact hc_rng it hin)
            hcn0 hbn_op1
            (fun it hit q hq => by have := hcn_ops_Dm1 it hit q hq; rw [hDm1_eq2] at this; exact this)
            hcn_d2 hkn2_c0 (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_b2n hub_c2n with
          ⟨bf, cf, srf, Dmf, hb3, hcl', hble, hDm1', hDm2', hbflex, hcflex, hbf_all, hcf_all, hbf3, hcf0',
           hbf_op1, hcf_ops, hcf_d2', hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
        exact ⟨bf, cf, srf, Dmf, hb3, hcl', by clear * - hble hM4; omega, hDm1', hDm2',
          hbflex, hcflex, hbf_all, hcf_all, hbf3, hcf0', hbf_op1, hcf_ops, hcf_d2', hcdf5',
          hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
          by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hstopf⟩
      -- Now dispatch the two i2 subcases: (4, 6) vs (3, >= 4)!
      rcases hi2_cases with ⟨hbi2_4, hci2_6⟩ | ⟨hbi2_3, hci2_4⟩
      · -- Subcase 1: (b[i2], c[i2]) = (4, 6) => c[0] = 6, k2 = 0, >= 4 clean 4s in b, >= 4 clean 3s in c!
        have hc0_6 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6 := by
          have hle := s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
          have h6 := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2
          clear * - hle hci2_6 h6; omega
        have hk2_0 : k2 = 0 := by by_contra h; have := hk2_c0 (by dsimp only [k2] at h; omega); clear * - this hc0_6; omega
        have hb4_cnt : s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 4))).length := by
          have hpt : ∀ i : Fin M,
              ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
                2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                        ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
                (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) +
                (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - (((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ))) ≤
              (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then (1 : ℤ) else 0) := fun i => by
            have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
            have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            have hcne2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg ≠ 2 := fun h2 => by
              have hm : (c)[i.val]'(by clear * - i hcl; omega) ∈ c.filter (fun z => decide (z.deg = 2)) :=
                List.mem_filter.mpr ⟨List.getElem_mem _, by simp [h2]⟩
              exact List.ne_nil_of_mem hm (List.length_eq_zero_iff.mp hk2_0)
            by_cases hle : i.val ≤ i2.val
            · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
              clear * - hbi hci hge hci2_6 hcne2; split_ifs <;> omega
            · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
              clear * - hbi hci hleb hbi2_4 hcne2; split_ifs <;> omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          rw [Finset.sum_add_distrib, ← hdiff_bc] at hs
          have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then (1 : ℤ) else 0) =
              ((b.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
            rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 4)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
          rw [hcnt] at hs; clear * - hB2_ge hbc hs; omega
        have hc3_cnt : s5ItemsU1 c + kO + 4 ≤ (c.filter (fun z => decide (z.deg = 3))).length := by
          have hpt : ∀ i : Fin M,
              (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
                2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                        ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
              (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) := fun i => by
            have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
            have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            have hcne2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg ≠ 2 := fun h2 => by
              have hm : (c)[i.val]'(by clear * - i hcl; omega) ∈ c.filter (fun z => decide (z.deg = 2)) :=
                List.mem_filter.mpr ⟨List.getElem_mem _, by simp [h2]⟩
              exact List.ne_nil_of_mem hm (List.length_eq_zero_iff.mp hk2_0)
            by_cases hle : i.val ≤ i2.val
            · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
              clear * - hbi hci hge hci2_6 hcne2; split_ifs <;> omega
            · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
              clear * - hbi hci hleb hbi2_4 hcne2; split_ifs <;> omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) =
              ((c.filter (fun z => decide (z.deg = 3))).length : ℤ) := by
            rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
          rw [hAsum, hcnt] at hs; dsimp only [k2, kO] at *; clear * - hs hub_c2 hover hk2_0; omega
        have hb4_cl2 : 2 ≤ (b.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length := by
          have hs := hfilt_split b 4; have hd := hb_dirty_le 4; clear * - hs hd hb4_cnt; omega
        have hc3_cl2 : 2 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
          have hs := hfilt_split c 3; have hd := hc_dirty_le 3 (by omega); clear * - hs hd hc3_cnt hk2_0; omega
        rcases s5_fam3_exists_two_idx b hbl (fun z => z.deg = 4 ∧ z.ops = []) hb4_cl2 with ⟨jb, kb, hjk, ⟨hjb4, hjb_cl⟩, _⟩
        rcases s5_fam3_exists_two_idx c hcl (fun z => z.deg = 3 ∧ z.ops = []) hc3_cl2 with ⟨jc, _, _, ⟨hjc3, hjc_cl⟩, _⟩
        have hjc_ne0 : jc ≠ ⟨0, by clear * - hM4; omega⟩ := fun h => by
          have : jc.val = 0 := congrArg Fin.val h; simp only [this] at hjc3; clear * - hjc3 hc0_6; omega
        exact hdo_step jb kb ⟨0, by clear * - hM4; omega⟩ jc hjk.symm hjc_ne0 hjb_cl hjc_cl
          (by clear * - hjb4; omega) (by clear * - hjb4 hjc3; omega)
          (by dsimp only; clear * - hc0_6 hjb4 hjc3; omega)
          (Or.inl (by dsimp only; clear * - hc0_6 hjb4 hjc3; omega))
      · -- Subcase 2: (b[i2], c[i2]) = (3, >= 4) => >= 4 clean 6s in b, >= 4 clean 4s in c!
        have hb6_cnt : s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 6))).length := by
          have hpt : ∀ i : Fin M,
              ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
                2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                        ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
                (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) +
                (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - (((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ))) ≤
              (if (b[i.val]'(by clear * - i hbl; omega)).deg = 6 then (1 : ℤ) else 0) := fun i => by
            have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
            have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            by_cases hle : i.val ≤ i2.val
            · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
              clear * - hbi hci hge hci2_4; split_ifs <;> omega
            · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
              clear * - hbi hci hleb hbi2_3; split_ifs <;> omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          rw [Finset.sum_add_distrib, ← hdiff_bc] at hs
          have hcnt : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 6 then (1 : ℤ) else 0) =
              ((b.filter (fun z => decide (z.deg = 6))).length : ℤ) := by
            rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 6)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
          rw [hcnt] at hs; clear * - hB2_ge hbc hs; omega
        have hc4_cnt : s5ItemsU1 c + kO + 4 ≤ (c.filter (fun z => decide (z.deg = 4))).length + k2 := by
          have hpt : ∀ i : Fin M,
              (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
                2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                        ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
                (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0)) ≤
              (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) := fun i => by
            have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
            have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            by_cases hle : i.val ≤ i2.val
            · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
              clear * - hbi hci hge hci2_4; split_ifs <;> omega
            · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
              clear * - hbi hci hleb hbi2_3; split_ifs <;> omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          have h2k : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 then (2 : ℤ) else 0) = 2 * (k2 : ℤ) := by
            rw [hk2_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> omega
          have hcnt : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4 then (1 : ℤ) else 0) =
              ((c.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
            rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 4)]; push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
          rw [Finset.sum_sub_distrib, hAsum, h2k, hcnt] at hs
          dsimp only [k2, kO] at *; clear * - hs hub_c2 hover; omega
        have hb6_cl2 : 2 ≤ (b.filter (fun z => decide (z.deg = 6 ∧ z.ops = []))).length := by
          have hs := hfilt_split b 6; have hd := hb_dirty_le 6; clear * - hs hd hb6_cnt; omega
        have hc4_cl3 : 3 ≤ (c.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length := by
          have hs := hfilt_split c 4; have hd := hc_dirty_le 4 (by omega); clear * - hs hd hc4_cnt; omega
        rcases s5_fam3_exists_two_idx b hbl (fun z => z.deg = 6 ∧ z.ops = []) hb6_cl2 with ⟨jb, kb, hjk, ⟨hjb6, hjb_cl⟩, _⟩
        rcases s5_fam3_exists_three_idx c hcl (fun z => z.deg = 4 ∧ z.ops = []) hc4_cl3 with
          ⟨iA, iB, iC, hAB, hAC, hBC, ⟨hA4, hA_cl⟩, ⟨hB4, hB_cl⟩, ⟨hC4, _⟩⟩
        by_cases hc0_5 : 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
        · have hAne0 : iA ≠ ⟨0, by clear * - hM4; omega⟩ := fun h => by
            have : iA.val = 0 := congrArg Fin.val h; simp only [this] at hA4; clear * - hA4 hc0_5; omega
          exact hdo_step jb kb ⟨0, by clear * - hM4; omega⟩ iA hjk.symm hAne0 hjb_cl hA_cl
            (by clear * - hjb6; omega) (by clear * - hjb6 hA4; omega)
            (by dsimp only; clear * - hc0_5 hjb6 hA4; omega)
            (Or.inl (by dsimp only; clear * - hc0_5 hjb6 hA4; omega))
        · have hc0_4 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 4 := by clear * - hc0_5; omega
          exact hdo_step jb kb iA iB hjk.symm hAB.symm hjb_cl hB_cl
            (by clear * - hjb6; omega) (by clear * - hjb6 hB4; omega)
            (by clear * - hA4 hjb6 hB4; omega)
            (Or.inr ⟨hA_cl, hjb6, hc0_4, iC, hAC.symm, hBC.symm, by clear * - hC4; omega⟩)


private lemma s5_F3A_ge5_fam3_33_43_step {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (_hb1 : 4 ≤ b₁) (_hc1 : 4 ≤ c₁) (_hDm1 : 1 ≤ Dm) (_hDm2 : Dm ≤ 2)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb3 : ∀ it ∈ b, 3 ≤ it.deg) (hc3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_cO : 3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr)
    (hc0_6 : 6 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hb4_cnt : s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 4))).length)
    (hc3_cnt : s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length + 4 ≤
      (c.filter (fun z => decide (z.deg = 3))).length) :
    ∃ (bn cn : List S5Item) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, it ∈ b) ∧
      (∀ it ∈ cn, it ∈ c ∨ (it.deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg - 1 ∧ 0 < s5ItemO it)) ∧
      (∀ it ∈ bn, 3 ≤ it.deg) ∧ (∀ it ∈ cn, 3 ≤ it.deg) ∧
      (∀ it ∈ bn, ∀ q ∈ it.ops, s5OpDF q = 1) ∧
      (∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ 2) ∧
      1 ≤ s5ItemsDF cn ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - 2) + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      (sr - 2) + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      (sr - 2) + 3 ≤ (M - 1) + c₁ ∧ (sr - 2) + 3 ≤ (M - 1) + b₁ ∧
      3 + (sr - 2) + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      3 + (sr - 2) + s5ItemsU1 cn + (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (M - 1) + c₁ ∧
      (bn.filter (fun z => decide (z.deg = 3))).length = (b.filter (fun z => decide (z.deg = 3))).length ∧
      (cn.filter (fun z => decide (4 ≤ z.deg))).length = (c.filter (fun z => decide (4 ≤ z.deg))).length ∧
      (cn.filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length =
        (c.filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length +
        (if ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 7 then 1 else 0) ∧
      (∑ i : Fin (M - 1), ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 6)) =
        (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 6)) ∧
      (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 6)) +
        (if 7 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg then 1 else 0) =
        (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6)) ∧
      s5DcapAll bn cn + 1 ≤ s5DcapAll b c := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hfilt_split : ∀ (L : List S5Item) (D : ℕ),
      (L.filter (fun z => decide (z.deg = D ∧ z.ops = []))).length +
      (L.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length =
      (L.filter (fun z => decide (z.deg = D))).length := fun L D => by
    induction L with | nil => simp | cons a r ihr =>
      simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
      by_cases hD : a.deg = D <;> by_cases hnil : a.ops = [] <;>
        simp only [hD, hnil, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
  have hb_dirty : (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length ≤ s5ItemsDF b := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, ∀ q ∈ it.ops, s5OpDF q = 1) →
        (L.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length ≤ s5ItemsDF L := by
      intro L hL; induction L with | nil => simp [s5ItemsDF] | cons a r ihr =>
        have ihr' := ihr (fun x hx => hL x (by simp [hx]))
        dsimp only [s5ItemsDF] at ihr' ⊢; simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
        by_cases h1 : a.deg = 4 ∧ a.ops ≠ []
        · rw [if_pos h1, List.length_cons]
          cases hop : a.ops with | nil => exact absurd hop h1.2 | cons q qr =>
            have hq := hL a (by simp) q (by rw [hop]; simp)
            have : 1 ≤ a.dF := by simp [S5Item.dF, s5OpsDF, hop, hq]
            clear * - this ihr'; omega
        · rw [if_neg h1]; clear * - ihr'; omega
    exact haux b hb_op1
  have hc_dirty : (c.filter (fun z => decide (z.deg = 3 ∧ z.ops ≠ []))).length ≤
      s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, ∀ q ∈ it.ops, 1 ≤ s5OpDF q) →
        (L.filter (fun z => decide (z.deg = 3 ∧ z.ops ≠ []))).length ≤
        s5ItemsU1 L + (L.filter (fun z => decide (0 < s5ItemO z))).length := by
      intro L hL; induction L with | nil => simp [s5ItemsU1] | cons a r ihr =>
        have ihr' := ihr (fun x hx => hL x (by simp [hx]))
        dsimp only [s5ItemsU1] at ihr' ⊢; simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
        by_cases h1 : a.deg = 3 ∧ a.ops ≠ []
        · rw [if_pos h1, List.length_cons]
          by_cases hO : 0 < s5ItemO a
          · rw [if_pos hO, List.length_cons]; clear * - ihr'; omega
          · rw [if_neg hO]
            have hsp := s5Item_dF_eq_u1_add_O a (hL a (by simp))
            have hdf1 : 1 ≤ a.dF := by
              cases hop : a.ops with | nil => exact absurd hop h1.2 | cons q qr =>
                have hq := hL a (by simp) q (by rw [hop]; simp); simp [S5Item.dF, s5OpsDF, hop]; omega
            dsimp only [S5Item.u1] at hsp; clear * - hsp hdf1 hO ihr'; omega
        · rw [if_neg h1]; split_ifs <;> ((try simp only [List.length_cons]); clear * - ihr'; omega)
    exact haux c (fun it hit q hq => (hc_ops it hit q hq).1)
  have hb4_cl2 : 2 ≤ (b.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length := by
    have := hfilt_split b 4; clear * - this hb_dirty hb4_cnt; omega
  have hc3_cl2 : 2 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
    have := hfilt_split c 3; clear * - this hc_dirty hc3_cnt; omega
  rcases s5_fam3_exists_two_idx b hbl (fun z => z.deg = 4 ∧ z.ops = []) hb4_cl2 with ⟨jb, kb, hjk, ⟨hjb4, hjb_cl⟩, _⟩
  rcases s5_fam3_exists_two_idx c hcl (fun z => z.deg = 3 ∧ z.ops = []) hc3_cl2 with ⟨jc, _, _, ⟨hjc3, hjc_cl⟩, _⟩
  have hjc_ne0 : jc.val ≠ 0 := fun h => by simp only [h] at hjc3; clear * - hjc3 hc0_6; omega
  have hsr_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := by
    have h4 : 4 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
      have := s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega); clear * - this hjb4; omega
    rcases s5_fam3_dc_ge_M b c hM4 hbl hcl hb3 hc3 h4 (by clear * - hc0_6; omega) hb_op1 hsrc hsrb hub_b hover with ⟨hMle, _⟩
    clear * - hMle hM4 hover hjb4; omega
  rcases s5_pk_step_pairC_host b c hM4 hbl hcl hb_all hc_all jb.isLt (by clear * - hM4; omega) jc.isLt hjc_ne0
      ⟨kb.val, kb.isLt, fun h => hjk (Fin.ext h).symm, hb3 _ (List.getElem_mem _)⟩
      (Or.inl (by clear * - hc0_6 hjb4 hjc3; omega)) (by clear * - hjb4 hjc3; omega)
      (by clear * - hc0_6 hjb4 hjc3; omega) hsr_ge hs1 hs2 hsrc hsrb with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
     hbn_ms, hcn_ms, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn⟩
  let bj := b[jb.val]'(by clear * - jb hbl; omega)
  let cj := (c)[jc.val]'(by clear * - jc hcl; omega)
  let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
  let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
  let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
  have hbj_df0 : bj.dF = 0 := by simp [bj, S5Item.dF, s5OpsDF, hjb_cl]
  have hcj_u10 : cj.u1 = 0 := by simp [cj, S5Item.u1, s5ItemU1, hjc_cl]
  have hcj_O0 : s5ItemO cj = 0 := by simp [cj, s5ItemO, hjc_cl]
  have hop2 : s5OpDF op = 2 := by dsimp only [op, bj, cj, s5OpDF]; rw [hjb_cl, hjc_cl]; rfl
  have hc0'_deg : c0'.deg = c0.deg - 1 := by dsimp only [c0', c0, bj, cj]; clear * - hjb4 hjc3; omega
  have hc0'_O : s5ItemO c0' = s5ItemO c0 + 2 := by
    dsimp only [c0']; rw [s5_fam3_itemO_cons_ge2 _ op c0.ops (by rw [hop2]), hop2]; rfl
  have hc0'_u1 : c0'.u1 = c0.u1 := by
    dsimp only [c0', S5Item.u1]; exact s5_fam3_itemU1_cons_ge2 _ op c0.ops (by rw [hop2])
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
  have hbn_df_eq : s5ItemsDF bn = s5ItemsDF b := by
    have h := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
    dsimp only [s5ItemsDF]; dsimp only [bj] at hbj_df0; rw [hbj_df0, zero_add] at h; exact h
  have hcn_u1_eq : s5ItemsU1 cn = s5ItemsU1 c := by
    have h := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
    dsimp only [s5ItemsU1]; dsimp only [S5Item.u1, cj, c0', c0, bj, op] at hcj_u10 hc0'_u1
    rw [hcj_u10, zero_add, hc0'_u1] at h; clear * - h; omega
  have hcn_kO_le : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤
      (c.filter (fun z => decide (0 < s5ItemO z))).length + 1 := by
    have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 0 < s5ItemO z)).card) hcn_ms
    have hcj_not : ¬ (0 < s5ItemO cj) := by rw [hcj_O0]; omega
    dsimp only [cj] at hcj_not
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      if_neg hcj_not, Multiset.card_zero] at h
    split_ifs at h <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at h; clear * - h; omega)
  have hcn_df_pos : 1 ≤ s5ItemsDF cn := by
    have hle : c0'.dF ≤ s5ItemsDF cn := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hc0'_in)
    have : 2 ≤ c0'.dF := by simp [c0', S5Item.dF, s5OpsDF, hop2]
    clear * - hle this; omega
  have hsr2_eq : sr - (bj.deg - 2) = sr - 2 := by dsimp only [bj]; rw [hjb4]
  rw [hsr2_eq] at hs1n hdsn hsrcn hsrbn
  -- Prove dc' + 1 <= dc: bn[i] <= b[i] and cn[i] <= c[i] for all i < M - 1, and min(b[M-1]-2, c[M-1]-2) >= 1!
  have hdc_drop : s5DcapAll bn cn + 1 ≤ s5DcapAll b c := by
    have hbpw_n := hbnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
    have hcpw_n := hcnlex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
    -- Use the fact that if L1 is a sorted sublist/smaller multiset of L2, then L1[i] <= L2[i]!
    have hle_sorted : ∀ (l1 l2 : List ℕ), List.Pairwise (· ≥ ·) l1 → List.Pairwise (· ≥ ·) l2 →
        (∀ x, (l1.filter (· ≥ x)).length ≤ (l2.filter (· ≥ x)).length) →
        ∀ i (hi1 : i < l1.length) (hi2 : i < l2.length), l1[i]'hi1 ≤ l2[i]'hi2 := fun l1 l2 hp1 hp2 hcnt i hi1 hi2 => by
      by_contra hgt
      have h1 : i + 1 ≤ (l1.filter (· ≥ l1[i]'hi1)).length := by
        have htake : (l1.take (i + 1)).Sublist (l1.filter (· ≥ l1[i]'hi1)) := by
          have : l1.take (i + 1) = (l1.take (i + 1)).filter (· ≥ l1[i]'hi1) := by
            symm; rw [List.filter_eq_self]; intro x hx
            rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
            simp only [List.length_take] at hj; simp only [List.getElem_take, decide_eq_true_eq]
            exact s5_fam3_pw_ge_getElem_le hp1 (by omega) hi1
          rw [this]; exact List.Sublist.filter _ (List.take_sublist _ _)
        have := htake.length_le; simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l1.length)] at this; exact this
      have h2 : (l2.filter (· ≥ l1[i]'hi1)).length ≤ i := by
        have hsub : (l2.filter (· ≥ l1[i]'hi1)).Sublist (l2.take i) := by
          have hsp := List.take_append_drop i l2
          have hnil : (l2.drop i).filter (· ≥ l1[i]'hi1) = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx
            rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
            simp only [List.getElem_drop, decide_eq_true_eq]
            have hle := s5_fam3_pw_ge_getElem_le hp2 (i := i) (j := i + j) (by omega) (by simp at hj; omega)
            omega
          conv_lhs => rw [← hsp, List.filter_append, hnil, List.append_nil]
          exact List.filter_sublist
        have := hsub.length_le; simp [List.length_take, Nat.min_eq_left (by omega : i ≤ l2.length)] at this; exact this
      have := hcnt (l1[i]'hi1); omega
    have hbn_le : ∀ i : Fin (M - 1), (bn[i.val]'(by clear * - i hbnl; omega)).deg ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := fun i => by
      have h := hle_sorted (bn.map S5Item.deg) (b.map S5Item.deg) (List.pairwise_map.mpr hbpw_n) (List.pairwise_map.mpr hbpw)
        (fun x => by
          have hc := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg ≥ x)).card) hbn_ms
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card, List.filter_map, List.length_map, Function.comp_def] at hc ⊢
          split_ifs at hc <;> (simp only [Multiset.card_singleton, Multiset.card_zero] at hc; clear * - hc; omega))
        i.val (by rw [List.length_map, hbnl]; exact i.isLt) (by rw [List.length_map, hbl]; clear * - i hM4; omega)
      simpa using h
    have hcn_le : ∀ i : Fin (M - 1), ((cn)[i.val]'(by clear * - i hcnl; omega)).deg ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := fun i => by
      have h := hle_sorted (cn.map S5Item.deg) (c.map S5Item.deg) (List.pairwise_map.mpr hcpw_n) (List.pairwise_map.mpr hcpw)
        (fun x => by
          have hc := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg ≥ x)).card) hcn_ms
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card, List.filter_map, List.length_map, Function.comp_def] at hc ⊢
          have hc0_ge' : c0'.deg ≤ c0.deg := by rw [hc0'_deg]; omega
          dsimp only [c0', c0, bj, cj] at hc0_ge'
          by_cases h1 : ((c)[jc.val]'(by clear * - jc hcl; omega)).deg ≥ x <;>
          by_cases h2 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≥ x <;>
          by_cases h3 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) ≥ x <;>
            (simp only [h1, h2, h3, ↓reduceIte, Multiset.card_singleton, Multiset.card_zero] at hc; clear * - hc hc0_ge' h1 h2 h3; omega))
        i.val (by rw [List.length_map, hcnl]; exact i.isLt) (by rw [List.length_map, hcl]; clear * - i hM4; omega)
      simpa using h
    have hdc1 := s5DcapAll_add_one_eq bn cn (by clear * - hM4; omega) hbnl hcnl hbn0 hcn0
    have hdc2 := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (hb3 _ (List.getElem_mem _)) (hc3 _ (List.getElem_mem _))
    have hz1 : s5DcapAll bn cn + 1 = ∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2) := by
      rw [hdc1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
    have hz2 : s5DcapAll b c + 1 = (∑ i : Fin (M - 1), min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) +
        min ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - 2) := by
      have hzip2 : List.map (fun p => min p.1 p.2) ((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))) =
          List.ofFn (fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) := by
        apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
      have hcat : List.ofFn (fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) =
          List.ofFn (fun i : Fin (M - 1) => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) ++
          [min ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - 2)] := by
        apply List.ext_getElem (by simp; clear * - hM4; omega)
        intro j hj _; by_cases hltj : j < M - 1; simp [List.getElem_append_left, hltj]
        have hjeq : j = M - 1 := by simp at hj; clear * - hj hltj hM4; omega
        subst hjeq; simp [List.getElem_append_right]
      rw [hdc2, hzip2, hcat, List.sum_append, List.sum_singleton, List.sum_ofFn]
    have hsum_le : (∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 2)) ≤
        ∑ i : Fin (M - 1), min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) :=
      Finset.sum_le_sum (fun i _ => by have h1 := hbn_le i; have h2 := hcn_le i; omega)
    have hlast1 : 1 ≤ min ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - 2) := by
      have h1 := hb3 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have h2 := hc3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); omega
    clear * - hz1 hz2 hsum_le hlast1; omega
  refine ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn_sub,
    fun it hit => by rcases hcn_mem it hit with rfl | hin; exact Or.inr ⟨hc0'_deg, by rw [hc0'_O]; omega⟩; exact Or.inl hin,
    fun it hit => hb3 it (hbn_sub it hit),
    fun it hit => by rcases hcn_mem it hit with rfl | hin; rw [hc0'_deg]; dsimp only [c0]; clear * - hc0_6; omega; exact hc3 it hin,
    fun it hit => hb_op1 it (hbn_sub it hit),
    fun it hit q hq => by
      rcases hcn_mem it hit with rfl | hin
      · rcases List.mem_cons.mp hq with rfl | hr; rw [hop2]; omega; exact hc_ops _ (List.getElem_mem _) q hr
      · exact hc_ops it hin q hq,
    hcn_df_pos, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn,
    by rw [hbn_df_eq]; clear * - hub_b hsr_ge hjb4 hM4; omega,
    by rw [hcn_u1_eq]; clear * - hub_cO hcn_kO_le hsr_ge hjb4 hM4; omega, ?_, ?_, ?_, ?_, ?_, hdc_drop⟩
  · have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 3)).card) hbn_ms
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card,
      if_neg (show ¬ ((b[jb.val]'(by clear * - jb hbl; omega)).deg = 3) by clear * - hjb4; omega),
      zero_add] at h
    exact h
  · have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 4 ≤ z.deg)).card) hcn_ms
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      if_neg (show ¬ (4 ≤ ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) by clear * - hjc3; omega),
      if_pos (show 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg by clear * - hc0_6; omega),
      if_pos (show 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) by clear * - hc0_6 hjb4 hjc3; omega),
      Multiset.card_singleton, Multiset.card_zero] at h
    clear * - h; omega
  · have h := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 5 ∨ z.deg = 6)).card) hcn_ms
    simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.card_add, Multiset.coe_card,
      if_neg (show ¬ (((c)[jc.val]'(by clear * - jc hcl; omega)).deg = 5 ∨ ((c)[jc.val]'(by clear * - jc hcl; omega)).deg = 6) by clear * - hjc3; omega),
      Multiset.card_zero] at h
    by_cases h7 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 7
    · rw [if_pos h7]
      simp only [if_neg (show ¬ (((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5 ∨ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6) by clear * - h7; omega),
        if_pos (show ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 5 ∨
          ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 6 by clear * - h7 hjb4 hjc3; omega),
        Multiset.card_singleton, Multiset.card_zero, zero_add] at h
      clear * - h; omega
    · rw [if_neg h7, add_zero]
      by_cases h6 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6
      · simp only [if_pos (show ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5 ∨ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6 by clear * - h6; omega),
          if_pos (show ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 5 ∨
            ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 6 by clear * - h6 hjb4 hjc3; omega),
          Multiset.card_singleton] at h
        clear * - h; omega
      · have h8 : 8 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by clear * - hc0_6 h7 h6; omega
        simp only [if_neg (show ¬ (((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5 ∨ ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6) by clear * - h8; omega),
          if_neg (show ¬ (((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 5 ∨
            ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 6) by clear * - h8 hjb4 hjc3; omega),
          Multiset.card_zero, zero_add] at h
        exact h
  · have h := congrArg (fun m : Multiset S5Item => (m.map (fun z => z.deg - 6)).sum) hbn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
    have hbj0 : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 6 = 0 := by clear * - hjb4; omega
    rw [hbj0, zero_add] at h
    have h1 : (∑ i : Fin (M - 1), ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 6)) = (bn.map (fun z => z.deg - 6)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl]); intro i hi _; simp
    have h2 : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 6)) = (b.map (fun z => z.deg - 6)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
    rw [h1, h2, h]
  · have h := congrArg (fun m : Multiset S5Item => (m.map (fun z => z.deg - 6)).sum) hcn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h
    have hcj0 : ((c)[jc.val]'(by clear * - jc hcl; omega)).deg - 6 = 0 := by clear * - hjc3; omega
    rw [hcj0, zero_add] at h
    have h1 : (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 6)) = (cn.map (fun z => z.deg - 6)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro i hi _; simp
    have h2 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6)) = (c.map (fun z => z.deg - 6)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
    rw [h1, h2]; rw [hjb4, hjc3] at h; split_ifs with h7 <;> (clear * - h hc0_6 h7; omega)


private lemma s5_F3A_ge5_fam3_33_43_bgt6_loop :
    ∀ (k : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item),
      M ≤ k → (hM3 : 3 ≤ M) → 4 ≤ b₁ → 4 ≤ c₁ → 1 ≤ Dm → Dm ≤ 2 →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 3 ≤ it.deg) → (∀ it ∈ c, 3 ≤ it.deg ∧ it.deg ≤ 6) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      (1 ≤ s5ItemsDF c ∨ 5 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁ →
      (b.filter (fun z => decide (z.deg = 3))).length + (c.filter (fun z => decide (4 ≤ z.deg))).length ≤ M →
      (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 6)) ≤
        (c.filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length), cf.length = bf.length ∧
        bf.length ≤ M ∧ 1 ≤ Dmf ∧ Dmf ≤ 2 ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 3 ≤ it.deg) ∧ (∀ it ∈ cf, 3 ≤ it.deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) ∧
        (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k; induction k with
  | zero => intro M _ _ _ _ b _ hMk hM3; exfalso; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 hDm1 hDm2 hbl hcl hblex hclex hb_all hc_all
      hb3 hc_rng hb_op1 hc_ops hcdf5 hs1 hs2 hsrc hsrb hub_b hub_cO hov0 hex_k56
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, Dm, by rw [hbl]; exact hM3, by rw [hbl, hcl], by rw [hbl], hDm1, hDm2,
        hblex, hclex, hb_all, hc_all, hb3, fun it hit => (hc_rng it hit).1, hb_op1, hc_ops,
        by simpa only [hbl] using hcdf5, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hb3_imp_c3 : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = 3 →
          ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := fun i hi3 => by
        by_contra hcne
        have hci4 : 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
          have := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).1; omega
        have h1 : M - i.val ≤ (b.filter (fun z => decide (z.deg = 3))).length := by
          rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 3)]
          have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M => if (b[j.val]'(by clear * - j hbl; omega)).deg = 3 then (1 : ℕ) else 0)
            (Finset.subset_univ (Finset.univ.filter (fun j : Fin M => i.val ≤ j.val)))
          have heq1 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.val ≤ j.val),
              (if (b[j.val]'(by clear * - j hbl; omega)).deg = 3 then (1 : ℕ) else 0) =
              (Finset.univ.filter (fun j : Fin M => i.val ≤ j.val)).card := by
            rw [Finset.card_eq_sum_ones]; apply Finset.sum_congr rfl; intro j hj
            have hle : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
            have h3 := hb3 _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega))
            have hge := s5h_getElem_deg_le_of_le hbpw hle (by clear * - i hbl; omega) (by clear * - j hbl; omega)
            rw [if_pos (by clear * - h3 hge hi3; omega)]
          have hcard : (Finset.univ.filter (fun j : Fin M => i.val ≤ j.val)).card = M - i.val := by
            have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M))) (p := fun j : Fin M => i.val ≤ j.val)
            have hlt_card : (Finset.univ.filter (fun j : Fin M => ¬ i.val ≤ j.val)).card = i.val := by
              have hbij : (Finset.univ.filter (fun j : Fin M => ¬ i.val ≤ j.val)) =
                  (Finset.range i.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
                constructor
                · intro h; exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
                · rintro ⟨a, ha, rfl⟩; dsimp; have := Finset.mem_range.mp ha; omega
              rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            rw [Finset.card_univ, Fintype.card_fin] at hsp; clear * - hsp hlt_card i; omega
          rw [heq1, hcard] at hsub; exact hsub
        have h2 : i.val + 1 ≤ (c.filter (fun z => decide (4 ≤ z.deg))).length := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => 4 ≤ z.deg)]
          have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M => if 4 ≤ ((c)[j.val]'(by clear * - j hcl; omega)).deg then (1 : ℕ) else 0)
            (Finset.subset_univ (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)))
          have heq1 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ i.val),
              (if 4 ≤ ((c)[j.val]'(by clear * - j hcl; omega)).deg then (1 : ℕ) else 0) =
              (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)).card := by
            rw [Finset.card_eq_sum_ones]; apply Finset.sum_congr rfl; intro j hj
            have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
            have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - j hcl; omega) (by clear * - i hcl; omega)
            rw [if_pos (by clear * - hge hci4; omega)]
          have hcard : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)).card = i.val + 1 := by
            have hbij : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)) =
                (Finset.range (i.val + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
              constructor
              · intro h; exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; dsimp; have := Finset.mem_range.mp ha; omega
            rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          rw [heq1, hcard] at hsub; exact hsub
        clear * - h1 h2 hov0 i; omega
      rcases s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have := hb3 it hit; omega)
          (fun it hit => by have := (hc_rng it hit).1; omega)
          (hb3 _ (List.getElem_mem _)) (hc_rng _ (List.getElem_mem _)).1 hs1 hs2 with ⟨hAsum, hBsum, _, _⟩
      have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 6 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb3 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases h3 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3
        · have hc3' := hb3_imp_c3 i h3; clear * - h3 hc3'; split_ifs <;> omega
        · clear * - h3 hbi hci; split_ifs <;> omega
      have hBpos : (4 : ℤ) + (s5ItemsDF b : ℤ) ≤ ∑ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) := by
        rw [hBsum]; omega
      rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hBpos) with ⟨i2, hi2⟩
      have h46_i2 : (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 4 ∧ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg = 6 := by
        have := hptB i2; split_ifs at this with h; exact h; omega
      have hc0_6 : 6 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        have := s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
        clear * - this h46_i2; omega
      have hb4_cnt : s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 4))).length := by
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
        have hle4 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 6 then (1 : ℤ) else 0) ≤
            ((b.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
          rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 4)]; push_cast
          exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        clear * - hBpos hs hle4; omega
      -- Pointwise A(b[i], c[i]) <= (b[i] - 6)_+ - 1_{c[i] in {5, 6}} + 1_{b[i] = 4 /\ c[i] = 3}!
      have hptA : ∀ i : Fin M,
          (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (((b[i.val]'(by clear * - i hbl; omega)).deg - 6 : ℕ) : ℤ) -
          (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 ∨ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 6 then (1 : ℤ) else 0) +
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb3 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases h3 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3
        · have hc3' := hb3_imp_c3 i h3; clear * - h3 hc3'; split_ifs <;> omega
        · by_cases hle : i.val ≤ i2.val
          · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
            clear * - h3 hbi hci hge h46_i2; split_ifs <;> omega
          · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
            clear * - h3 hbi hci hleb h46_i2; split_ifs <;> omega
      have hc3_cnt : s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length + 4 ≤
          (c.filter (fun z => decide (z.deg = 3))).length ∧
          4 ≤ (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) := by
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
        rw [hAsum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
        have hex_z : (∑ i : Fin M, (((b[i.val]'(by clear * - i hbl; omega)).deg - 6 : ℕ) : ℤ)) =
            ((∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 6) : ℕ) : ℤ) := by push_cast; rfl
        have hk56_z : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 ∨ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 6 then (1 : ℤ) else 0) =
            ((c.filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length : ℤ) := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 5 ∨ z.deg = 6)]; push_cast
          apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
        have h43_z : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) =
            ((∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0 : ℕ) : ℤ) := by
          push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
        have h43_le3 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) ≤
            (c.filter (fun z => decide (z.deg = 3))).length := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]
          exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        rw [hex_z, hk56_z, h43_z] at hs
        exact ⟨by clear * - hs hub_cO hover hex_k56 h43_le3; omega, by clear * - hs hub_cO hover hex_k56; omega⟩
      have hov_slack : (b.filter (fun z => decide (z.deg = 3))).length + (c.filter (fun z => decide (4 ≤ z.deg))).length + 4 ≤ M := by
        have hpt : ∀ i : Fin M,
            (if (b[i.val]'(by clear * - i hbl; omega)).deg = 3 then (1 : ℕ) else 0) +
            (if 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then (1 : ℕ) else 0) +
            (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) ≤ 1 := fun i => by
          by_cases h3 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3
          · have hc3' := hb3_imp_c3 i h3; clear * - h3 hc3'; split_ifs <;> omega
          · split_ifs <;> omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          ← s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 3),
          ← s5_fam3_filter_len_eq_sum c hcl (fun z => 4 ≤ z.deg)] at hs
        clear * - hs hc3_cnt; omega
      rcases s5_F3A_ge5_fam3_33_43_step b c hM4 hb1 hc1 hDm1 hDm2 hbl hcl hblex hclex hb_all hc_all
          hb3 (fun it hit => (hc_rng it hit).1) hb_op1 hc_ops hs1 hs2 hsrc hsrb hub_b hub_cO hover hc0_6 hb4_cnt hc3_cnt.1 with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn_sub, hcn_mem, hbn3, _, hbn_op1, hcn_ops, hcn_df_pos,
         hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hkb3_eq, hkc4_eq, hkc56_eq, hex_b_eq, _, _⟩
      have hc0_eq6 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6 := by
        have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2; clear * - this hc0_6; omega
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 (by omega) le_rfl hbnl hcnl
          hbnlex hcnlex hbn_all hcn_all hbn3
          (fun it hit => by rcases hcn_mem it hit with hin | ⟨hdeg, _⟩; exact hc_rng it hin; rw [hdeg, hc0_eq6]; omega)
          hbn_op1 hcn_ops (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO
          (by rw [hkb3_eq, hkc4_eq]; clear * - hov_slack hM4; omega)
          (by rw [hex_b_eq, hkc56_eq, hc0_eq6]; simp only [show ¬ (6 = 7) by omega, ↓reduceIte, add_zero]; exact hex_k56) with
        ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hDmf2, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
         hbf_op1, hcf_ops, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
      exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1, hDmf2,
        hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hcdf5',
        hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
        by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hstopf⟩


private lemma s5_F3A_ge5_fam3_33_43_cgt6_loop :
    ∀ (k : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item),
      M ≤ k → (hM3 : 3 ≤ M) → 4 ≤ b₁ → 4 ≤ c₁ → 1 ≤ Dm → Dm ≤ 2 →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 3 ≤ it.deg ∧ it.deg ≤ 6) → (∀ it ∈ c, 3 ≤ it.deg) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      (1 ≤ s5ItemsDF c ∨ 5 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length ≤ M + c₁ →
      (b.filter (fun z => decide (z.deg = 3))).length + (c.filter (fun z => decide (4 ≤ z.deg))).length ≤ M →
      (s5DcapAll b c < sr →
        (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6)) < sr - s5DcapAll b c) →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (hbf3 : 3 ≤ bf.length), cf.length = bf.length ∧
        bf.length ≤ M ∧ 1 ≤ Dmf ∧ Dmf ≤ 2 ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 3 ≤ it.deg) ∧ (∀ it ∈ cf, 3 ≤ it.deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) ∧
        (1 ≤ s5ItemsDF cf ∨ 5 ≤ (bf[0]'(by clear * - hbf3; omega)).deg) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k; induction k with
  | zero => intro M _ _ _ _ b _ hMk hM3; exfalso; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 hDm1 hDm2 hbl hcl hblex hclex hb_all hc_all
      hb_rng hc3 hb_op1 hc_ops hcdf5 hs1 hs2 hsrc hsrb hub_b hub_cO hov0 hex_lt
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, Dm, by rw [hbl]; exact hM3, by rw [hbl, hcl], by rw [hbl], hDm1, hDm2,
        hblex, hclex, hb_all, hc_all, fun it hit => (hb_rng it hit).1, hc3, hb_op1, hc_ops,
        by simpa only [hbl] using hcdf5, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hb3_imp_c3 : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = 3 →
          ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := fun i hi3 => by
        by_contra hcne
        have hci4 : 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
          have := hc3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
        have h1 : M - i.val ≤ (b.filter (fun z => decide (z.deg = 3))).length := by
          rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 3)]
          have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M => if (b[j.val]'(by clear * - j hbl; omega)).deg = 3 then (1 : ℕ) else 0)
            (Finset.subset_univ (Finset.univ.filter (fun j : Fin M => i.val ≤ j.val)))
          have heq1 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => i.val ≤ j.val),
              (if (b[j.val]'(by clear * - j hbl; omega)).deg = 3 then (1 : ℕ) else 0) =
              (Finset.univ.filter (fun j : Fin M => i.val ≤ j.val)).card := by
            rw [Finset.card_eq_sum_ones]; apply Finset.sum_congr rfl; intro j hj
            have hle : i.val ≤ j.val := (Finset.mem_filter.mp hj).2
            have h3 := (hb_rng _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega))).1
            have hge := s5h_getElem_deg_le_of_le hbpw hle (by clear * - i hbl; omega) (by clear * - j hbl; omega)
            rw [if_pos (by clear * - h3 hge hi3; omega)]
          have hcard : (Finset.univ.filter (fun j : Fin M => i.val ≤ j.val)).card = M - i.val := by
            have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M))) (p := fun j : Fin M => i.val ≤ j.val)
            have hlt_card : (Finset.univ.filter (fun j : Fin M => ¬ i.val ≤ j.val)).card = i.val := by
              have hbij : (Finset.univ.filter (fun j : Fin M => ¬ i.val ≤ j.val)) =
                  (Finset.range i.val).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
                constructor
                · intro h; exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
                · rintro ⟨a, ha, rfl⟩; dsimp; have := Finset.mem_range.mp ha; omega
              rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            rw [Finset.card_univ, Fintype.card_fin] at hsp; clear * - hsp hlt_card i; omega
          rw [heq1, hcard] at hsub; exact hsub
        have h2 : i.val + 1 ≤ (c.filter (fun z => decide (4 ≤ z.deg))).length := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => 4 ≤ z.deg)]
          have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M => if 4 ≤ ((c)[j.val]'(by clear * - j hcl; omega)).deg then (1 : ℕ) else 0)
            (Finset.subset_univ (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)))
          have heq1 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j.val ≤ i.val),
              (if 4 ≤ ((c)[j.val]'(by clear * - j hcl; omega)).deg then (1 : ℕ) else 0) =
              (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)).card := by
            rw [Finset.card_eq_sum_ones]; apply Finset.sum_congr rfl; intro j hj
            have hle : j.val ≤ i.val := (Finset.mem_filter.mp hj).2
            have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - j hcl; omega) (by clear * - i hcl; omega)
            rw [if_pos (by clear * - hge hci4; omega)]
          have hcard : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)).card = i.val + 1 := by
            have hbij : (Finset.univ.filter (fun j : Fin M => j.val ≤ i.val)) =
                (Finset.range (i.val + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
              constructor
              · intro h; exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
              · rintro ⟨a, ha, rfl⟩; dsimp; have := Finset.mem_range.mp ha; omega
            rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
              Finset.card_attach, Finset.card_range]
          rw [heq1, hcard] at hsub; exact hsub
        clear * - h1 h2 hov0 i; omega
      rcases s5_fam3_AB_sums b c hM4 hbl hcl (fun it hit => by have := (hb_rng it hit).1; omega)
          (fun it hit => by have := hc3 it hit; omega)
          (hb_rng _ (List.getElem_mem _)).1 (hc3 _ (List.getElem_mem _)) hs1 hs2 with ⟨hAsum, hBsum, _, _⟩
      have hptB : ∀ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
            (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6 : ℕ)) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ 6 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases h3 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3
        · have hc3' := hb3_imp_c3 i h3; clear * - h3 hc3'; split_ifs <;> omega
        · clear * - h3 hbi hci; split_ifs <;> omega
      have hBcap_ge : (4 : ℤ) + (s5ItemsDF b : ℤ) ≤ ∑ i : Fin M,
          ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1 -
            (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6 : ℕ)) := by
        rw [Finset.sum_sub_distrib, hBsum]
        have hex_z : (∑ i : Fin M, ((((c)[i.val]'(by clear * - i hcl; omega)).deg - 6 : ℕ) : ℤ)) =
            ((∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6) : ℕ) : ℤ) := by push_cast; rfl
        rw [hex_z]; have := hex_lt hover; omega
      rcases s5_fam3_exists_pos_int _ (lt_of_lt_of_le (by clear * -; omega) hBcap_ge) with ⟨i2, hi2⟩
      have h46_i2 : (b[i2.val]'(by clear * - i2 hbl; omega)).deg = 4 ∧ 6 ≤ ((c)[i2.val]'(by clear * - i2 hcl; omega)).deg := by
        have := hptB i2; split_ifs at this with h; exact h; omega
      have hc0_6 : 6 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        have := s5h_getElem_deg_le_zero hcpw (i := i2.val) (by clear * - i2 hcl; omega) (by clear * - hM4 hcl; omega)
        clear * - this h46_i2; omega
      have hb4_cnt : s5ItemsDF b + 4 ≤ (b.filter (fun z => decide (z.deg = 4))).length := by
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptB i)
        have hle4 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ 6 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then (1 : ℤ) else 0) ≤
            ((b.filter (fun z => decide (z.deg = 4))).length : ℤ) := by
          rw [s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 4)]; push_cast
          exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        clear * - hBcap_ge hs hle4; omega
      have hptA : ∀ i : Fin M,
          (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2 -
            2 * min (((b[i.val]'(by clear * - i hbl; omega)).deg : ℤ) - 2)
                    ((((c)[i.val]'(by clear * - i hcl; omega)).deg : ℤ) - 2) + 1) ≤
          (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) := fun i => by
        have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci := hc3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hle : i.val ≤ i2.val
        · have hge := s5h_getElem_deg_le_of_le hcpw hle (by clear * - i hcl; omega) (by clear * - i2 hcl; omega)
          clear * - hbi hci hge h46_i2; split_ifs <;> omega
        · have hleb := s5h_getElem_deg_le_of_le hbpw (i := i2.val) (j := i.val) (by clear * - hle; omega) (by clear * - i2 hbl; omega) (by clear * - i hbl; omega)
          clear * - hbi hci hleb h46_i2; split_ifs <;> omega
      have hc3_cnt : s5ItemsU1 c + (c.filter (fun z => decide (0 < s5ItemO z))).length + 4 ≤
          (c.filter (fun z => decide (z.deg = 3))).length ∧
          4 ≤ (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) := by
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hptA i)
        rw [hAsum] at hs
        have h43_z : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℤ) else 0) =
            ((∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0 : ℕ) : ℤ) := by
          push_cast; apply Finset.sum_congr rfl; intro i _; split_ifs <;> rfl
        have h43_le3 : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) ≤
            (c.filter (fun z => decide (z.deg = 3))).length := by
          rw [s5_fam3_filter_len_eq_sum c hcl (fun z => z.deg = 3)]
          exact Finset.sum_le_sum (fun i _ => by split_ifs <;> omega)
        rw [h43_z] at hs
        exact ⟨by clear * - hs hub_cO hover h43_le3; omega, by clear * - hs hub_cO hover; omega⟩
      have hov_slack : (b.filter (fun z => decide (z.deg = 3))).length + (c.filter (fun z => decide (4 ≤ z.deg))).length + 4 ≤ M := by
        have hpt : ∀ i : Fin M,
            (if (b[i.val]'(by clear * - i hbl; omega)).deg = 3 then (1 : ℕ) else 0) +
            (if 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then (1 : ℕ) else 0) +
            (if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then (1 : ℕ) else 0) ≤ 1 := fun i => by
          by_cases h3 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3
          · have hc3' := hb3_imp_c3 i h3; clear * - h3 hc3'; split_ifs <;> omega
          · split_ifs <;> omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
          ← s5_fam3_filter_len_eq_sum b hbl (fun z => z.deg = 3),
          ← s5_fam3_filter_len_eq_sum c hcl (fun z => 4 ≤ z.deg)] at hs
        clear * - hs hc3_cnt; omega
      rcases s5_F3A_ge5_fam3_33_43_step b c hM4 hb1 hc1 hDm1 hDm2 hbl hcl hblex hclex hb_all hc_all
          (fun it hit => (hb_rng it hit).1) hc3 hb_op1 hc_ops hs1 hs2 hsrc hsrb hub_b hub_cO hover hc0_6 hb4_cnt hc3_cnt.1 with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn_sub, hcn_mem, _, hcn3, hbn_op1, hcn_ops, hcn_df_pos,
         hs1n, hs2n, hwmn, hcmn, hdsn, hdf_eq, hsrcn, hsrbn, hub_bn, hub_cnO, hkb3_eq, hkc4_eq, _, _, hex_c_eq, hdc_drop⟩
      have hex_next : s5DcapAll bn cn < sr - 2 →
          (∑ i : Fin (M - 1), (((cn)[i.val]'(by clear * - i hcnl; omega)).deg - 6)) < (sr - 2) - s5DcapAll bn cn := fun hover' => by
        by_cases h7 : 7 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
        · rw [if_pos h7] at hex_c_eq; have h1 := hex_lt hover; clear * - h1 hex_c_eq hdc_drop hover hover'; omega
        · have hc6 : ∀ it ∈ c, it.deg ≤ 6 := fun it hit => by
            rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩
            have := s5h_getElem_deg_le_zero hcpw hj (by clear * - hM4 hcl; omega); clear * - this h7; omega
          have h0 : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 6)) = 0 := by
            apply Finset.sum_eq_zero; intro i _; have := hc6 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); omega
          rw [if_neg h7, add_zero, h0] at hex_c_eq; clear * - hex_c_eq hover'; omega
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 (by omega) le_rfl hbnl hcnl
          hbnlex hcnlex hbn_all hcn_all (fun it hit => hb_rng it (hbn_sub it hit)) hcn3
          hbn_op1 hcn_ops (Or.inl hcn_df_pos) hs1n hs2n hsrcn hsrbn hub_bn hub_cnO
          (by rw [hkb3_eq, hkc4_eq]; clear * - hov_slack hM4; omega) hex_next with
        ⟨bf, cf, srf, Dmf, hbf3, hcfl', hble, hDmf1, hDmf2, hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g,
         hbf_op1, hcf_ops, hcdf5', hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
      exact ⟨bf, cf, srf, Dmf, hbf3, hcfl', by clear * - hble hM4; omega, hDmf1, hDmf2,
        hbflex, hcflex, hbf_all, hcf_all, hbf3g, hcf3g, hbf_op1, hcf_ops, hcdf5',
        hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn, hdsf.trans hdsn,
        by clear * - hdff hdf_eq hM4; omega, hsrcf, hsrbf, hstopf⟩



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

private lemma f3a_zip_cnt4_eq_fin_card (bF cF : List (ℕ × List ℕ)) {M : ℕ}
    (hbfl : bF.length = M) (hcfl : cF.length = M) :
    (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1)) =
    (Finset.univ.filter (fun p : Fin M =>
      ((bF.map (f3aFlatToItem true))[p.val]'(by simp [hbfl])).deg <
        ((cF.map (f3aFlatToItem false))[p.val]'(by simp [hcfl])).deg ∧
      4 ≤ ((cF.map (f3aFlatToItem false))[p.val]'(by simp [hcfl])).deg)).card := by
  have h1 : (bF.zip cF).countP (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1)) =
      ((bF.zip cF).filter (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))).length := List.countP_eq_length_filter ..
  rw [h1]
  have hzlen : (bF.zip cF).length = M := by simp [hbfl, hcfl]
  have h2 := card_fin_filter_eq_list_filter_length (bF.zip cF) hzlen (fun v => decide (v.1.1 < v.2.1 ∧ 4 ≤ v.2.1))
  rw [← h2]; congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, List.getElem_zip, List.getElem_map, f3aFlatToItem]

private lemma f3a_n2_zero_of_flat (w : Bool) (L : List (ℕ × List ℕ))
    (h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0) :
    ∀ z ∈ L.map (f3aFlatToItem w), z.deg = 2 → z.ops = [] := by
  intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  have hcp := List.countP_eq_zero.mp h0 r hr; have hr2 : r.1 = 2 := hz2
  have hnil : r.2 = [] := by cases hrc : r.2 with | nil => rfl | cons x xs => simp [hr2, hrc] at hcp
  exact (f3aFlatToItem_props w r).2.1.mpr hnil

private lemma f3a_n2_pos_of_flat (w : Bool) (L : List (ℕ × List ℕ))
    (hpos : 0 < L.countP (fun z => z.1 == 2 && !z.2.isEmpty)) :
    ∃ z ∈ L.map (f3aFlatToItem w), z.deg = 2 ∧ z.ops ≠ [] := by
  rw [← f3a_filter_d_eq_countP w L 2] at hpos
  rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
  rcases List.mem_filter.mp hz with ⟨hzm, hzp⟩
  exact ⟨z, hzm, by simpa using hzp⟩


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

/-- Universal F3-A low-regime Dm <= 2 theta-certificate producer. -/
def H2 : Prop :=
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

/-- Universal F3-A theta-certificate realization (postfix 4-constructor S5Op stack). -/
def H3 : Prop :=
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

private lemma s5_call_H4_from_tg [Fact H3] {n d p q t sr b₁ c₁ d0 : ℕ}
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
  have hH4 : H3 := Fact.out
  dsimp only [H3] at hH4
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
  · have hH2 : H2 := Fact.out
    dsimp only [H2] at hH2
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



private lemma s5_F3A_ge5_fam3_33_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁) (hbc : b₁ ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_rng : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 6) (hcf_rng : ∀ it ∈ cf, 3 ≤ it.deg ∧ it.deg ≤ 6)
    (hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hk2_0 : (cf.filter (fun z => decide (z.deg = 2))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp; have := (hcf_rng z hz).1; omega
  have hkO_0 : (cf.filter (fun z => decide (0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
    simp [(s5Item_u1_only_O0 z (hcf_op1 z hz)).1]
  rcases s5_F3A_ge5_fam3_33_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hbc le_rfl (by omega)
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbf_rng
      (fun it hit => ⟨by have := (hcf_rng it hit).1; omega, (hcf_rng it hit).2⟩)
      (hcf_rng _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega))).1
      hbf_op1 (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega)
      (fun z hz h2 => by exfalso; have := (hcf_rng z hz).1; omega)
      (fun h => by exfalso; clear * - h hk2_0; omega)
      (Or.inr hbf0_5) hs1 hs2 hsrc hsrb
      (by rw [hk2_0]; clear * - hub_b; omega)
      (by rw [hk2_0, hkO_0]; clear * - hub_c_u1; omega) with
    ⟨b', c', srf, Dmf, hb'3, hc'l, _, hDm1, hDm2, hb'lex, hc'lex, hb'_all, hc'_all, hb'3g, hc'0,
     hb'_op1, hc'_ops, hc'_d2, hcdf5, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hstop'⟩
  have hsol := s5_F3A_terminal_Dm2_gen (d := d) hb'3 hp2 hpq hq3 hqt (by clear * - hb1; omega) (by clear * - hc1; omega)
    b' c' rfl hc'l hb'lex hc'lex hb'_all (hb'3g _ (List.getElem_mem _)) hc'_all hc'0
    (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
    (fun it hit op hop => (hc'_ops it hit op hop).2)
    hs1' hs2' (by clear * - hsum_f hdf'; omega) hsrc' hsrb'
    (fun i hi h2 => by exfalso; have := hb'3g _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega)
    (fun i hi h2 => by
      have hz := hc'_d2 _ (List.getElem_mem (l := c') (n := i) (hc'l.symm ▸ hi)) h2
      have hle : (c'[i]'(hc'l.symm ▸ hi)).dF ≤ s5ItemsDF c' := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
      clear * - hz hle; omega)
    (Or.inl (fun it hit h2 _ => by exfalso; have := hb'3g it hit; clear * - this h2; omega))
    (fun hD0 ⟨hb3, _⟩ => by
      rcases hcdf5 with h1 | h5
      · clear * - hD0 h1; omega
      · clear * - h5 hb3; omega)
    (fun h => by clear * - h hb1; omega) hstop' (by clear * - hd hds'; omega)
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩


private lemma s5_F3A_ge5_fam3_33_43_bgt6_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf3 : ∀ it ∈ bf, 3 ≤ it.deg) (hcf_rng : ∀ it ∈ cf, 3 ≤ it.deg ∧ it.deg ≤ 6)
    (hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hov0 : (bf.filter (fun z => decide (z.deg = 3))).length + (cf.filter (fun z => decide (4 ≤ z.deg))).length ≤ M)
    (hex_k56 : (∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 6)) ≤
      (cf.filter (fun z => decide (z.deg = 5 ∨ z.deg = 6))).length)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkO_0 : (cf.filter (fun z => decide (0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
    simp [(s5Item_u1_only_O0 z (hcf_op1 z hz)).1]
  rcases s5_F3A_ge5_fam3_33_43_bgt6_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl (by omega)
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbf3 hcf_rng hbf_op1
      (fun it hit q hq => by rw [hcf_op1 it hit q hq]; omega) (Or.inr hbf0_5)
      hs1 hs2 hsrc hsrb hub_b (by rw [hkO_0, add_zero]; exact hub_c_u1) hov0 hex_k56 with
    ⟨b', c', srf, Dmf, hb'3, hc'l, _, hDmf1, hDmf2, hb'lex, hc'lex, hb'_all, hc'_all, hb'3g, hc'3g,
     hb'_op1, hc'_ops, hcdf5', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hstop'⟩
  have hsol := s5_F3A_terminal_Dm2_gen (d := d) hb'3 hp2 hpq hq3 hqt (by clear * - hb1; omega) (by clear * - hc1; omega)
    b' c' rfl hc'l hb'lex hc'lex hb'_all (hb'3g _ (List.getElem_mem _)) hc'_all (hc'3g _ (List.getElem_mem _))
    (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
    (fun it hit op hop => (hc'_ops it hit op hop).2)
    hs1' hs2' (by clear * - hsum_f hdf'; omega) hsrc' hsrb'
    (fun i hi h2 => by exfalso; have := hb'3g _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega)
    (fun i hi h2 => by exfalso; have := hc'3g _ (List.getElem_mem (l := c') (n := i) (hc'l.symm ▸ hi)); clear * - this h2; omega)
    (Or.inl (fun it hit h2 _ => by exfalso; have := hb'3g it hit; clear * - this h2; omega))
    (fun hD0 ⟨hb3, _⟩ => by rcases hcdf5' with h1 | h5; clear * - hD0 h1; omega; clear * - h5 hb3; omega)
    (fun h => by clear * - h hb1; omega) hstop' (by clear * - hd hds'; omega)
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩


private lemma s5_F3A_ge5_fam3_33_43_cgt6_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 4 ≤ b₁) (hc1 : 4 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_rng : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 6) (hcf3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hov0 : (bf.filter (fun z => decide (z.deg = 3))).length + (cf.filter (fun z => decide (4 ≤ z.deg))).length ≤ M)
    (hex_lt : s5DcapAll bf cf < sr →
      (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 6)) < sr - s5DcapAll bf cf)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hkO_0 : (cf.filter (fun z => decide (0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
    simp [(s5Item_u1_only_O0 z (hcf_op1 z hz)).1]
  rcases s5_F3A_ge5_fam3_33_43_cgt6_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl (by omega)
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbf_rng hcf3 hbf_op1
      (fun it hit q hq => by rw [hcf_op1 it hit q hq]; omega) (Or.inr hbf0_5)
      hs1 hs2 hsrc hsrb hub_b (by rw [hkO_0, add_zero]; exact hub_c_u1) hov0 hex_lt with
    ⟨b', c', srf, Dmf, hb'3, hc'l, _, hDmf1, hDmf2, hb'lex, hc'lex, hb'_all, hc'_all, hb'3g, hc'3g,
     hb'_op1, hc'_ops, hcdf5', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hstop'⟩
  have hsol := s5_F3A_terminal_Dm2_gen (d := d) hb'3 hp2 hpq hq3 hqt (by clear * - hb1; omega) (by clear * - hc1; omega)
    b' c' rfl hc'l hb'lex hc'lex hb'_all (hb'3g _ (List.getElem_mem _)) hc'_all (hc'3g _ (List.getElem_mem _))
    (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
    (fun it hit op hop => (hc'_ops it hit op hop).2)
    hs1' hs2' (by clear * - hsum_f hdf'; omega) hsrc' hsrb'
    (fun i hi h2 => by exfalso; have := hb'3g _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega)
    (fun i hi h2 => by exfalso; have := hc'3g _ (List.getElem_mem (l := c') (n := i) (hc'l.symm ▸ hi)); clear * - this h2; omega)
    (Or.inl (fun it hit h2 _ => by exfalso; have := hb'3g it hit; clear * - this h2; omega))
    (fun hD0 ⟨hb3, _⟩ => by rcases hcdf5' with h1 | h5; clear * - hD0 h1; omega; clear * - h5 hb3; omega)
    (fun h => by clear * - h hb1; omega) hstop' (by clear * - hd hds'; omega)
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩



end

theorem main : H1 → H2 → H3 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro hH1 hH2 hH3 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hcFl hokb hokc hbH5 hbgap hcgap hs1 hs2 hsumf hubb hubc hover hbr
  have : Fact H1 := ⟨hH1⟩
  have : Fact H2 := ⟨hH2⟩
  have : Fact H3 := ⟨hH3⟩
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
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hbr with ⟨hb6_f, hc6_f, hbc⟩ | ⟨hc6_f, hov_f, hex56_f⟩ | ⟨hb6_f, hov_f, hex_lt_f⟩
    · have hb6 : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => ⟨hbf3 it hit, by
        have h1 := hbf_le0 it hit; rw [hbH_eq] at hb6_f; dsimp only [bf] at h1; simp only [List.getElem_map, f3aFlatToItem] at h1; clear * - h1 hb6_f; omega⟩
      have hc6 : ∀ it ∈ cf, 3 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => ⟨hcf3 it hit, by
        have h1 := hcf_le0 it hit; rw [hcH_eq] at hc6_f; dsimp only [cf] at h1; simp only [List.getElem_map, f3aFlatToItem] at h1; clear * - h1 hc6_f; omega⟩
      exact s5_F3A_ge5_fam3_33_finish hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 hbc bf cf hbfl hcfl hbflex hcflex
        hbf_all hcf_all hb6 hc6 hbf0_5 hbf_op1 hcf_op1 hs1' hs2' hsum_f' hsrc hsrb hub_b_df hub_c_u1 rfl
    · have hc6 : ∀ it ∈ cf, 3 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => ⟨hcf3 it hit, by
        have h1 := hcf_le0 it hit; rw [hcH_eq] at hc6_f; dsimp only [cf] at h1; simp only [List.getElem_map, f3aFlatToItem] at h1; clear * - h1 hc6_f; omega⟩
      exact s5_F3A_ge5_fam3_33_43_bgt6_finish hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 bf cf hbfl hcfl hbflex hcflex
        hbf_all hcf_all hbf3 hc6 hbf0_5 hbf_op1 hcf_op1 hs1' hs2' hsum_f' hsrc hsrb hub_b_df hub_c_u1
        (by rw [f3a_filter_deg_eq_countP true bF 3, f3a_filter_ge4_eq_countP false cF]; exact hov_f)
        (by rw [f3a_fin_sub_sum_eq_flat true bF rfl 6, f3a_filter_56_eq_countP false cF]; exact hex56_f) rfl
    · have hb6 : ∀ it ∈ bf, 3 ≤ it.deg ∧ it.deg ≤ 6 := fun it hit => ⟨hbf3 it hit, by
        have h1 := hbf_le0 it hit; rw [hbH_eq] at hb6_f; dsimp only [bf] at h1; simp only [List.getElem_map, f3aFlatToItem] at h1; clear * - h1 hb6_f; omega⟩
      exact s5_F3A_ge5_fam3_33_43_cgt6_finish hM4 hp2 hpq hq3 hqt hb1_4 hc1_4 bf cf hbfl hcfl hbflex hcflex
        hbf_all hcf_all hb6 hcf3 hbf0_5 hbf_op1 hcf_op1 hs1' hs2' hsum_f' hsrc hsrb hub_b_df hub_c_u1
        (by rw [f3a_filter_deg_eq_countP true bF 3, f3a_filter_ge4_eq_countP false cF]; exact hov_f)
        (fun _ => by rw [hdcap_eq, f3a_fin_sub_sum_eq_flat false cF hcFl 6]; exact hex_lt_f) rfl
  rw [hbfds, hcfds] at hres
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, hx, by rw [hy, hbfwms, hbfbext0, hcfbext, add_zero], by rw [hz, hcfcms, hbfcext, hcfcext0, add_zero], hxyz, htr⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
