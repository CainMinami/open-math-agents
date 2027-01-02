import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H1.R1.H1.R1 for F3-A EQ4 and b4_c3_all3

Dispatches EQ4 (bL=cL=2) and b4_c3_all3 into universal H1 (high-regime), H2 (Dm<=2), H3 (box), and H4 (theta realization).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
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


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


private lemma s5g_lt0_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt_pred_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : M - 1 < n := by omega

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
      eb_int[v.val]'(by clear * - v hebl; omega) + ec_int[v.val]'(by clear * - v hecl; omega) = 0)
    (heb_u0 : eb_int[u0.val]'(by clear * - u0 hebl; omega) = c₁)
    (hec_u0 : ec_int[u0.val]'(by clear * - u0 hecl; omega) = b₁)
    (hb_ge3 : ∀ it ∈ b_cur, 3 ≤ it.deg) (hE3 : 3 ≤ b₁ + c₁)
    (hCu3_dom : ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
      (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) :
    ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = je.val then d_end else 0) + ebi'[i]'(by clear * - hi hebl'; omega) =
          (b_cur[i + 1]'(by clear * - hi hblen; omega)).deg ∧
        2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = js.val then d_start else 0) + eci'[i]'(by clear * - hi hecl'; omega) =
          (c_in[i + 1]'(by clear * - hi hclen; omega)).deg) ∧
      eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
      (∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(by clear * - w hblen; omega)).dF + (c_in[w.val + 1]'(by clear * - w hclen; omega)).dF) +
        (ebi'[w.val]'(by clear * - w hebl'; omega) + eci'[w.val]'(by clear * - w hecl'; omega)) ≤ (t - M) + q - 1) ∧
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ ebi'[u1.val]'(by clear * - u1 hebl'; omega) + eci'[u1.val]'(by clear * - u1 hecl'; omega) ∧
        1 ≤ ebi'[u2.val]'(by clear * - u2 hebl'; omega) + eci'[u2.val]'(by clear * - u2 hecl'; omega) := by
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons a r ih =>
      intro idx hidx val; cases idx with
      | zero => simp; clear * - ; omega
      | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
      (L[0]'(by clear * - hM3 hL; omega)).dF + (L[v.val + 1]'(by clear * - v hL; omega)).dF ≤ s5ItemsDF L := fun L hL v => by
    cases L with
    | nil => simp at hL; omega
    | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); omega
  have hdi_pos : ∀ v : Fin (M - 1), v ≠ u0 → 1 ≤ d_int[v.val]'(by clear * - v hdil; omega) := fun v hv => by
    have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
    have h3 := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
    clear * - h hz h3; omega
  let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
  have hv_ne : v ≠ u0 := fun h => by
    have := congrArg Fin.val h; dsimp only [v] at this
    split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
  have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
  have hv_di1 : 1 ≤ d_int[v.val]'(by clear * - v hdil; omega) := hdi_pos v hv_ne
  set di' := (d_int.set u0.val (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1)).set v.val (d_int[v.val]'(by clear * - v hdil; omega) - 1)
  set ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
  set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
  have hdi'_l : di'.length = M - 1 := by simp [di', hdil]
  have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
  have heci'_l : eci'.length = M - 1 := by simp [eci', hecl]
  have hdi'_s : di'.sum = d_int.sum := by
    have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1)
    have h2 := hsum_set (d_int.set u0.val (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1)) v.val (by simp [hdil])
      (d_int[v.val]'(by clear * - v hdil; omega) - 1)
    have hg : (d_int.set u0.val (d_int[u0.val]'(by clear * - u0 hdil; omega) + 1))[v.val]'(by simp [hdil]) =
        d_int[v.val]'(by clear * - v hdil; omega) := by rw [List.getElem_set_ne (Ne.symm hne_val)]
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
        have hcv_3 : 3 ≤ (c_in[v.val + 1]'(by clear * - v hclen; omega)).deg := by
          have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
        have hC_le := hCu3_dom v hcv_3
        have hsr_ge : M - 2 ≤ sr := by
          have hdis : M - 2 ≤ d_int.sum := by
            have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(by clear * - k hdil; omega)) := by
              apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, d_int[k.val]'(by clear * - k hdil; omega) := by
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


mutual
  private def s5OpFlip : S5Op → S5Op
    | .pairW x y ws cs => .pairC y x (s5OpsFlip cs) (s5OpsFlip ws)
    | .attachC x cs => .attachW x (s5OpsFlip cs)
    | .pairC x y ws cs => .pairW y x (s5OpsFlip cs) (s5OpsFlip ws)
    | .attachW x ws => .attachC x (s5OpsFlip ws)

  private def s5OpsFlip : List S5Op → List S5Op
    | [] => []
    | op :: rest => s5OpFlip op :: s5OpsFlip rest
end


private lemma s5OpFlip_props :
    ∀ (n : ℕ),
      (∀ op, s5OpNodes op ≤ n → s5OpSym op →
        (s5OpFlip op).isW = !op.isW ∧
        (s5OpValid op → s5OpValid (s5OpFlip op)) ∧
        s5OpDF (s5OpFlip op) = s5OpDF op ∧
        s5OpDS (s5OpFlip op) = s5OpDS op ∧
        s5OpDBW (s5OpFlip op) = s5OpDBC op ∧
        s5OpDBC (s5OpFlip op) = s5OpDBW op ∧
        s5OpBExt (s5OpFlip op) = s5OpCExt op ∧
        s5OpCExt (s5OpFlip op) = s5OpBExt op) ∧
      (∀ ops, s5OpsNodes ops ≤ n → s5OpsSym ops →
        (∀ side, s5OpsValid side ops → s5OpsValid (!side) (s5OpsFlip ops)) ∧
        s5OpsDF (s5OpsFlip ops) = s5OpsDF ops ∧
        s5OpsDS (s5OpsFlip ops) = s5OpsDS ops ∧
        s5OpsDBW (s5OpsFlip ops) = s5OpsDBC ops ∧
        s5OpsDBC (s5OpsFlip ops) = s5OpsDBW ops ∧
        s5OpsBExt (s5OpsFlip ops) = s5OpsCExt ops ∧
        s5OpsCExt (s5OpsFlip ops) = s5OpsBExt ops ∧
        (∀ q ∈ s5OpsFlip ops, ∃ p ∈ ops, q = s5OpFlip p ∧ s5OpDF q = s5OpDF p) ∧
        ((s5OpsFlip ops).filter (fun op => decide (s5OpDF op = 1))).length =
          (ops.filter (fun op => decide (s5OpDF op = 1))).length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hop : ∀ op, s5OpNodes op ≤ n → s5OpSym op →
        (s5OpFlip op).isW = !op.isW ∧
        (s5OpValid op → s5OpValid (s5OpFlip op)) ∧
        s5OpDF (s5OpFlip op) = s5OpDF op ∧
        s5OpDS (s5OpFlip op) = s5OpDS op ∧
        s5OpDBW (s5OpFlip op) = s5OpDBC op ∧
        s5OpDBC (s5OpFlip op) = s5OpDBW op ∧
        s5OpBExt (s5OpFlip op) = s5OpCExt op ∧
        s5OpCExt (s5OpFlip op) = s5OpBExt op := by
      intro op hle hsym
      cases op with
      | pairW x y ws cs =>
        rcases hsym with ⟨hws, hcs⟩
        simp only [s5OpNodes] at hle
        rcases (ih (s5OpsNodes ws) (by omega)).2 ws le_rfl hws with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
        rcases (ih (s5OpsNodes cs) (by omega)).2 cs le_rfl hcs with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
        refine ⟨rfl, fun ⟨hx2, hxy, hvw, hvc⟩ => ⟨hx2, hxy, hc_v false hvc, hw_v true hvw⟩,
          by simp [s5OpFlip, s5OpDF, hw_df, hc_df]; omega,
          by simp [s5OpFlip, s5OpDS, hw_ds, hc_ds]; omega,
          by simp [s5OpFlip, s5OpDBW, s5OpDBC],
          by simp [s5OpFlip, s5OpDBW, s5OpDBC],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hc_bw, hw_be, hc_be, add_comm (s5OpsCExt cs)],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hw_bc, hw_ce, hc_ce, add_comm (s5OpsBExt cs)]⟩
      | attachC x cs =>
        simp only [s5OpSym] at hsym; simp only [s5OpNodes] at hle
        rcases (ih (s5OpsNodes cs) (by omega)).2 cs le_rfl hsym with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
        exact ⟨rfl, fun ⟨hx2, hvc⟩ => ⟨hx2, hc_v false hvc⟩,
          by simp [s5OpFlip, s5OpDF, hc_df], by simp [s5OpFlip, s5OpDS, hc_ds],
          by simp [s5OpFlip, s5OpDBW, s5OpDBC], by simp [s5OpFlip, s5OpDBW, s5OpDBC],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hc_bw, hc_be],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hc_ce]⟩
      | pairC x y ws cs =>
        rcases hsym with ⟨hws, hcs⟩
        simp only [s5OpNodes] at hle
        rcases (ih (s5OpsNodes ws) (by omega)).2 ws le_rfl hws with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
        rcases (ih (s5OpsNodes cs) (by omega)).2 cs le_rfl hcs with ⟨hc_v, hc_df, hc_ds, hc_bw, hc_bc, hc_be, hc_ce, _, _⟩
        refine ⟨rfl, fun ⟨hy2, hyx, hvw, hvc⟩ => ⟨hy2, hyx, hc_v false hvc, hw_v true hvw⟩,
          by simp [s5OpFlip, s5OpDF, hw_df, hc_df]; omega,
          by simp [s5OpFlip, s5OpDS, hw_ds, hc_ds]; omega,
          by simp [s5OpFlip, s5OpDBW, s5OpDBC],
          by simp [s5OpFlip, s5OpDBW, s5OpDBC],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hc_bw, hw_be, hc_be, add_comm (s5OpsCExt cs)],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hw_bc, hw_ce, hc_ce, add_comm (s5OpsBExt cs)]⟩
      | attachW x ws =>
        simp only [s5OpSym] at hsym; simp only [s5OpNodes] at hle
        rcases (ih (s5OpsNodes ws) (by omega)).2 ws le_rfl hsym with ⟨hw_v, hw_df, hw_ds, hw_bw, hw_bc, hw_be, hw_ce, _, _⟩
        exact ⟨rfl, fun ⟨hx2, hvw⟩ => ⟨hx2, hw_v true hvw⟩,
          by simp [s5OpFlip, s5OpDF, hw_df], by simp [s5OpFlip, s5OpDS, hw_ds],
          by simp [s5OpFlip, s5OpDBW, s5OpDBC], by simp [s5OpFlip, s5OpDBW, s5OpDBC],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hw_be],
          by simp only [s5OpFlip, s5OpBExt, s5OpCExt]; rw [hw_bc, hw_ce]⟩
    refine ⟨hop, ?_⟩
    intro ops hle hsym
    induction ops with
    | nil => simp [s5OpsFlip, s5OpsValid, s5OpsDF, s5OpsDS, s5OpsDBW, s5OpsDBC, s5OpsBExt, s5OpsCExt]
    | cons a r ihr =>
      rcases hsym with ⟨ha_s, hr_s⟩
      simp only [s5OpsNodes] at hle
      have ha_pos : 1 ≤ s5OpNodes a := by cases a <;> (simp only [s5OpNodes]; omega)
      rcases hop a (by omega) ha_s with ⟨ha_w, ha_v, ha_df, ha_ds, ha_bw, ha_bc, ha_be, ha_ce⟩
      rcases ihr (by omega) hr_s with ⟨hr_v, hr_df, hr_ds, hr_bw, hr_bc, hr_be, hr_ce, hr_mem, hr_f1⟩
      refine ⟨fun side ⟨hw, hv, hvr⟩ => ⟨by rw [ha_w, hw], ha_v hv, hr_v side hvr⟩,
        by simp [s5OpsFlip, s5OpsDF, ha_df, hr_df],
        by simp [s5OpsFlip, s5OpsDS, ha_ds, hr_ds],
        by simp [s5OpsFlip, s5OpsDBW, s5OpsDBC, ha_bw, hr_bw],
        by simp [s5OpsFlip, s5OpsDBW, s5OpsDBC, ha_bc, hr_bc],
        by simp [s5OpsFlip, s5OpsBExt, s5OpsCExt, ha_be, hr_be],
        by simp [s5OpsFlip, s5OpsBExt, s5OpsCExt, ha_ce, hr_ce],
        fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact ⟨a, List.mem_cons_self, rfl, ha_df⟩
          · rcases hr_mem q hqr with ⟨p, hp, hqp, hdf⟩
            exact ⟨p, List.mem_cons_of_mem a hp, hqp, hdf⟩,
        by simp only [s5OpsFlip, List.filter_cons, ha_df]; split_ifs <;> simp [hr_f1]⟩


private def s5ItemFlip (it : S5Item) : S5Item := ⟨it.deg, s5OpsFlip it.ops⟩


private lemma s5ItemFlip_props (it : S5Item) (hsym : s5OpsSym it.ops) :
    (s5ItemFlip it).deg = it.deg ∧
    (s5ItemFlip it).dF = it.dF ∧
    (s5ItemFlip it).ds = it.ds ∧
    (s5ItemFlip it).dbw = it.dbc ∧
    (s5ItemFlip it).dbc = it.dbw ∧
    (s5ItemFlip it).bExt = it.cExt ∧
    (s5ItemFlip it).cExt = it.bExt ∧
    s5ItemU1 (s5ItemFlip it) = s5ItemU1 it ∧
    ((s5ItemFlip it).ops = [] ↔ it.ops = []) ∧
    (∀ side, it.valid side → (s5ItemFlip it).valid (!side)) ∧
    (∀ q ∈ (s5ItemFlip it).ops, ∃ p ∈ it.ops, q = s5OpFlip p ∧ s5OpDF q = s5OpDF p) := by
  rcases (s5OpFlip_props (s5OpsNodes it.ops)).2 it.ops le_rfl hsym with
    ⟨hv, hdf, hds, hbw, hbc, hbe, hce, hmem, hf1⟩
  refine ⟨rfl, hdf, hds, hbw, hbc, hbe, hce, hf1,
    by cases h : it.ops <;> simp [s5ItemFlip, s5OpsFlip, h],
    fun side ⟨h2, hvo⟩ => ⟨h2, hv side hvo⟩, hmem⟩


private lemma s5ItemsFlip_agg (L : List S5Item) (hsym : ∀ it ∈ L, s5OpsSym it.ops) :
    (L.map s5ItemFlip).length = L.length ∧
    ((L.map s5ItemFlip).map S5Item.deg) = L.map S5Item.deg ∧
    s5ItemsDF (L.map s5ItemFlip) = s5ItemsDF L ∧
    s5ItemsDS (L.map s5ItemFlip) = s5ItemsDS L ∧
    s5ItemsU1 (L.map s5ItemFlip) = s5ItemsU1 L ∧
    s5ItemsWMs (L.map s5ItemFlip) = s5ItemsCMs L ∧
    s5ItemsCMs (L.map s5ItemFlip) = s5ItemsWMs L ∧
    s5ItemsBExt (L.map s5ItemFlip) = s5ItemsCExt L ∧
    s5ItemsCExt (L.map s5ItemFlip) = s5ItemsBExt L := by
  induction L with
  | nil => simp [s5ItemsDF, s5ItemsDS, s5ItemsU1, s5ItemsWMs, s5ItemsCMs, s5ItemsBExt, s5ItemsCExt]
  | cons a r ih =>
    rcases s5ItemFlip_props a (hsym a (by simp)) with ⟨hdeg, hdf, hds, hbw, hbc, hbe, hce, hu1, _, _, _⟩
    rcases ih (fun x hx => hsym x (by simp [hx])) with ⟨hl, hdg, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨by simp [hl], by simp [hdeg, hdg],
      by simp only [s5ItemsDF, List.map_cons, List.sum_cons] at h1 ⊢; rw [hdf, h1],
      by simp only [s5ItemsDS, List.map_cons, List.sum_cons] at h2 ⊢; rw [hds, h2],
      by simp only [s5ItemsU1, List.map_cons, List.sum_cons] at h3 ⊢; rw [hu1, h3],
      by simp only [s5ItemsWMs, s5ItemsCMs, List.map_cons, ← Multiset.cons_coe] at h4 ⊢; rw [hdeg, hbw, h4],
      by simp only [s5ItemsWMs, s5ItemsCMs, List.map_cons, ← Multiset.cons_coe] at h5 ⊢; rw [hdeg, hbc, h5],
      by simp only [s5ItemsBExt, s5ItemsCExt, List.map_cons, List.sum_cons, hbe] at h6 ⊢; rw [h6],
      by simp only [s5ItemsBExt, s5ItemsCExt, List.map_cons, List.sum_cons, hce] at h7 ⊢; rw [h7]⟩


private lemma s5_F3A_flip_sol {d p q t sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hb_sym : ∀ it ∈ b_cur, s5OpsSym it.ops) (hc_sym : ∀ it ∈ c_in, s5OpsSym it.ops)
    (hsol : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS (c_in.map s5ItemFlip) + s5ItemsDS (b_cur.map s5ItemFlip)) 1 ∧
      fullCycleType y = s5ItemsWMs (c_in.map s5ItemFlip) + s5ItemsBExt (c_in.map s5ItemFlip) +
        s5ItemsBExt (b_cur.map s5ItemFlip) + Multiset.replicate c₁ 1 ∧
      fullCycleType z = s5ItemsCMs (b_cur.map s5ItemFlip) + s5ItemsCExt (c_in.map s5ItemFlip) +
        s5ItemsCExt (b_cur.map s5ItemFlip) + Multiset.replicate b₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases s5ItemsFlip_agg b_cur hb_sym with ⟨_, _, _, hb_ds, _, _, hb_cm, hb_be, hb_ce⟩
  rcases s5ItemsFlip_agg c_in hc_sym with ⟨_, _, _, hc_ds, _, hc_wm, _, hc_be, hc_ce⟩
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
    intro i j; rcases htr i j with ⟨g, hg, hij⟩; exact ⟨g, hsub hg, hij⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, ?_, ?_, ?_, hxyz', htr'⟩
  · rw [fullCycleType_inv, hx, hb_ds, hc_ds, add_right_comm]
  · rw [fullCycleType_inv, hz, hb_cm, hb_ce, hc_ce]; abel
  · rw [fullCycleType_inv, hy, hc_wm, hc_be, hb_be]; abel


/-! ###### Part 5g.4a: `F3-A` Flip Property Transfer & `both_dirty` Finisher -/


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


private lemma s5_flip_lex_pw (L : List S5Item) (hlex : List.Pairwise s5LexItems L)
    (hsym : ∀ it ∈ L, s5OpsSym it.ops) :
    List.Pairwise s5LexItems (L.map s5ItemFlip) := by
  induction L with
  | nil => simp
  | cons a r ih =>
    rcases List.pairwise_cons.mp hlex with ⟨ha, hr⟩
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun x hx => ?_, ih hr (fun z hz => hsym z (by simp [hz]))⟩
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have hpa := s5ItemFlip_props a (hsym a (by simp))
    have hpb := s5ItemFlip_props b (hsym b (by simp [hb]))
    have hab := ha b hb
    dsimp only [s5LexItems] at hab ⊢
    rw [hpa.1, hpa.2.1, hpb.1, hpb.2.1]; exact hab


private lemma s5_flip_d2_inv (L : List S5Item) (hsym : ∀ it ∈ L, s5OpsSym it.ops)
    (hd2 : ∀ z ∈ L, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ L.erase z, z.dF ≤ w.dF + 1) :
    ∀ z ∈ L.map s5ItemFlip, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ (L.map s5ItemFlip).erase z, z.dF ≤ w.dF + 1 := by
  intro z hz hz2
  rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
  have hpa := s5ItemFlip_props a (hsym a ha)
  rcases hd2 a ha (by rw [← hpa.1]; exact hz2) with h0 | ⟨w, hw_er, haw⟩
  · left; rw [hpa.2.1, h0]
  · right
    have hw_in : w ∈ L := List.mem_of_mem_erase hw_er
    have hpw := s5ItemFlip_props w (hsym w hw_in)
    have hms_er : (a ::ₘ (L.erase a : Multiset S5Item)) = (L : Multiset S5Item) :=
      Multiset.cons_erase (Multiset.mem_coe.mpr ha)
    have hmap_er : (s5ItemFlip a ::ₘ ((L.erase a).map s5ItemFlip : Multiset S5Item)) =
        (L.map s5ItemFlip : Multiset S5Item) := by
      rw [← Multiset.map_coe, ← Multiset.map_cons, hms_er, Multiset.map_coe]
    have hmap_er2 : ((L.map s5ItemFlip).erase (s5ItemFlip a) : Multiset S5Item) =
        ((L.erase a).map s5ItemFlip : Multiset S5Item) := by
      have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr (List.mem_map_of_mem (f := s5ItemFlip) ha))
      exact (Multiset.cons_inj_right (s5ItemFlip a)).mp (h1.trans hmap_er.symm)
    refine ⟨s5ItemFlip w, Multiset.mem_coe.mp (by rw [hmap_er2]; exact Multiset.mem_coe.mpr (List.mem_map_of_mem hw_er)), ?_⟩
    rw [hpa.2.1, hpw.2.1]; exact haw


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


private lemma s5_list_432_counts {L : List S5Item}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
    (hrng : ∀ z ∈ L, 2 ≤ z.deg ∧ z.deg ≤ 4) :
    let n4 := (L.filter (fun z => decide (z.deg = 4))).length
    let n3 := (L.filter (fun z => decide (z.deg = 3))).length
    let n2 := (L.filter (fun z => decide (z.deg = 2))).length
    n4 + n3 + n2 = L.length ∧
    (L.map (fun z => z.deg - 2)).sum = 2 * n4 + n3 ∧
    (∀ i (hi : i < L.length), i < n4 → (L[i]'hi).deg = 4) ∧
    (∀ i (hi : i < L.length), n4 ≤ i → i < n4 + n3 → (L[i]'hi).deg = 3) ∧
    (∀ i (hi : i < L.length), n4 + n3 ≤ i → (L[i]'hi).deg = 2) := by
  have hsum : (L.filter (fun z => decide (z.deg = 4))).length +
      (L.filter (fun z => decide (z.deg = 3))).length +
      (L.filter (fun z => decide (z.deg = 2))).length = L.length ∧
      (L.map (fun z => z.deg - 2)).sum =
        2 * (L.filter (fun z => decide (z.deg = 4))).length +
        (L.filter (fun z => decide (z.deg = 3))).length := by
    induction L with
    | nil => simp
    | cons a tl ih =>
      rcases List.pairwise_cons.mp hpw with ⟨_, htl⟩
      have hsub := ih htl (fun z hz => hrng z (by simp [hz]))
      have ha := hrng a (by simp)
      rcases (show a.deg = 4 ∨ a.deg = 3 ∨ a.deg = 2 by clear * - ha; omega) with h4 | h3 | h2
      · simp [h4]; clear * - hsub; omega
      · simp [h3]; clear * - hsub; omega
      · simp [h2]; clear * - hsub; omega
  have htk4 := s5_list_deg_count_take hpw (fun z hz => (hrng z hz).2)
  have hge3 : L.filter (fun z => decide (3 ≤ z.deg)) =
      L.take ((L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length) := by
    have hlen : (L.filter (fun z => decide (3 ≤ z.deg))).length =
        (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
      clear htk4 hsum hpw; induction L with
      | nil => simp
      | cons a tl ih =>
        have ha := hrng a (by simp); have htl := ih (fun z hz => hrng z (by simp [hz]))
        rcases (show a.deg = 4 ∨ a.deg = 3 ∨ a.deg = 2 by clear * - ha; omega) with h4 | h3 | h2
        · simp [h4]; clear * - htl; omega
        · simp [h3]; clear * - htl; omega
        · simp [h2]; clear * - htl; omega
    rw [← hlen]; clear hlen htk4 hsum
    induction L with
    | nil => simp
    | cons a tl ih =>
      rcases List.pairwise_cons.mp hpw with ⟨ha, htl⟩
      by_cases h : 3 ≤ a.deg
      · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
        congr 1; exact ih htl (fun z hz => hrng z (by simp [hz]))
      · have hn : tl.filter (fun z => decide (3 ≤ z.deg)) = [] :=
          List.filter_eq_nil_iff.mpr (fun z hz => by have := ha z hz; simp; clear * - this h; omega)
        rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]
  refine ⟨hsum.1, hsum.2, ?_, ?_, ?_⟩
  · intro i hi hlt
    have hm : L[i]'hi ∈ L.take (L.filter (fun z => decide (z.deg = 4))).length :=
      List.mem_iff_getElem.mpr ⟨i, by simp; exact ⟨hlt, hi⟩, by simp⟩
    rw [← htk4] at hm; simpa using (List.mem_filter.mp hm).2
  · intro i hi hge hlt
    have h3 : 3 ≤ (L[i]'hi).deg := by
      have hm : L[i]'hi ∈ L.take ((L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length) :=
        List.mem_iff_getElem.mpr ⟨i, by simp; exact ⟨hlt, hi⟩, by simp⟩
      rw [← hge3] at hm; simpa using (List.mem_filter.mp hm).2
    have hne4 : (L[i]'hi).deg ≠ 4 := by
      intro heq4
      have hsp : L = L.take (i + 1) ++ L.drop (i + 1) := (List.take_append_drop (i + 1) L).symm
      have hflt : (L.take (i + 1)).filter (fun z => decide (z.deg = 4)) = L.take (i + 1) :=
        List.filter_eq_self.mpr (fun a ha => by
          rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
          simp only [List.getElem_take, decide_eq_true_eq]
          have hub := (hrng _ (List.getElem_mem (l := L) (n := j) (by simp at hj; clear * - hj hi; omega))).2
          by_cases hje : j = i
          · subst hje; exact heq4
          · have := list_pairwise_ge_getElem hpw (i := j) (j := i) (by simp at hj; clear * - hj hje; omega) hi
            clear * - this hub heq4; omega)
      have hle : (L.take (i + 1)).length ≤ (L.filter (fun z => decide (z.deg = 4))).length := by
        (conv_rhs => rw [hsp, List.filter_append, hflt]); rw [List.length_append]; omega
      simp only [List.length_take, Nat.min_eq_left (show i + 1 ≤ L.length by clear * - hi; omega)] at hle
      clear * - hle hge; omega
    have hub := (hrng _ (List.getElem_mem hi)).2
    clear * - h3 hne4 hub; omega
  · intro i hi hge
    have hlb := (hrng _ (List.getElem_mem hi)).1
    have hlt3 : (L[i]'hi).deg < 3 := by
      by_contra h3; push Not at h3
      have hsp : L = L.take (i + 1) ++ L.drop (i + 1) := (List.take_append_drop (i + 1) L).symm
      have hflt : (L.take (i + 1)).filter (fun z => decide (3 ≤ z.deg)) = L.take (i + 1) :=
        List.filter_eq_self.mpr (fun a ha => by
          rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
          simp only [List.getElem_take, decide_eq_true_eq]
          by_cases hje : j = i
          · subst hje; exact h3
          · have := list_pairwise_ge_getElem hpw (i := j) (j := i) (by simp at hj; clear * - hj hje; omega) hi
            clear * - this h3; omega)
      have hle : (L.take (i + 1)).length ≤ (L.filter (fun z => decide (3 ≤ z.deg))).length := by
        (conv_rhs => rw [hsp, List.filter_append, hflt]); rw [List.length_append]; omega
      have hlen3 : (L.filter (fun z => decide (3 ≤ z.deg))).length =
          (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length := by
        rw [hge3, List.length_take]; clear * - hsum; omega
      simp only [List.length_take, Nat.min_eq_left (show i + 1 ≤ L.length by clear * - hi; omega), hlen3] at hle
      clear * - hle hge; omega
    clear * - hlb hlt3; omega


private lemma s5_F3A_EQ4_loop :
    ∀ (k_rem : ℕ) {M b₁ c₁ sr a4 a3 a2 c4 c3 c2 B_hi C_hi : ℕ} (b c : List S5Item)
      (hM4 : 4 ≤ M) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (_ha4 : 1 ≤ a4) (_ha2 : 1 ≤ a2)
      (hbl : b.length = M) (hcl : c.length = M),
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 4) → (∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 4) →
      (b.filter (fun z => decide (z.deg = 4))).length = a4 →
      (b.filter (fun z => decide (z.deg = 3))).length = a3 →
      (b.filter (fun z => decide (z.deg = 2))).length = a2 →
      (c.filter (fun z => decide (z.deg = 4))).length = c4 →
      (c.filter (fun z => decide (z.deg = 3))).length = c3 →
      (hc2e : (c.filter (fun z => decide (z.deg = 2))).length = c2) →
      a4 + b₁ + k_rem = c4 →
      k_rem + 3 ≤ a3 → (hc2_lb : k_rem + 2 ≤ c2) → k_rem ≤ sr →
      (∀ it ∈ b, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) →
      (∀ it ∈ c, it.deg = 4 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) →
      (∀ it ∈ c, it.deg = 2 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) →
      (∀ it ∈ c, it.deg = 3 → (∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∨
        ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + B_hi + C_hi ∧
          (∀ q ∈ rest, ∃ x, q = S5Op.attachW x []) ∧ s5OpsDF rest ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF) →
      (∀ it ∈ b, it.deg = 3 → B_hi ≤ it.dF) →
      (∀ it ∈ c, it.deg = 2 → C_hi ≤ it.dF) →
      (0 < C_hi → C_hi ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF + 1) →
      (∀ z ∈ b, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (b[0]'(by clear * - hM4 hbl; omega)).dF + 1) →
      (∀ z ∈ c, z.deg = 2 → z.ops ≠ [] → z.dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF + 1) →
      ((∀ z ∈ b, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ c, z.deg = 2 → z.ops = [])) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c ≤ M + c₁ →
      ∃ (bf cf : List S5Item) (Bf Cf : ℕ) (hbf_l : bf.length = M - k_rem) (hcf_l : cf.length = M - k_rem),
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4) ∧ (∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 4) ∧
        (bf.filter (fun z => decide (z.deg = 4))).length = a4 ∧
        (bf.filter (fun z => decide (z.deg = 3))).length = a3 - k_rem ∧
        (bf.filter (fun z => decide (z.deg = 2))).length = a2 ∧
        (cf.filter (fun z => decide (z.deg = 4))).length = a4 + b₁ ∧
        (cf.filter (fun z => decide (z.deg = 3))).length = c3 + k_rem ∧
        (cf.filter (fun z => decide (z.deg = 2))).length = c2 - k_rem ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x []) ∧
        (∀ it ∈ cf, it.deg = 4 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∧
        (∀ it ∈ cf, it.deg = 2 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∧
        (∀ it ∈ cf, it.deg = 3 → (∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∨
          ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧
            (∀ q ∈ rest, ∃ x, q = S5Op.attachW x []) ∧ s5OpsDF rest ≤ (cf[0]'(by have := List.length_filter_le (p := fun z : S5Item => decide (z.deg = 2)) c; clear * - this hcl hc2e hc2_lb hcf_l; omega)).dF) ∧
        (∀ it ∈ bf, it.deg = 3 → Bf ≤ it.dF) ∧
        (∀ it ∈ cf, it.deg = 2 → Cf ≤ it.dF) ∧
        (0 < Cf → Cf ≤ (cf[0]'(by have := List.length_filter_le (p := fun z : S5Item => decide (z.deg = 2)) c; clear * - this hcl hc2e hc2_lb hcf_l; omega)).dF + 1) ∧
        (∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(by have := List.length_filter_le (p := fun z : S5Item => decide (z.deg = 2)) c; clear * - this hcl hc2e hc2_lb hbf_l; omega)).dF + 1) ∧
        (∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cf[0]'(by have := List.length_filter_le (p := fun z : S5Item => decide (z.deg = 2)) c; clear * - this hcl hc2e hc2_lb hcf_l; omega)).dF + 1) ∧
        ((∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = [])) ∧
        (bf.map S5Item.deg).sum = (2 * (M - k_rem) + 1) + (sr - k_rem) + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        (sr - k_rem) + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * (M - k_rem) + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        (sr - k_rem) + 3 ≤ (M - k_rem) + c₁ ∧ (sr - k_rem) + 3 ≤ (M - k_rem) + b₁ ∧
        3 + (sr - k_rem) + s5ItemsDF bf ≤ (M - k_rem) + b₁ ∧
        3 + (sr - k_rem) + s5ItemsU1 cf ≤ (M - k_rem) + c₁ ∧
        s5ItemsDF c + 2 * k_rem ≤ s5ItemsDF cf ∧
        s5ItemsU1 cf ≤ s5ItemsU1 c := by
  intro k_rem
  induction k_rem with
  | zero =>
    intro M b₁ c₁ sr a4 a3 a2 c4 c3 c2 B_hi C_hi b c hM4 hb1 hc1 ha4 ha2 hbl hcl hblex hclex
      hball hcall hbr hcr ha4e ha3e ha2e hc4e hc3e hc2e hc4_rel ha3_lb hc2_lb hsr_lb
      hbatt hc4att hc2att hc3inv hBhi hChi hChi_top hbd2t hcd2t hone2 hs1 hs2 hsrc hsrb hubb hubc
    refine ⟨b, c, B_hi, C_hi, by simpa using hbl, by simpa using hcl, hblex, hclex, hball, hcall,
      hbr, hcr, ha4e, by simpa using ha3e, ha2e, by clear * - hc4e hc4_rel; omega, by simpa using hc3e,
      by simpa using hc2e, hbatt, hc4att, hc2att, hc3inv, hBhi, hChi, hChi_top, hbd2t, hcd2t, hone2,
      by simpa using hs1, hs2, rfl, rfl, by simp, by simp, by simpa using hsrc, by simpa using hsrb,
      by simpa using hubb, by simpa using hubc, by omega, le_rfl⟩
  | succ k ih =>
    intro M b₁ c₁ sr a4 a3 a2 c4 c3 c2 B_hi C_hi b c hM4 hb1 hc1 ha4 ha2 hbl hcl hblex hclex
      hball hcall hbr hcr ha4e ha3e ha2e hc4e hc3e hc2e hc4_rel ha3_lb hc2_lb hsr_lb
      hbatt hc4att hc2att hc3inv hBhi hChi hChi_top hbd2t hcd2t hone2 hs1 hs2 hsrc hsrb hubb hubc
    have hbpw : List.Pairwise (fun x y => x.deg ≥ y.deg) b := hblex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun x y => x.deg ≥ y.deg) c := hclex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    rcases s5_list_432_counts hbpw hbr with ⟨hb_tot, _, hb_4, hb_3, hb_2⟩
    rcases s5_list_432_counts hcpw hcr with ⟨hc_tot, _, hc_4, hc_3, hc_2⟩
    rw [ha4e, ha3e, ha2e, hbl] at hb_tot; rw [hc4e, hc3e, hc2e, hcl] at hc_tot
    have hM5 : 5 ≤ M := by clear * - hb_tot ha4 ha2 ha3_lb; omega
    let jb := a4 + a3 - 1
    let hc := c4 - 1
    let jc := M - 1
    have hjbM : jb < M := by dsimp only [jb]; clear * - hb_tot ha2 ha3_lb; omega
    have hhcM : hc < M := by dsimp only [hc]; clear * - hc_tot hc4_rel hb1 ha4; omega
    have hjcM : jc < M := by dsimp only [jc]; clear * - hM5; omega
    have hhc_pos : 1 ≤ hc := by dsimp only [hc]; clear * - hc4_rel hb1 ha4; omega
    have hjc_ne : jc ≠ hc := by dsimp only [jc, hc]; clear * - hc_tot hc2_lb; omega
    have hjb_deg : (b[jb]'(by clear * - hjbM hbl; omega)).deg = 3 := by
      have := hb_3 jb (by clear * - hjbM hbl; omega) (by rw [ha4e]; dsimp only [jb]; clear * - ha3_lb; omega)
        (by rw [ha4e, ha3e]; dsimp only [jb]; clear * - ha3_lb; omega); exact this
    have hhc_deg : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = 4 := by
      have := hc_4 hc (by clear * - hhcM hcl; omega) (by rw [hc4e]; dsimp only [hc]; clear * - hc4_rel hb1 ha4; omega); exact this
    have hjc_deg : ((c)[jc]'(by clear * - hjcM hcl; omega)).deg = 2 := by
      have := hc_2 jc (by clear * - hjcM hcl; omega) (by rw [hc4e, hc3e]; dsimp only [jc]; clear * - hc_tot hc2_lb; omega); exact this
    have hb0_deg : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4 := by
      have := hb_4 0 (by clear * - hM4 hbl; omega) (by rw [ha4e]; clear * - ha4; omega); exact this
    have hc0_deg : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 4 := by
      have := hc_4 0 (by clear * - hM4 hcl; omega) (by rw [hc4e]; clear * - hc4_rel hb1 ha4; omega); exact this
    have hjb_min : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg = 3 →
        (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ (b[i]'(by clear * - hi hbl; omega)).dF := fun i hi hd3 => by
      have hi_le : i ≤ jb := by
        by_contra hgt; push Not at hgt
        have h2 := hb_2 i (by clear * - hi hbl; omega) (by rw [ha4e, ha3e]; dsimp only [jb] at hgt; clear * - hgt ha3_lb; omega)
        clear * - h2 hd3; omega
      by_cases he : i = jb; subst he; exact le_rfl
      have hrel := List.pairwise_iff_getElem.mp hblex i jb (by clear * - hi hbl; omega) (by clear * - hjbM hbl; omega) (by clear * - hi_le he; omega)
      dsimp only [s5LexItems] at hrel; clear * - hrel hd3 hjb_deg; omega
    have hjc_min : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg = 2 →
        ((c)[jc]'(by clear * - hjcM hcl; omega)).dF ≤ ((c)[i]'(by clear * - hi hcl; omega)).dF := fun i hi hd2 => by
      by_cases he : i = jc; subst he; exact le_rfl
      have hrel := List.pairwise_iff_getElem.mp hclex i jc (by clear * - hi hcl; omega) (by clear * - hjcM hcl; omega) (by dsimp only [jc] at he ⊢; clear * - hi he; omega)
      dsimp only [s5LexItems] at hrel; clear * - hrel hd2 hjc_deg; omega
    have hhc_le0 : ((c)[hc]'(by clear * - hhcM hcl; omega)).dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF := by
      have hrel := List.pairwise_iff_getElem.mp hclex 0 hc (by clear * - hM4 hcl; omega) (by clear * - hhcM hcl; omega) (by clear * - hhc_pos; omega)
      dsimp only [s5LexItems] at hrel; clear * - hrel hc0_deg hhc_deg; omega
    rcases s5_pk_step_pairC_host b c hM4 hbl hcl hball hcall hjbM hhcM hjcM hjc_ne
        ⟨0, by clear * - hM4; omega, by dsimp only [jb]; clear * - ha4 ha3_lb; omega, by clear * - hb0_deg; omega⟩
        (Or.inl (by clear * - hhc_deg hjb_deg hjc_deg; omega))
        (by clear * - hjb_deg hjc_deg; omega) (by clear * - hhc_deg hjb_deg hjc_deg; omega)
        (by clear * - hjb_deg hsr_lb; omega) hs1 hs2 hsrc hsrb with
      ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, _, hcnlex, hcn_all, _, hc_host_in,
       hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
    let bj := b[jb]'(by clear * - hjbM hbl; omega)
    let ch := (c)[hc]'(by clear * - hhcM hcl; omega)
    let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
    let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let ch' : S5Item := ⟨ch.deg - (bj.deg - cj.deg), op :: ch.ops⟩
    change ch' ∈ cn at hc_host_in
    change bj ::ₘ (bn : Multiset S5Item) = (b : Multiset S5Item) at hbn_eq
    change cj ::ₘ ch ::ₘ (cn : Multiset S5Item) = ch' ::ₘ (c : Multiset S5Item) at hcn_eq
    have hch'_deg : ch'.deg = 3 := by dsimp only [ch', ch, bj, cj]; clear * - hhc_deg hjb_deg hjc_deg; omega
    have hop_df : s5OpDF op = 2 + bj.dF + cj.dF := rfl
    have hsr_sub : sr - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2) = sr - 1 := by clear * - hjb_deg; omega
    rw [hsr_sub] at hs1' hds' hsrc' hsrb'
    have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
      have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
    have hbn_flt : ∀ D, (bn.filter (fun z => decide (z.deg = D))).length + (if D = 3 then 1 else 0) =
        (b.filter (fun z => decide (z.deg = D))).length := fun D => by
      let P : S5Item → Prop := fun z => z.deg = D
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbn_eq
      have hbjD : P bj ↔ D = 3 := by dsimp only [P, bj]; rw [hjb_deg]; exact eq_comm
      by_cases hD : D = 3
      · rw [Multiset.filter_cons_of_pos _ (hbjD.mpr hD), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
          Multiset.coe_card, Multiset.coe_card] at h1
        rw [if_pos hD]; exact h1
      · rw [Multiset.filter_cons_of_neg _ (mt hbjD.mp hD), Multiset.filter_coe, Multiset.filter_coe,
          Multiset.coe_card, Multiset.coe_card] at h1
        rw [if_neg hD, add_zero]; exact h1
    have hcn_flt : ∀ D, (cn.filter (fun z => decide (z.deg = D))).length + (if D = 2 then 1 else 0) + (if D = 4 then 1 else 0) =
        (c.filter (fun z => decide (z.deg = D))).length + (if D = 3 then 1 else 0) := fun D => by
      let P : S5Item → Prop := fun z => z.deg = D
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
      have hcjD : P cj ↔ D = 2 := by dsimp only [P, cj]; rw [hjc_deg]; exact eq_comm
      have hchD : P ch ↔ D = 4 := by dsimp only [P, ch]; rw [hhc_deg]; exact eq_comm
      have hch'D : P ch' ↔ D = 3 := by dsimp only [P]; rw [hch'_deg]; exact eq_comm
      by_cases h2 : D = 2
      · rw [Multiset.filter_cons_of_pos _ (hcjD.mpr h2), Multiset.filter_cons_of_neg _ (mt hchD.mp (by omega)),
          Multiset.filter_cons_of_neg _ (mt hch'D.mp (by omega)), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
          Multiset.coe_card, Multiset.coe_card] at h1
        rw [if_pos h2, if_neg (by omega), if_neg (by omega)]; clear * - h1; omega
      · by_cases h4 : D = 4
        · rw [Multiset.filter_cons_of_neg _ (mt hcjD.mp h2), Multiset.filter_cons_of_pos _ (hchD.mpr h4),
            Multiset.filter_cons_of_neg _ (mt hch'D.mp (by omega)), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
            Multiset.coe_card, Multiset.coe_card] at h1
          rw [if_neg h2, if_pos h4, if_neg (by omega)]; clear * - h1; omega
        · by_cases h3 : D = 3
          · rw [Multiset.filter_cons_of_neg _ (mt hcjD.mp h2), Multiset.filter_cons_of_neg _ (mt hchD.mp h4),
              Multiset.filter_cons_of_pos _ (hch'D.mpr h3), Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
              Multiset.coe_card, Multiset.coe_card] at h1
            rw [if_neg h2, if_neg h4, if_pos h3]; clear * - h1; omega
          · rw [Multiset.filter_cons_of_neg _ (mt hcjD.mp h2), Multiset.filter_cons_of_neg _ (mt hchD.mp h4),
              Multiset.filter_cons_of_neg _ (mt hch'D.mp h3), Multiset.filter_coe, Multiset.filter_coe,
              Multiset.coe_card, Multiset.coe_card] at h1
            rw [if_neg h2, if_neg h4, if_neg h3]; clear * - h1; omega
    have hbn_r : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => hbr it (hbn_sub it hit)
    have hcn_r : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
      have hm : it ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · clear * - hch'_deg; omega
      · exact hcr it (Multiset.mem_coe.mp hcur)
    have hbn_pw : List.Pairwise (fun x y => x.deg ≥ y.deg) bn := hbnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hcn_pw : List.Pairwise (fun x y => x.deg ≥ y.deg) cn := hcnlex.imp (fun {x y} h => by dsimp only [s5LexItems] at h; omega)
    have hbn4e : (bn.filter (fun z => decide (z.deg = 4))).length = a4 := by have := hbn_flt 4; simp [ha4e] at this; exact this
    have hbn3e : (bn.filter (fun z => decide (z.deg = 3))).length = a3 - 1 := by have := hbn_flt 3; simp [ha3e] at this; clear * - this ha3_lb; omega
    have hbn2e : (bn.filter (fun z => decide (z.deg = 2))).length = a2 := by have := hbn_flt 2; simp [ha2e] at this; exact this
    have hcn4e : (cn.filter (fun z => decide (z.deg = 4))).length = c4 - 1 := by have := hcn_flt 4; simp [hc4e] at this; clear * - this hc4_rel hb1 ha4; omega
    have hcn3e : (cn.filter (fun z => decide (z.deg = 3))).length = c3 + 1 := by have := hcn_flt 3; simp [hc3e] at this; exact this
    have hcn2e : (cn.filter (fun z => decide (z.deg = 2))).length = c2 - 1 := by have := hcn_flt 2; simp [hc2e] at this; clear * - this hc2_lb; omega
    have hbn0_4 : (bn[0]'(by clear * - hM5 hbnl; omega)).deg = 4 := by
      rcases s5_list_432_counts hbn_pw hbn_r with ⟨_, _, h4, _, _⟩
      exact h4 0 (by clear * - hM5 hbnl; omega) (by rw [hbn4e]; clear * - ha4; omega)
    have hcn0_4 : (cn[0]'(by clear * - hM5 hcnl; omega)).deg = 4 := by
      rcases s5_list_432_counts hcn_pw hcn_r with ⟨_, _, h4, _, _⟩
      exact h4 0 (by clear * - hM5 hcnl; omega) (by rw [hcn4e]; clear * - hc4_rel hb1 ha4; omega)
    have hbn0_df : (bn[0]'(by clear * - hM5 hbnl; omega)).dF = (b[0]'(by clear * - hM4 hbl; omega)).dF := by
      have hb0_in : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
        have hm : b[0]'(by clear * - hM4 hbl; omega) ∈ (bj ::ₘ (bn : Multiset S5Item)) := by
          rw [hbn_eq]; exact Multiset.mem_coe.mpr (List.getElem_mem _)
        rcases Multiset.mem_cons.mp hm with heq | hmem
        · exfalso; have := congrArg S5Item.deg heq; dsimp only [bj] at this; clear * - this hb0_deg hjb_deg; omega
        · exact Multiset.mem_coe.mp hmem
      have hle1 : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM5 hbnl; omega)).dF := by
        rcases List.getElem_of_mem hb0_in with ⟨j, hj, hj_eq⟩
        by_cases hj0 : j = 0; subst hj0; rw [hj_eq]
        have hrel := List.pairwise_iff_getElem.mp hbnlex 0 j (by clear * - hM5 hbnl; omega) hj (by clear * - hj0; omega)
        rw [hj_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hbn0_4 hb0_deg; omega
      have hle2 : (bn[0]'(by clear * - hM5 hbnl; omega)).dF ≤ (b[0]'(by clear * - hM4 hbl; omega)).dF := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (n := 0) (by clear * - hM5 hbnl; omega))) with ⟨j, hj, hj_eq⟩
        by_cases hj0 : j = 0; subst hj0; rw [hj_eq]
        have hrel := List.pairwise_iff_getElem.mp hblex 0 j (by clear * - hM4 hbl; omega) hj (by clear * - hj0; omega)
        rw [hj_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hbn0_4 hb0_deg; omega
      clear * - hle1 hle2; omega
    have hcn0_df : (cn[0]'(by clear * - hM5 hcnl; omega)).dF = ((c)[0]'(by clear * - hM4 hcl; omega)).dF := by
      have hcn0_in : cn[0]'(by clear * - hM5 hcnl; omega) ∈ c := by
        have hm : cn[0]'(by clear * - hM5 hcnl; omega) ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [List.getElem_mem]
        rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with heq | hcur
        · exfalso; have := congrArg S5Item.deg heq; clear * - this hcn0_4 hch'_deg; omega
        · exact Multiset.mem_coe.mp hcur
      have hle2 : (cn[0]'(by clear * - hM5 hcnl; omega)).dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF := by
        rcases List.getElem_of_mem hcn0_in with ⟨j, hj, hj_eq⟩
        by_cases hj0 : j = 0; subst hj0; rw [hj_eq]
        have hrel := List.pairwise_iff_getElem.mp hclex 0 j (by clear * - hM4 hcl; omega) hj (by clear * - hj0; omega)
        rw [hj_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hcn0_4 hc0_deg; omega
      have hle1 : ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ (cn[0]'(by clear * - hM5 hcnl; omega)).dF := by
        by_cases heq_df : ch.dF = ((c)[0]'(by clear * - hM4 hcl; omega)).dF
        · rcases List.getElem_of_mem hcn0_in with ⟨j, hj, hj_eq⟩
          have hj_le : j ≤ hc := by
            by_contra hgt; push Not at hgt
            have hlt4 : ((c)[j]'hj).deg < 4 := by
              have hne : j < c4 → False := fun h => by dsimp only [hc] at hgt; clear * - h hgt; omega
              by_cases h3 : j < c4 + c3
              · have := hc_3 j hj (by rw [hc4e]; dsimp only [hc] at hgt; clear * - hgt; omega) (by rw [hc4e, hc3e]; exact h3); clear * - this; omega
              · have := hc_2 j hj (by rw [hc4e, hc3e]; clear * - h3; omega); clear * - this; omega
            rw [hj_eq] at hlt4; clear * - hlt4 hcn0_4; omega
          by_cases hje : j = hc
          · subst hje; rw [← hj_eq, heq_df]
          · have hrel := List.pairwise_iff_getElem.mp hclex j hc hj (by clear * - hhcM hcl; omega) (by clear * - hj_le hje; omega)
            rw [hj_eq] at hrel; dsimp only [s5LexItems] at hrel; dsimp only [ch] at heq_df; clear * - hrel hcn0_4 hhc_deg heq_df; omega
        · have hc0_in : (c)[0]'(by clear * - hM4 hcl; omega) ∈ cn := by
            have hm : (c)[0]'(by clear * - hM4 hcl; omega) ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by
              rw [hcn_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr (List.getElem_mem _))
            rcases Multiset.mem_cons.mp hm with h1 | hm2
            · exfalso; have := congrArg S5Item.deg h1; dsimp only [cj] at this; clear * - this hc0_deg hjc_deg; omega
            · rcases Multiset.mem_cons.mp hm2 with h2 | hm3
              · exfalso; exact heq_df (congrArg S5Item.dF h2).symm
              · exact Multiset.mem_coe.mp hm3
          rcases List.getElem_of_mem hc0_in with ⟨j, hj, hj_eq⟩
          by_cases hj0 : j = 0; subst hj0; rw [hj_eq]
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 j (by clear * - hM5 hcnl; omega) hj (by clear * - hj0; omega)
          rw [hj_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hcn0_4 hc0_deg; omega
      clear * - hle1 hle2; omega
    have hB_le : B_hi ≤ bj.dF := hBhi bj (List.getElem_mem _) hjb_deg
    have hC_le : C_hi ≤ cj.dF := hChi cj (List.getElem_mem _) hjc_deg
    have hcn_u1 : s5ItemsU1 cn + cj.u1 = s5ItemsU1 c := by
      have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
      have hch'_u1 : s5ItemU1 ch' = s5ItemU1 ch := by
        dsimp only [ch', s5ItemU1]
        have hne1 : ¬ s5OpDF op = 1 := by clear * - hop_df; omega
        rw [List.filter_cons_of_neg (by simp [hne1])]
      change (cn.map s5ItemU1).sum + s5ItemU1 cj = (c.map s5ItemU1).sum
      clear * - h1 hch'_u1; omega
    have hbn_df : s5ItemsDF bn + bj.dF = s5ItemsDF b := by
      have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
      dsimp only [s5ItemsDF]; clear * - h1; omega
    have hcn_df : s5ItemsDF cn = s5ItemsDF c + 2 + bj.dF := by
      have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
      have hch'_df : ch'.dF = (2 + bj.dF + cj.dF) + ch.dF := by dsimp only [ch', S5Item.dF, s5OpsDF]; rw [hop_df]; rfl
      dsimp only [s5ItemsDF]; clear * - h1 hch'_df; omega
    rcases ih (M := M - 1) (b₁ := b₁) (c₁ := c₁) (sr := sr - 1) (a4 := a4) (a3 := a3 - 1) (a2 := a2)
        (c4 := c4 - 1) (c3 := c3 + 1) (c2 := c2 - 1) (B_hi := bj.dF) (C_hi := cj.dF) bn cn
        (by clear * - hM5; omega) hb1 hc1 ha4 ha2 hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn_r hcn_r
        hbn4e hbn3e hbn2e hcn4e hcn3e hcn2e (by clear * - hc4_rel; omega) (by clear * - ha3_lb; omega)
        (by clear * - hc2_lb; omega) (by clear * - hsr_lb; omega)
        (fun it hit => hbatt it (hbn_sub it hit))
        (fun it hit hd4 => by
          have hm : it ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hit]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd4 hch'_deg; omega
          · exact hc4att it (Multiset.mem_coe.mp hcur) hd4)
        (fun it hit hd2 => by
          have hm : it ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hit]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd2 hch'_deg; omega
          · exact hc2att it (Multiset.mem_coe.mp hcur) hd2)
        (fun it hit hd3 => by
          have hm : it ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hit]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · right; refine ⟨op, ch.ops, rfl, by clear * - hop_df; omega, by clear * - hop_df; omega,
              hc4att ch (List.getElem_mem _) hhc_deg, by rw [hcn0_df]; exact hhc_le0⟩
          · rcases hc3inv it (Multiset.mem_coe.mp hcur) hd3 with hatt | ⟨op0, rest, hops, h2, hub, hratt, hrle⟩
            · exact Or.inl hatt
            · exact Or.inr ⟨op0, rest, hops, h2, by clear * - hub hB_le hC_le; omega, hratt, by rw [hcn0_df]; exact hrle⟩)
        (fun it hit hd3 => by
          rcases List.getElem_of_mem (hbn_sub it hit) with ⟨j, hj, rfl⟩
          exact hjb_min j (by clear * - hj hbl; omega) hd3)
        (fun it hit hd2 => by
          have hm : it ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hit]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hd2 hch'_deg; omega
          · rcases List.getElem_of_mem (Multiset.mem_coe.mp hcur) with ⟨j, hj, rfl⟩
            exact hjc_min j (by clear * - hj hcl; omega) hd2)
        (fun hpos => by
          have hne : cj.ops ≠ [] := fun hnil => by
            have : cj.dF = 0 := by simp [S5Item.dF, hnil, s5OpsDF]
            clear * - this hpos; omega
          rw [hcn0_df]; exact hcd2t cj (List.getElem_mem _) hjc_deg hne)
        (fun z hz hz2 hne => by rw [hbn0_df]; exact hbd2t z (hbn_sub z hz) hz2 hne)
        (fun z hz hz2 hne => by
          have hm : z ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hz]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · exfalso; clear * - hz2 hch'_deg; omega
          · rw [hcn0_df]; exact hcd2t z (Multiset.mem_coe.mp hcur) hz2 hne)
        (by rcases hone2 with hb2 | hc2
            · exact Or.inl (fun z hz hz2 => hb2 z (hbn_sub z hz) hz2)
            · right; intro z hz hz2
              have hm : z ∈ (cj ::ₘ ch ::ₘ (cn : Multiset S5Item)) := by simp [hz]
              rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
              · exfalso; clear * - hz2 hch'_deg; omega
              · exact hc2 z (Multiset.mem_coe.mp hcur) hz2)
        hs1' hs2' hsrc' hsrb'
        (by clear * - hubb hbn_df hM5 hsr_lb; omega)
        (by clear * - hubc hcn_u1 hM5 hsr_lb; omega) with
      ⟨bf, cf, Bf, Cf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
       h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩
    have hMs : M - 1 - k = M - (k + 1) := by clear * - ; omega
    have hsrs : sr - 1 - k = sr - (k + 1) := by clear * - ; omega
    have ha3s : a3 - 1 - k = a3 - (k + 1) := by clear * - ; omega
    have hc2s : c2 - 1 - k = c2 - (k + 1) := by clear * - ; omega
    have hc3s : c3 + 1 + k = c3 + (k + 1) := by clear * - ; omega
    rw [hMs] at h1 h2 h25 h30 h31 h32 h33 h34
    rw [hsrs] at h25 h29 h31 h32 h33 h34
    rw [ha3s] at h10; rw [hc3s] at h13; rw [hc2s] at h14
    refine ⟨bf, cf, Bf, Cf, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, by rw [h27, hwm'], by rw [h28, hcm'],
      by clear * - h29 hds'; omega, by clear * - h30 hdf'; omega, h31, h32, h33, h34,
      by clear * - h35 hcn_df; omega, by clear * - h36 hcn_u1; omega⟩


private lemma s5_list_sum_head_tail {α : Type} (f : α → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (L : List α) (hL : L.length = n) :
    (L.map f).sum = f (L[0]'(by clear * - hn hL; omega)) +
      ((List.finRange (n - 1)).map (fun u : Fin (n - 1) => f (L[u.val + 1]'(by clear * - u hL; omega)))).sum := by
  have h1 : (L.map f).sum = ∑ i : Fin n, f (L[i.val]'(by clear * - i hL; omega)) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
  have h2 : ((List.finRange (n - 1)).map (fun u : Fin (n - 1) => f (L[u.val + 1]'(by clear * - u hL; omega)))).sum =
      ∑ u : Fin (n - 1), f (L[u.val + 1]'(by clear * - u hL; omega)) := by
    rw [← List.ofFn_eq_map, List.sum_ofFn]
  rw [h1, h2]
  have hcast : ∀ (m : ℕ) (hm : m + 1 = n),
      (∑ i : Fin n, f (L[i.val]'(by clear * - i hL; omega))) =
      f (L[0]'(by clear * - hn hL; omega)) + ∑ u : Fin m, f (L[u.val + 1]'(by clear * - u hm hL; omega)) := by
    intro m hm; subst hm; rw [Fin.sum_univ_succ]; rfl
  exact hcast (n - 1) (by clear * - hn; omega)


private lemma s5_F3A_EQ4_ordered_dmge3_cost {M' p q t sr' b₁ c₁ a4 a3' c3' c2' Bf Cf : ℕ}
    (hM'5 : 5 ≤ M') (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M' + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hc3'_pos : 1 ≤ c3') (hc2'_ge2 : 2 ≤ c2') (hsr'3 : 3 ≤ sr')
    (bn cn b_sw : List S5Item) (hbnl : bn.length = M') (hcnl : cn.length = M') (hbswl : b_sw.length = M')
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hbn_r : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4) (hcn_r : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 4)
    (hbn4e : (bn.filter (fun z => decide (z.deg = 4))).length = a4)
    (hbn3e : (bn.filter (fun z => decide (z.deg = 3))).length = a3')
    (hcn4e : (cn.filter (fun z => decide (z.deg = 4))).length = a4 + b₁)
    (hcn3e : (cn.filter (fun z => decide (z.deg = 3))).length = c3')
    (hbn_tot : a4 + a3' ≤ M') (hcn_tot : a4 + b₁ + c3' + c2' = M')
    (ha3'_eq : a3' = b₁ + c3' + c₁) (ha4_lt : a4 < M')
    (hcn4_att : ∀ it ∈ cn, it.deg = 4 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hcn2_att : ∀ it ∈ cn, it.deg = 2 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hcn3_inv : ∀ it ∈ cn, it.deg = 3 →
      (∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧
        (∀ q ∈ rest, ∃ x, q = S5Op.attachW x []) ∧ s5OpsDF rest ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF)
    (hBf_lb : ∀ it ∈ bn, it.deg = 3 → Bf ≤ it.dF)
    (hCf_lb : ∀ it ∈ cn, it.deg = 2 → Cf ≤ it.dF)
    (hcn_d2t : ∀ z ∈ cn, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + 1)
    (hsum_fn : p + q + t = (2 * M' + 1) + s5ItemsDF bn + s5ItemsDF cn + b₁ + c₁)
    (hubbn : 3 + sr' + s5ItemsDF bn ≤ M' + b₁) (hubcn : 3 + sr' + s5ItemsU1 cn ≤ M' + c₁)
    (hcn_df_gt : s5ItemsU1 cn < s5ItemsDF cn)
    (hbsw_sub : ∀ it ∈ b_sw, it ∈ bn) (hms_df : s5ItemsDF b_sw = s5ItemsDF bn)
    (hbsw_0 : b_sw[0]'(by clear * - hM'5 hbswl; omega) = bn[a4]'(by clear * - ha4_lt hbnl; omega))
    (hbsw_other : ∀ k (hk : k < M'), k ≠ 0 → k ≠ a4 →
      b_sw[k]'(by clear * - hk hbswl; omega) = bn[k]'(by clear * - hk hbnl; omega))
    (hbsw0_deg : (b_sw[0]'(by clear * - hM'5 hbswl; omega)).deg = 3)
    (hcn0_4 : (cn[0]'(by clear * - hM'5 hcnl; omega)).deg = 4)
    (eb_int ec_int : List ℕ) (hebl : eb_int.length = M' - 1) (hecl : ec_int.length = M' - 1)
    (hslot_eb : ∀ i (hi : i < M' - 1), eb_int[i]'(by clear * - hi hebl; omega) =
      (if a4 + b₁ + c3' ≤ i + 1 ∧ i + 1 < a4 + a3' then 1 else 0))
    (hslot_ec : ∀ i (hi : i < M' - 1), ec_int[i]'(by clear * - hi hecl; omega) =
      (if a4 < i + 1 ∧ i + 1 < a4 + b₁ then 1 else 0)) :
    ∀ u : Fin (M' - 1),
      1 + ((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF + (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF) +
        (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) ≤ (t - M') + q - 1 := by
  have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn := hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  rcases s5_list_432_counts hbn_pw hbn_r with ⟨_, _, _, hbn_3, _⟩
  rcases s5_list_432_counts hcn_pw hcn_r with ⟨_, _, hcn_4, _, hcn_2⟩
  have h3B : M' - 1 + 2 * s5ItemsDF bn + 2 * s5ItemsDF cn + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M') + q - 1) := by
    have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
    clear * - h3pq hsum_fn hpq hq3 hqt hMt1 hM'5; omega
  have h2B : s5ItemsDF bn + s5ItemsDF cn + b₁ + c₁ + 2 ≤ 2 * ((t - M') + q - 1) := by
    clear * - hsum_fn hpq hq3 hqt hMt1 hM'5; omega
  intro u
  have hwe : eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega) ≤ 1 := by
    rw [hslot_eb u.val u.isLt, hslot_ec u.val u.isLt]; clear * - ; split_ifs <;> omega
  have hbu_le : (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF ≤ s5ItemsDF bn := by
    rw [← hms_df]; exact List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
  have hcu_le : (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF ≤ s5ItemsDF cn :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
  have hclose_2cu : 2 * (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF ≤ s5ItemsDF cn →
      1 + ((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF + (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF) +
        (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) ≤ (t - M') + q - 1 := fun h2cu => by
    clear * - h3B hwe hbu_le h2cu hubbn hsr'3 hb1 hc1 hM'5; omega
  rcases (show (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 4 ∨ (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 3 ∨ (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 2
    by have := hcn_r (cn[u.val + 1]'(by clear * - u hcnl; omega)) (List.getElem_mem _); clear * - this; omega) with hd4 | hd3 | hd2
  · apply hclose_2cu
    have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (u.val + 1) (by clear * - hM'5 hcnl; omega) (by clear * - u hcnl; omega) (by omega)
    dsimp only [s5LexItems] at hrel
    have hle0 : (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF := by clear * - hrel hcn0_4 hd4; omega
    have hsum0u : (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF ≤ s5ItemsDF cn := by
      have hof : s5ItemsDF cn = ∑ j : Fin M', (cn[j.val]'(by clear * - j hcnl; omega)).dF := by
        dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro j hj _; simp
      rw [hof]
      have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cn[j.val]'(by clear * - j hcnl; omega)).dF)
        (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨u.val + 1, by clear * - u hM'5; omega⟩} : Finset (Fin M')))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hsub; exact hsub
    clear * - hle0 hsum0u; omega
  · have hk_ge : a4 + b₁ ≤ u.val + 1 := by
      by_contra hlt; push Not at hlt
      have := hcn_4 (u.val + 1) (by clear * - u hcnl; omega) (by rw [hcn4e]; exact hlt); clear * - this hd3; omega
    have hk_lt : u.val + 1 < a4 + b₁ + c3' := by
      by_contra hge; push Not at hge
      have := hcn_2 (u.val + 1) (by clear * - u hcnl; omega) (by rw [hcn4e, hcn3e]; exact hge); clear * - this hd3; omega
    have hwe0 : eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega) = 0 := by
      rw [hslot_eb u.val u.isLt, hslot_ec u.val u.isLt, if_neg (by clear * - hk_lt; omega), if_neg (by clear * - hk_ge; omega)]
    have hbu_eq : b_sw[u.val + 1]'(by clear * - u hbswl; omega) = bn[u.val + 1]'(by clear * - u hbnl; omega) :=
      hbsw_other (u.val + 1) (by clear * - u hM'5; omega) (by omega) (by clear * - hk_ge hb1; omega)
    have hbu_deg3 : (bn[u.val + 1]'(by clear * - u hbnl; omega)).deg = 3 :=
      hbn_3 (u.val + 1) (by clear * - u hbnl; omega) (by rw [hbn4e]; clear * - hk_ge hb1; omega)
        (by rw [hbn4e, hbn3e, ha3'_eq]; clear * - hk_lt hc1; omega)
    have hbu_le0 : (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF ≤ (b_sw[0]'(by clear * - hM'5 hbswl; omega)).dF := by
      rw [hbu_eq, hbsw_0]
      have hrel := List.pairwise_iff_getElem.mp hbnlex a4 (u.val + 1) (by clear * - ha4_lt hbnl; omega) (by clear * - u hbnl; omega) (by clear * - hk_ge hb1; omega)
      have hda4 : (bn[a4]'(by clear * - ha4_lt hbnl; omega)).deg = 3 := by rw [← hbsw_0]; exact hbsw0_deg
      dsimp only [s5LexItems] at hrel; clear * - hrel hda4 hbu_deg3; omega
    have h2bu : 2 * (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF ≤ s5ItemsDF bn := by
      have hof : s5ItemsDF b_sw = ∑ j : Fin M', (b_sw[j.val]'(by clear * - j hbswl; omega)).dF := by
        dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbswl]); intro j hj _; simp
      rw [← hms_df, hof]
      have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbswl; omega)).dF)
        (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨u.val + 1, by clear * - u hM'5; omega⟩} : Finset (Fin M')))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hsub
      dsimp only at hsub; clear * - hsub hbu_le0; omega
    rcases hcn3_inv _ (List.getElem_mem _) hd3 with hatt | ⟨op0, rest, hops, _, hub, _, hrle⟩
    · have hcu_u1 : (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF ≤ s5ItemsU1 cn := by
        have h1 : (cn[u.val + 1]'(by clear * - u hcnl; omega)).u1 = (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF :=
          (s5Item_u1_only_O0 _ (fun q hq => by rcases hatt q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])).2
        rw [← h1]; exact List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem _))
      clear * - h3B hwe0 h2bu hcu_le hcu_u1 hubcn hsr'3 hb1 hc1 hM'5; omega
    · have hcu_df : (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + 2 + Bf + Cf := by
        have h1 : (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF = s5OpDF op0 + s5OpsDF rest := by simp [S5Item.dF, hops, s5OpsDF]
        clear * - h1 hub hrle; omega
      have h3c_sum : (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF +
          (cn[M' - 1]'(by clear * - hM'5 hcnl; omega)).dF ≤ s5ItemsDF cn := by
        have hof : s5ItemsDF cn = ∑ j : Fin M', (cn[j.val]'(by clear * - j hcnl; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro j hj _; simp
        rw [hof]
        have hu_lt_last : u.val + 1 < M' - 1 := by clear * - hk_lt hcn_tot hc2'_ge2; omega
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cn[j.val]'(by clear * - j hcnl; omega)).dF)
          (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨u.val + 1, by clear * - u hM'5; omega⟩, ⟨M' - 1, by clear * - hM'5; omega⟩} : Finset (Fin M')))
        have hne1 : (⟨0, by clear * - hM'5; omega⟩ : Fin M') ≠ ⟨u.val + 1, by clear * - u hM'5; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        have hne2 : (⟨0, by clear * - hM'5; omega⟩ : Fin M') ≠ ⟨M' - 1, by clear * - hM'5; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM'5; omega
        have hne3 : (⟨u.val + 1, by clear * - u hM'5; omega⟩ : Fin M') ≠ ⟨M' - 1, by clear * - hM'5; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hu_lt_last; omega
        rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hsub
        dsimp only at hsub; clear * - hsub; omega
      have hCf_last : Cf ≤ (cn[M' - 1]'(by clear * - hM'5 hcnl; omega)).dF :=
        hCf_lb _ (List.getElem_mem _) (hcn_2 (M' - 1) (by clear * - hM'5 hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - hcn_tot hc2'_ge2; omega))
      have h3b_sum : 2 * (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF + Bf ≤ s5ItemsDF bn := by
        let j3 := a4 + a3' - 1
        have hj3_gt : u.val + 1 < j3 := by dsimp only [j3]; clear * - hk_lt ha3'_eq hc1; omega
        have hj3_lt : j3 < M' := by dsimp only [j3]; clear * - hbn_tot ha3'_eq hc3'_pos hb1 hc1; omega
        have hj3_deg3 : (b_sw[j3]'(by clear * - hj3_lt hbswl; omega)).deg = 3 := by
          rw [hbsw_other j3 hj3_lt (by clear * - hj3_gt; omega) (by dsimp only [j3]; clear * - ha3'_eq hc3'_pos hb1 hc1; omega)]
          exact hbn_3 j3 (by clear * - hj3_lt hbnl; omega) (by rw [hbn4e]; dsimp only [j3]; clear * - ha3'_eq hc3'_pos hb1 hc1; omega)
            (by rw [hbn4e, hbn3e]; dsimp only [j3]; clear * - ha3'_eq hc3'_pos hb1 hc1; omega)
        have hBf_j3 : Bf ≤ (b_sw[j3]'(by clear * - hj3_lt hbswl; omega)).dF :=
          hBf_lb _ (hbsw_sub _ (List.getElem_mem _)) hj3_deg3
        have hof : s5ItemsDF b_sw = ∑ j : Fin M', (b_sw[j.val]'(by clear * - j hbswl; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbswl]); intro j hj _; simp
        rw [← hms_df, hof]
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (b_sw[j.val]'(by clear * - j hbswl; omega)).dF)
          (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨u.val + 1, by clear * - u hM'5; omega⟩, ⟨j3, hj3_lt⟩} : Finset (Fin M')))
        have hne1 : (⟨0, by clear * - hM'5; omega⟩ : Fin M') ≠ ⟨u.val + 1, by clear * - u hM'5; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        have hne2 : (⟨0, by clear * - hM'5; omega⟩ : Fin M') ≠ ⟨j3, hj3_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hj3_gt; omega
        have hne3 : (⟨u.val + 1, by clear * - u hM'5; omega⟩ : Fin M') ≠ ⟨j3, hj3_lt⟩ := by intro h; have := congrArg Fin.val h; simp at this; clear * - this hj3_gt; omega
        rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hsub
        dsimp only at hsub; clear * - hsub hbu_le0 hBf_j3; omega
      clear * - h2B hwe0 hcu_df h3c_sum hCf_last h3b_sum hb1 hc1; omega
  · apply hclose_2cu
    by_cases hnil : (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops = []
    · simp [S5Item.dF, hnil, s5OpsDF]
    · have hle := hcn_d2t _ (List.getElem_mem _) hd2 hnil
      have hsum0u : (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + (cn[u.val + 1]'(by clear * - u hcnl; omega)).dF + 2 ≤ s5ItemsDF cn := by
        have hex_O : ∃ k : Fin M', k.val ≠ 0 ∧ k.val ≠ u.val + 1 ∧ 2 ≤ (cn[k.val]'(by clear * - k hcnl; omega)).dF := by
          have hnot_all : ¬ (∀ j (hj : j < M'), (cn[j]'(by clear * - hj hcnl; omega)).deg = 3 → (cn[j]'(by clear * - hj hcnl; omega)).dF < 2) := by
            intro hall
            have hgt_sum : s5ItemsDF cn ≤ s5ItemsU1 cn := by
              have haux : ∀ (L : List S5Item), (∀ it ∈ L, (∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∨
                  ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧ (∀ q ∈ rest, ∃ x, q = S5Op.attachW x [])) →
                  (∀ it ∈ L, it.deg = 3 → it.dF < 2) → (∀ it ∈ L, it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2) →
                  (∀ it ∈ L, it.deg ≠ 3 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) →
                  s5ItemsDF L ≤ s5ItemsU1 L := by
                intro L; induction L with | nil => intro _ _ _ _; simp [s5ItemsDF, s5ItemsU1] | cons a tl ihl =>
                  intro hinv hlt2 hr hne3
                  have htl := ihl (fun z hz => hinv z (by simp [hz])) (fun z hz => hlt2 z (by simp [hz]))
                    (fun z hz => hr z (by simp [hz])) (fun z hz => hne3 z (by simp [hz]))
                  have ha_att : ∀ op ∈ a.ops, ∃ x, op = S5Op.attachW x [] := by
                    by_cases h3 : a.deg = 3
                    · rcases hinv a (by simp) with h | ⟨op0, rest, hops, h2, _, _⟩
                      · exact h
                      · exfalso; have := hlt2 a (by simp) h3; simp [S5Item.dF, hops, s5OpsDF] at this; clear * - this h2; omega
                    · exact hne3 a (by simp) h3
                  have ha_eq : a.dF = s5ItemU1 a :=
                    ((s5Item_u1_only_O0 a (fun q hq => by rcases ha_att q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])).2).symm
                  simp only [s5ItemsDF, s5ItemsU1, List.map_cons, List.sum_cons] at htl ⊢; clear * - htl ha_eq; omega
              exact haux cn
                (fun it hit => by
                  rcases (show it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2 by have := hcn_r it hit; clear * - this; omega) with h4 | h3 | h2
                  · exact Or.inl (hcn4_att it hit h4)
                  · rcases hcn3_inv it hit h3 with h | ⟨op0, rest, hops, h2, hub, hratt, _⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨op0, rest, hops, h2, hub, hratt⟩
                  · exact Or.inl (hcn2_att it hit h2))
                (fun it hit h3 => by rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩; exact hall j (by clear * - hj hcnl; omega) h3)
                (fun it hit => by have := hcn_r it hit; clear * - this; omega)
                (fun it hit hne => by
                  rcases (show it.deg = 4 ∨ it.deg = 2 by have := hcn_r it hit; clear * - this hne; omega) with h4 | h2
                  · exact hcn4_att it hit h4
                  · exact hcn2_att it hit h2)
            clear * - hgt_sum hcn_df_gt; omega
          push Not at hnot_all
          rcases hnot_all with ⟨j, hj, hj3, hj_ge2⟩
          exact ⟨⟨j, hj⟩, by intro h0; subst h0; clear * - hj3 hcn0_4; omega, by intro hu'; subst hu'; clear * - hj3 hd2; omega, hj_ge2⟩
        rcases hex_O with ⟨k, hk0, hku, hk_ge2⟩
        have hof : s5ItemsDF cn = ∑ j : Fin M', (cn[j.val]'(by clear * - j hcnl; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro j hj _; simp
        rw [hof]
        have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cn[j.val]'(by clear * - j hcnl; omega)).dF)
          (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨u.val + 1, by clear * - u hM'5; omega⟩, k} : Finset (Fin M')))
        have hne1 : (⟨0, by clear * - hM'5; omega⟩ : Fin M') ≠ ⟨u.val + 1, by clear * - u hM'5; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
        have hne2 : (⟨0, by clear * - hM'5; omega⟩ : Fin M') ≠ k := by intro h; exact hk0 (congrArg Fin.val h).symm
        have hne3 : (⟨u.val + 1, by clear * - u hM'5; omega⟩ : Fin M') ≠ k := by intro h; exact hku (congrArg Fin.val h).symm
        rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hsub
        dsimp only at hsub; clear * - hsub hk_ge2; omega
      clear * - hle hsum0u; omega


private lemma s5_list_32_counts {L : List S5Item}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
    (hrng : ∀ z ∈ L, 2 ≤ z.deg ∧ z.deg ≤ 3) :
    let r := (L.filter (fun z => decide (z.deg = 3))).length
    let c2 := (L.filter (fun z => decide (z.deg = 2))).length
    r + c2 = L.length ∧
    (L.map (fun z => z.deg - 2)).sum = r ∧
    (∀ i (hi : i < L.length), i < r → (L[i]'hi).deg = 3) ∧
    (∀ i (hi : i < L.length), r ≤ i → (L[i]'hi).deg = 2) := by
  have h4 : (L.filter (fun z => decide (z.deg = 4))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro z hz; have := (hrng z hz).2; simp; clear * - this; omega
  rcases s5_list_432_counts hpw (fun z hz => ⟨(hrng z hz).1, le_trans (hrng z hz).2 (by omega)⟩) with
    ⟨htot, hs2, _, h3, h2⟩
  rw [h4] at htot hs2 h3 h2
  refine ⟨by clear * - htot; omega, by clear * - hs2; omega, fun i hi hlt => h3 i hi (Nat.zero_le i) (by simpa using hlt),
    fun i hi hge => h2 i hi (by simpa using hge)⟩


private lemma list_filter_sum_le {α : Type*} {L : List α} {f : α → ℕ} {p : α → Bool} :
    ((L.filter p).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega


private lemma s5ItemFlip_valid (it : S5Item) (side : Bool) (hv : it.valid side) (hsym : s5OpsSym it.ops) :
    (s5ItemFlip it).valid (!side) :=
  (s5ItemFlip_props it hsym).2.2.2.2.2.2.2.2.2.1 side hv


private lemma s5_items_flip_agg (L : List S5Item) (hsym : ∀ it ∈ L, s5OpsSym it.ops) :
    s5ItemsWMs (L.map s5ItemFlip) = s5ItemsCMs L ∧
    s5ItemsBExt (L.map s5ItemFlip) = s5ItemsCExt L ∧
    s5ItemsCExt (L.map s5ItemFlip) = s5ItemsBExt L ∧
    s5ItemsDF (L.map s5ItemFlip) = s5ItemsDF L ∧
    s5ItemsDS (L.map s5ItemFlip) = s5ItemsDS L ∧
    s5ItemsU1 (L.map s5ItemFlip) = s5ItemsU1 L :=
  let h := s5ItemsFlip_agg L hsym
  ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩


private lemma s5Lex_to_deg_pw {L : List S5Item} (h : List.Pairwise s5LexItems L) :
    List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
  h.imp (fun hab => by dsimp only [s5LexItems] at hab; omega)


private lemma s5ItemO_cons_of_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemO ⟨d, op :: ops⟩ = s5OpDF op + s5ItemO ⟨d, ops⟩ := by
  simp [s5ItemO, h2]


private lemma s5_b4c3_all3_cost_le {M p q t b₁ c₁ Dm Db Dc Bu Cu e : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + Db + Dc + b₁ + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + Db + Dc) (_hDm_Dc : Dm ≤ Dc)
    (hcase :
      (e = 0 ∧ Bu ≤ Db ∧ Db + 3 ≤ M + b₁ ∧ 2 * Cu ≤ Dc) ∨
      (e = 0 ∧ 2 * Bu ≤ Db + 1 ∧ Bu ≤ Db ∧ 2 * Cu ≤ Dc + Dm) ∨
      (e = 1 ∧ 2 * Bu ≤ Db + 1 ∧ Bu ≤ Db ∧ 2 * Cu ≤ Dc)) :
    1 + (Bu + Cu) + e ≤ (t - M) + q - 1 := by
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
  rcases hcase with ⟨he0, hBu, hDb_b, h2Cu⟩ | ⟨he0, h2Bu, hBu, h2Cu⟩ | ⟨he1, h2Bu, hBu, h2Cu⟩
  · omega
  · omega
  · omega


private lemma s5_F3A_b4_c3_all3_loop :
    ∀ (k_rem : ℕ) {M b₁ c₁ sr m Dm B_hi C_hi : ℕ} (b c : List S5Item)
      (hM3 : 3 ≤ M), 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 4) → (∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 3) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ c, it.deg = 3 → ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, it.deg = 2 → s5ItemO it ≤ Dm ∧ it.u1 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).u1) →
      (∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1) →
      (b.filter (fun z => decide (z.deg = 4))).length = c₁ + k_rem →
      (b.filter (fun z => decide (z.deg = 3))).length = m →
      (c.filter (fun z => decide (z.deg = 3))).length = m + b₁ + c₁ + 2 * k_rem →
      sr = m + c₁ - 1 + 2 * k_rem →
      (b.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤ 1 →
      (∀ it ∈ b, it.deg = 4 → B_hi ≤ it.u1) →
      (∀ it ∈ c, it.deg = 3 → C_hi ≤ it.u1) →
      Dm ≤ 2 + B_hi + C_hi →
      (3 ≤ Dm → B_hi + 1 ≤ b₁ ∧ ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      ∃ (bf cf : List S5Item) (M' Dm' B_hi' C_hi' : ℕ)
        (hM3' : 3 ≤ M') (_ : M' ≤ M) (_ : bf.length = M') (hcfl' : cf.length = M'), 1 ≤ Dm' ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4) ∧ (∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 3) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ it ∈ cf, it.deg = 3 → ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, it.deg = 2 → s5ItemO it ≤ Dm' ∧ it.u1 ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).u1) ∧
        (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1) ∧
        (bf.filter (fun z => decide (z.deg = 4))).length = c₁ ∧
        (bf.filter (fun z => decide (z.deg = 3))).length = m ∧
        (cf.filter (fun z => decide (z.deg = 3))).length = m + b₁ + c₁ ∧
        (∀ it ∈ bf, it.deg = 4 → B_hi' ≤ it.u1) ∧
        (∀ it ∈ cf, it.deg = 3 → C_hi' ≤ it.u1) ∧
        Dm' ≤ 2 + B_hi' + C_hi' ∧
        (3 ≤ Dm' → B_hi' + 1 ≤ b₁ ∧ ∃ y ∈ cf, Dm' ≤ s5ItemO y) ∧
        (bf.map S5Item.deg).sum = (2 * M' + 1) + (m + c₁ - 1) + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf =
          s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf =
          s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        (m + c₁ - 1) + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * M' + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        (m + c₁ - 1) + 3 ≤ M' + c₁ ∧ (m + c₁ - 1) + 3 ≤ M' + b₁ ∧
        3 + (m + c₁ - 1) + s5ItemsDF bf ≤ M' + b₁ := by
  intro k_rem
  induction k_rem with
  | zero =>
    intro M b₁ c₁ sr m Dm B_hi C_hi b c hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hball hcall
      hbrng hcrng hb1op hcops hc3op hc2inv hbd2 hb4 hb3 hc3 hsr hbig hBhi hChi hDm_le hDm3
      hs1 hs2 hsrc hsrb hubb
    have hsr_eq : sr = m + c₁ - 1 := by clear * - hsr; omega
    subst hsr_eq
    exact ⟨b, c, M, Dm, B_hi, C_hi, hM3, le_rfl, hbl, hcl, hDm1, hblex, hclex, hball, hcall, hbrng, hcrng,
      hb1op, hcops, hc3op, fun it hit hd2 => by
        have h := hc2inv it hit hd2
        exact ⟨h.1, by convert h.2⟩,
      hbd2, by simpa using hb4, hb3, by simpa using hc3, hBhi, hChi, hDm_le, hDm3, hs1, hs2,
      rfl, rfl, rfl, rfl, hsrc, hsrb, hubb⟩
  | succ k_rem ih =>
    intro M b₁ c₁ sr m Dm B_hi C_hi b c hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hball hcall
      hbrng hcrng hb1op hcops hc3op hc2inv hbd2 hb4 hb3 hc3 hsr hbig hBhi hChi hDm_le hDm3
      hs1 hs2 hsrc hsrb hubb
    have hbpw := s5Lex_to_deg_pw hblex
    have hcpw := s5Lex_to_deg_pw hclex
    rcases s5_list_432_counts hbpw hbrng with ⟨hbtot, _, hb4g, _, _⟩
    rcases s5_list_32_counts hcpw hcrng with ⟨hctot, _, hc3g, _⟩
    have hM4 : 4 ≤ M := by
      have : (c.filter (fun z => decide (z.deg = 3))).length ≤ c.length := List.length_filter_le _ _
      clear * - this hcl hc3 hb1 hc1; omega
    let jb := c₁ + k_rem
    let r := m + b₁ + c₁ + 2 * (k_rem + 1)
    let hc := r - 2
    let jc := r - 1
    have hjbM : jb < M := by
      have : (b.filter (fun z => decide (z.deg = 4))).length ≤ b.length := List.length_filter_le _ _
      dsimp only [jb]; clear * - this hbl hb4; omega
    have hhcM : hc < M := by
      have : (c.filter (fun z => decide (z.deg = 3))).length ≤ c.length := List.length_filter_le _ _
      dsimp only [hc, r]; clear * - this hcl hc3 hb1 hc1; omega
    have hjcM : jc < M := by
      have : (c.filter (fun z => decide (z.deg = 3))).length ≤ c.length := List.length_filter_le _ _
      dsimp only [jc, r]; clear * - this hcl hc3 hb1 hc1; omega
    have hjc_ne : jc ≠ hc := by dsimp only [jc, hc, r]; clear * - hb1 hc1; omega
    have hjb_pos : 0 < jb := by dsimp only [jb]; clear * - hc1; omega
    have hhc_pos : 0 < hc := by dsimp only [hc, r]; clear * - hb1 hc1; omega
    have hjc_pos : 0 < jc := by dsimp only [jc, r]; clear * - hb1 hc1; omega
    let bj := b[jb]'(by clear * - hjbM hbl; omega)
    let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
    let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
    have hjb_deg : bj.deg = 4 :=
      hb4g jb (by clear * - hjbM hbl; omega) (by rw [hb4]; dsimp only [jb]; omega)
    have hb0_deg : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4 :=
      hb4g 0 (by clear * - hM4 hbl; omega) (by rw [hb4]; clear * - hc1; omega)
    have hhc_deg : c0.deg = 3 :=
      hc3g hc (by clear * - hhcM hcl; omega) (by rw [hc3]; dsimp only [hc, r]; clear * - hb1 hc1; omega)
    have hjc_deg : cj.deg = 3 :=
      hc3g jc (by clear * - hjcM hcl; omega) (by rw [hc3]; dsimp only [jc, r]; clear * - hb1 hc1; omega)
    have hc0_deg : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 :=
      hc3g 0 (by clear * - hM4 hcl; omega) (by rw [hc3]; clear * - hb1 hc1; omega)
    have hbj_u1_eq : bj.dF = bj.u1 := (s5Item_u1_only_O0 bj (hb1op _ (List.getElem_mem _))).2.symm
    have hcj_u1_eq : cj.dF = cj.u1 := (s5Item_u1_only_O0 cj (hc3op _ (List.getElem_mem _) hjc_deg)).2.symm
    have hc0_u1_eq : c0.dF = c0.u1 := (s5Item_u1_only_O0 c0 (hc3op _ (List.getElem_mem _) hhc_deg)).2.symm
    have hbj_le4 : ∀ i (hi : i < M), i < jb → bj.u1 ≤ (b[i]'(by clear * - hi hbl; omega)).u1 := fun i hi hilt => by
      have hdi : (b[i]'(by clear * - hi hbl; omega)).deg = 4 := hb4g i (by clear * - hi hbl; omega) (by rw [hb4]; dsimp only [jb] at hilt; omega)
      have hrel := List.pairwise_iff_getElem.mp hblex i jb (by clear * - hi hbl; omega) (by clear * - hjbM hbl; omega) hilt
      have hui : (b[i]'(by clear * - hi hbl; omega)).dF = (b[i]'(by clear * - hi hbl; omega)).u1 :=
        (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
      dsimp only [s5LexItems] at hrel
      change (b[i]'(by clear * - hi hbl; omega)).deg > bj.deg ∨
        ((b[i]'(by clear * - hi hbl; omega)).deg = bj.deg ∧ (b[i]'(by clear * - hi hbl; omega)).dF ≥ bj.dF) at hrel
      clear * - hrel hdi hjb_deg hui hbj_u1_eq; omega
    have hbj_lt_b1 : bj.u1 + 1 ≤ b₁ := by
      by_contra hge
      have h0u := hbj_le4 0 (by clear * - hM4; omega) hjb_pos
      have hlen2 : 2 ≤ (b.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length := by
        have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
            Finset.univ.filter (fun i : Fin M =>
              (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ b₁ ≤ (b[i.val]'(by clear * - i hbl; omega)).u1) := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl
          · exact ⟨hb0_deg, by dsimp only; clear * - h0u hge; omega⟩
          · exact ⟨hjb_deg, by change b₁ ≤ bj.u1; clear * - hge; omega⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hjb_pos; omega)] at hcard
        have hfl : (b.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length =
            (Finset.univ.filter (fun i : Fin M =>
              (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ b₁ ≤ (b[i.val]'(by clear * - i hbl; omega)).u1)).card := by
          have hmap : b = (List.finRange M).map (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega)) := by
            apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
          conv_lhs => rw [hmap, List.filter_map]
          rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
          congr 1; ext i; simp [Function.comp]
        rw [hfl]; exact hcard
      clear * - hlen2 hbig; omega
    have hcj_le3 : ∀ i (hi : i < M), i < r → cj.u1 ≤ ((c)[i]'(by clear * - hi hcl; omega)).u1 := fun i hi hilt => by
      have hdi : ((c)[i]'(by clear * - hi hcl; omega)).deg = 3 := hc3g i (by clear * - hi hcl; omega) (by rw [hc3]; exact hilt)
      have hui : ((c)[i]'(by clear * - hi hcl; omega)).dF = ((c)[i]'(by clear * - hi hcl; omega)).u1 := by
        have h1 := s5Item_dF_eq_u1_add_O _ (fun op hop => by rw [hc3op _ (List.getElem_mem _) hdi op hop])
        have h2 := s5Item_u1_only_O0 _ (hc3op _ (List.getElem_mem _) hdi)
        clear * - h1 h2; omega
      by_cases he : i = jc
      · subst he; exact le_rfl
      · have hrel := List.pairwise_iff_getElem.mp hclex i jc (by clear * - hi hcl; omega) (by clear * - hjcM hcl; omega)
          (by dsimp only [jc]; clear * - hilt he; omega)
        dsimp only [s5LexItems] at hrel
        change ((c)[i]'(by clear * - hi hcl; omega)).deg > cj.deg ∨
          (((c)[i]'(by clear * - hi hcl; omega)).deg = cj.deg ∧ ((c)[i]'(by clear * - hi hcl; omega)).dF ≥ cj.dF) at hrel
        clear * - hrel hdi hjc_deg hui hcj_u1_eq; omega
    have hc0_le_top : c0.u1 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).u1 := by
      have hrel := List.pairwise_iff_getElem.mp hclex 0 hc (by clear * - hM4 hcl; omega) (by clear * - hhcM hcl; omega) hhc_pos
      have hu0 : ((c)[0]'(by clear * - hM4 hcl; omega)).dF = ((c)[0]'(by clear * - hM4 hcl; omega)).u1 :=
        (s5Item_u1_only_O0 _ (hc3op _ (List.getElem_mem _) hc0_deg)).2.symm
      dsimp only [s5LexItems] at hrel
      change ((c)[0]'(by clear * - hM4 hcl; omega)).deg > c0.deg ∨
        (((c)[0]'(by clear * - hM4 hcl; omega)).deg = c0.deg ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≥ c0.dF) at hrel
      clear * - hrel hc0_deg hhc_deg hu0 hc0_u1_eq; omega
    rcases s5_pk_step_pairC_host b c hM4 hbl hcl hball hcall hjbM hhcM hjcM hjc_ne
        ⟨0, by clear * - hM4; omega, hjb_pos.ne, by clear * - hb0_deg; omega⟩
        (Or.inr ⟨0, by clear * - hM4; omega, hhc_pos.ne, hjc_pos.ne, by clear * - hc0_deg; omega⟩)
        (by change cj.deg < bj.deg; clear * - hjb_deg hjc_deg; omega)
        (by change bj.deg - cj.deg ≤ c0.deg - 2; clear * - hjb_deg hjc_deg hhc_deg; omega)
        (by change bj.deg - 2 ≤ sr; clear * - hjb_deg hsr; omega) hs1 hs2 hsrc hsrb with
      ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, _, hcnlex, hcn_all, _, hc0'_in,
       hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
    let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
    have hop_df : s5OpDF op = 2 + bj.u1 + cj.u1 := by
      dsimp only [op, s5OpDF]; change 2 + bj.dF + cj.dF = 2 + bj.u1 + cj.u1; omega
    have hc0'_deg : c0'.deg = 2 := by dsimp only [c0']; clear * - hhc_deg hjb_deg hjc_deg; omega
    have hc0'_u1 : c0'.u1 = c0.u1 := by
      have h1 : s5OpDF op ≠ 1 := by clear * - hop_df; omega
      simp [c0', S5Item.u1, s5ItemU1, h1]
    have hc0'_O : s5ItemO c0' = 2 + bj.u1 + cj.u1 := by
      have hge2 : 2 ≤ s5OpDF op := by clear * - hop_df; omega
      have h0 : s5ItemO c0 = 0 := (s5Item_u1_only_O0 c0 (hc3op _ (List.getElem_mem _) hhc_deg)).1
      have h1 := s5ItemO_cons_of_ge2 (c0.deg - (bj.deg - cj.deg)) op c0.ops hge2
      change s5ItemO ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩ = 2 + bj.u1 + cj.u1
      rw [h1, hop_df]; dsimp only [s5ItemO] at h0 ⊢; clear * - h0; omega
    have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
      have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
    have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
      have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hc_in
      · exact Or.inl rfl
      · exact Or.inr (Multiset.mem_coe.mp hc_in)
    have hbn_4 : (bn.filter (fun z => decide (z.deg = 4))).length = c₁ + k_rem := by
      have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 4)).card) hbn_eq
      change (Multiset.filter (fun z : S5Item => z.deg = 4) (bj ::ₘ (bn : Multiset S5Item))).card =
        (Multiset.filter (fun z : S5Item => z.deg = 4) (b : Multiset S5Item)).card at h1
      simp only [Multiset.filter_cons, hjb_deg, ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
        Multiset.filter_coe, Multiset.coe_card] at h1
      clear * - h1 hb4; omega
    have hbn_3 : (bn.filter (fun z => decide (z.deg = 3))).length = m := by
      have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 3)).card) hbn_eq
      change (Multiset.filter (fun z : S5Item => z.deg = 3) (bj ::ₘ (bn : Multiset S5Item))).card =
        (Multiset.filter (fun z : S5Item => z.deg = 3) (b : Multiset S5Item)).card at h1
      have hne3 : bj.deg ≠ 3 := by clear * - hjb_deg; omega
      simp only [Multiset.filter_cons, hne3, ↓reduceIte, Multiset.card_add, Multiset.card_zero,
        Multiset.filter_coe, Multiset.coe_card] at h1
      clear * - h1 hb3; omega
    have hcn_3 : (cn.filter (fun z => decide (z.deg = 3))).length = m + b₁ + c₁ + 2 * k_rem := by
      have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 3)).card) hcn_eq
      change (Multiset.filter (fun z => z.deg = 3) (cj ::ₘ c0 ::ₘ ↑cn)).card =
        (Multiset.filter (fun z => z.deg = 3) (c0' ::ₘ ↑c)).card at h1
      have hne3 : c0'.deg ≠ 3 := by clear * - hc0'_deg; omega
      simp only [Multiset.filter_cons, hjc_deg, hhc_deg, hne3, ↓reduceIte, Multiset.card_add,
        Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h1
      clear * - h1 hc3; omega
    have hbn_big : (bn.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤ 1 := by
      have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 4 ∧ b₁ ≤ z.u1)).card) hbn_eq
      simp only [Multiset.filter_coe, Multiset.coe_card] at h1
      have hle : (bn.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤
          (b.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length := by
        rw [← h1]; simp only [Multiset.filter_cons]; split_ifs <;> simp
      exact le_trans hle hbig
    have hbn_pw := s5Lex_to_deg_pw hbnlex
    have hcn_pw := s5Lex_to_deg_pw hcnlex
    have hbn_rng : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => hbrng it (hbn_sub it hit)
    have hcn_rng : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => by
      rcases hcn_mem it hit with rfl | hin; exact ⟨by clear * - hc0'_deg; omega, by clear * - hc0'_deg; omega⟩
      exact hcrng it hin
    have hbn_0_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).dF = (b[0]'(by clear * - hM4 hbl; omega)).dF := by
      have hmem0 : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
        have hcnt := congrArg (fun ms : Multiset S5Item => ms.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_eq
        change (bj ::ₘ (bn : Multiset S5Item)).count (b[0]'(by clear * - hM4 hbl; omega)) =
          (b : Multiset S5Item).count (b[0]'(by clear * - hM4 hbl; omega)) at hcnt
        simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
        by_cases he : b[0]'(by clear * - hM4 hbl; omega) = bj
        · have hge2 : 2 ≤ b.count (b[0]'(by clear * - hM4 hbl; omega)) := by
            have h1 : b.count (b[0]'(by clear * - hM4 hbl; omega)) =
                (Finset.univ.filter (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega) = b[0]'(by clear * - hM4 hbl; omega))).card := by
              have hmap : b = (List.finRange M).map (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega)) := by
                apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
              generalize hx : b[0]'(by clear * - hM4 hbl; omega) = x
              conv_lhs => rw [hmap]
              rw [List.count_eq_length_filter, List.filter_map, List.length_map,
                ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
              congr 1; ext i
              simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
            rw [h1]
            have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega) = b[0]'(by clear * - hM4 hbl; omega)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl; exact rfl; exact he.symm
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hjb_pos; omega)] at hc
            exact hc
          exact List.count_pos_iff.mp (by rw [if_pos he] at hcnt; clear * - hcnt hge2; omega)
        · have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
          rw [if_neg he] at hcnt
          exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
      rcases List.getElem_of_mem hmem0 with ⟨k0, hk0, hk0_eq⟩
      have hle1 : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
        cases k0 with
        | zero => rw [hk0_eq]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hk0 (by omega)
          have hd0 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 4 := (hbn_rng _ (List.getElem_mem _)).2
          rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hd0 hb0_deg; omega
      have hle2 : (bn[0]'(by clear * - hM4 hbnl; omega)).dF ≤ (b[0]'(by clear * - hM4 hbl; omega)).dF := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k1, hk1, hk1_eq⟩
        cases k1 with
        | zero => rw [hk1_eq]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hblex 0 (j + 1) (by clear * - hM4 hbl; omega) hk1 (by omega)
          have hd0 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 :=
            (s5_list_432_counts hbn_pw hbn_rng).2.2.1 0 (by clear * - hM4 hbnl; omega) (by rw [hbn_4]; clear * - hc1; omega)
          rw [hk1_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hd0 hb0_deg; omega
      clear * - hle1 hle2; omega
    have hcn_0_eq : (cn[0]'(by clear * - hM4 hcnl; omega)).u1 = ((c)[0]'(by clear * - hM4 hcl; omega)).u1 := by
      have hmem0 : (c)[0]'(by clear * - hM4 hcl; omega) ∈ cn := by
        have hcnt := congrArg (fun ms : Multiset S5Item => ms.count ((c)[0]'(by clear * - hM4 hcl; omega))) hcn_eq
        change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) =
          (c0' ::ₘ (c : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) at hcnt
        simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
        have hne_c0' : (c)[0]'(by clear * - hM4 hcl; omega) ≠ c0' := fun h => by
          have := congrArg S5Item.deg h; clear * - this hc0_deg hc0'_deg; omega
        rw [if_neg hne_c0'] at hcnt
        have hcnt_b : (if (c)[0]'(by clear * - hM4 hcl; omega) = cj then 1 else 0) +
            (if (c)[0]'(by clear * - hM4 hcl; omega) = c0 then 1 else 0) < c.count ((c)[0]'(by clear * - hM4 hcl; omega)) := by
          have h1 : c.count ((c)[0]'(by clear * - hM4 hcl; omega)) =
              (Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega))).card := by
            have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
              apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
            generalize hx : (c)[0]'(by clear * - hM4 hcl; omega) = x
            conv_lhs => rw [hmap]
            rw [List.count_eq_length_filter, List.filter_map, List.length_map,
              ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            congr 1; ext i
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
              Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
          rw [h1]
          by_cases h1e : (c)[0]'(by clear * - hM4 hcl; omega) = cj <;> by_cases h2e : (c)[0]'(by clear * - hM4 hcl; omega) = c0
          · have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨hc, hhcM⟩, ⟨jc, hjcM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl | rfl; exact rfl; exact h2e.symm; exact h1e.symm
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hhc_pos.ne, hjc_pos.ne]),
              Finset.card_pair (by intro h; exact hjc_ne (congrArg Fin.val h).symm)] at hcard
            rw [if_pos h1e, if_pos h2e]; clear * - hcard; omega
          · have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨jc, hjcM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl; exact rfl; exact h1e.symm
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h; exact hjc_pos.ne (congrArg Fin.val h))] at hcard
            rw [if_pos h1e, if_neg h2e]; clear * - hcard; omega
          · have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨hc, hhcM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl; exact rfl; exact h2e.symm
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h; exact hhc_pos.ne (congrArg Fin.val h))] at hcard
            rw [if_neg h1e, if_pos h2e]; clear * - hcard; omega
          · have hpos : 0 < (Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega))).card :=
              Finset.card_pos.mpr ⟨⟨0, by clear * - hM4; omega⟩, by simp⟩
            rw [if_neg h1e, if_neg h2e]; clear * - hpos; omega
        exact List.count_pos_iff.mp (by clear * - hcnt hcnt_b; split_ifs at hcnt hcnt_b <;> omega)
      have hcn0_deg : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 3 :=
        (s5_list_32_counts hcn_pw hcn_rng).2.2.1 0 (by clear * - hM4 hcnl; omega) (by rw [hcn_3]; clear * - hb1 hc1; omega)
      have hcn0_in_c : cn[0]'(by clear * - hM4 hcnl; omega) ∈ c := by
        rcases hcn_mem _ (List.getElem_mem _) with h | h
        · exfalso; rw [h] at hcn0_deg; clear * - hcn0_deg hc0'_deg; omega
        · exact h
      have hcn0_u1 : (cn[0]'(by clear * - hM4 hcnl; omega)).dF = (cn[0]'(by clear * - hM4 hcnl; omega)).u1 := by
        have h1 := s5Item_dF_eq_u1_add_O _ (fun op hop => by rw [hc3op _ hcn0_in_c hcn0_deg op hop])
        have h2 := s5Item_u1_only_O0 _ (hc3op _ hcn0_in_c hcn0_deg)
        clear * - h1 h2; omega
      have hc0_u1 : ((c)[0]'(by clear * - hM4 hcl; omega)).dF = ((c)[0]'(by clear * - hM4 hcl; omega)).u1 := by
        have h1 := s5Item_dF_eq_u1_add_O _ (fun op hop => by rw [hc3op _ (List.getElem_mem _) hc0_deg op hop])
        have h2 := s5Item_u1_only_O0 _ (hc3op _ (List.getElem_mem _) hc0_deg)
        clear * - h1 h2; omega
      rcases List.getElem_of_mem hmem0 with ⟨k0, hk0, hk0_eq⟩
      have hle1 : ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := by
        cases k0 with
        | zero => rw [hk0_eq]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hk0 (by omega)
          rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hcn0_deg hc0_deg; omega
      rcases List.getElem_of_mem hcn0_in_c with ⟨k1, hk1, hk1_eq⟩
      have hle2 : (cn[0]'(by clear * - hM4 hcnl; omega)).dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF := by
        cases k1 with
        | zero => rw [hk1_eq]
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hclex 0 (j + 1) (by clear * - hM4 hcl; omega) hk1 (by omega)
          rw [hk1_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hcn0_deg hc0_deg; omega
      clear * - hle1 hle2 hcn0_u1 hc0_u1; omega
    have hbd2' : ∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1 := fun z hz hzd2 => by
      rcases hbd2 z (hbn_sub z hz) hzd2 with h0 | ⟨w, hwer, hzw⟩
      · exact Or.inl h0
      · by_cases hwbj : w = bj
        · right; subst hwbj
          have hne : bn[0]'(by clear * - hM4 hbnl; omega) ≠ z := fun h => by
            have hd0 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 :=
              (s5_list_432_counts hbn_pw hbn_rng).2.2.1 0 (by clear * - hM4 hbnl; omega) (by rw [hbn_4]; clear * - hc1; omega)
            rw [h] at hd0; clear * - hd0 hzd2; omega
          have hmem_er : bn[0]'(by clear * - hM4 hbnl; omega) ∈ bn.erase z :=
            (List.mem_erase_of_ne hne).mpr (List.getElem_mem _)
          have hbj_le0 := hbj_le4 0 (by clear * - hM4; omega) hjb_pos
          have hb0_u1 : (b[0]'(by clear * - hM4 hbl; omega)).dF = (b[0]'(by clear * - hM4 hbl; omega)).u1 :=
            (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
          exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), hmem_er, by rw [hbn_0_eq, hb0_u1]; clear * - hzw hbj_le0 hbj_u1_eq; omega⟩
        · right; refine ⟨w, ?_, hzw⟩
          have hms : (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) = ((b.erase z : List S5Item) : Multiset S5Item) := by
            have hne_bz : bj ≠ z := fun h => by rw [← h] at hzd2; clear * - hzd2 hjb_deg; omega
            have h1 := congrArg (fun ms : Multiset S5Item => ms.erase z) hbn_eq
            rw [Multiset.erase_cons_tail _ hne_bz, Multiset.coe_erase, Multiset.coe_erase] at h1
            exact h1
          have hwm : w ∈ (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) := by
            rw [hms]; exact Multiset.mem_coe.mpr hwer
          rcases Multiset.mem_cons.mp hwm with rfl | hw'
          · exact absurd rfl hwbj
          · exact Multiset.mem_coe.mp hw'
    let Dm1 := max Dm (2 + bj.u1 + cj.u1)
    let B_hi1 := max B_hi bj.u1
    let C_hi1 := max C_hi cj.u1
    have hhubb' : 3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ := by
      have hdf_b := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hbn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdf_b
      dsimp only [s5ItemsDF] at hubb ⊢; clear * - hubb hdf_b hjb_deg hsr; omega
    have hBhi1 : ∀ it ∈ bn, it.deg = 4 → B_hi1 ≤ it.u1 := fun it hit hd4 => by
      dsimp only [B_hi1]; apply max_le (hBhi it (hbn_sub it hit) hd4)
      have hcnt := congrArg (fun ms : Multiset S5Item => ms.count it) hbn_eq
      simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
      by_cases he : it = bj
      · subst he; exact le_rfl
      · rcases List.getElem_of_mem (hbn_sub it hit) with ⟨k, hk, rfl⟩
        by_cases hlt : k < jb
        · exact hbj_le4 k (by clear * - hk hbl; omega) hlt
        · have hk_le : k < c₁ + (k_rem + 1) := by
            by_contra hge
            have hle := hb4g k hk
            have hd_le3 : (b[k]'hk).deg ≤ 3 := by
              by_cases h3 : k < (b.filter (fun z => decide (z.deg = 4))).length + (b.filter (fun z => decide (z.deg = 3))).length
              · have := (s5_list_432_counts hbpw hbrng).2.2.2.1 k hk (by rw [hb4]; clear * - hge; omega) h3; clear * - this; omega
              · have := (s5_list_432_counts hbpw hbrng).2.2.2.2 k hk (by clear * - h3; omega); clear * - this; omega
            clear * - hd4 hd_le3; omega
          have hkeq : k = jb := by dsimp only [jb] at hlt ⊢; clear * - hlt hk_le; omega
          exact absurd (by subst hkeq; rfl) he
    have hChi1 : ∀ it ∈ cn, it.deg = 3 → C_hi1 ≤ it.u1 := fun it hit hd3 => by
      dsimp only [C_hi1]
      have hin : it ∈ c := by
        rcases hcn_mem it hit with rfl | h; exfalso; clear * - hd3 hc0'_deg; omega; exact h
      apply max_le (hChi it hin hd3)
      rcases List.getElem_of_mem hin with ⟨k, hk, rfl⟩
      have hkr : k < r := by
        by_contra hge
        have hd2 := (s5_list_32_counts hcpw hcrng).2.2.2 k hk (by rw [hc3]; clear * - hge; omega)
        clear * - hd3 hd2; omega
      exact hcj_le3 k (by clear * - hk hcl; omega) hkr
    have hDm3' : 3 ≤ Dm1 → B_hi1 + 1 ≤ b₁ ∧ ∃ y ∈ cn, Dm1 ≤ s5ItemO y := fun h3 => by
      dsimp only [Dm1, B_hi1] at h3 ⊢
      by_cases hle : Dm ≤ 2 + bj.u1 + cj.u1
      · have hmax : max Dm (2 + bj.u1 + cj.u1) = 2 + bj.u1 + cj.u1 := max_eq_right hle
        have hB_old : B_hi + 1 ≤ b₁ := by
          by_cases h3old : 3 ≤ Dm
          · exact (hDm3 h3old).1
          · by_cases hb0 : B_hi = 0
            · clear * - hb0 hb1; omega
            · have hbj_ge : B_hi ≤ bj.u1 := hBhi bj (List.getElem_mem _) hjb_deg
              clear * - hbj_ge hbj_lt_b1; omega
        exact ⟨by clear * - hB_old hbj_lt_b1; omega, c0', hc0'_in, by rw [hc0'_O, hmax]⟩
      · have hmax : max Dm (2 + bj.u1 + cj.u1) = Dm := max_eq_left (by clear * - hle; omega)
        have h3old : 3 ≤ Dm := by clear * - h3 hmax; omega
        rcases hDm3 h3old with ⟨hB_old, y, hy_in, hy_O⟩
        have hy_deg2 : y.deg = 2 := by
          have hyr := hcrng y hy_in
          by_contra hne2
          have hy3 : y.deg = 3 := by clear * - hyr hne2; omega
          have hy0 := s5Item_u1_only_O0 y (hc3op y hy_in hy3)
          clear * - hy0 hy_O h3old; omega
        have hy_cn : y ∈ cn := by
          have hcnt := congrArg (fun ms : Multiset S5Item => ms.count y) hcn_eq
          change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count y = (c0' ::ₘ (c : Multiset S5Item)).count y at hcnt
          have hne_cj : y ≠ cj := fun h => by rw [h] at hy_deg2; clear * - hy_deg2 hjc_deg; omega
          have hne_c0 : y ≠ c0 := fun h => by rw [h] at hy_deg2; clear * - hy_deg2 hhc_deg; omega
          simp only [Multiset.count_cons, Multiset.coe_count, hne_cj, hne_c0, ↓reduceIte] at hcnt
          have hpos : 0 < c.count y := List.count_pos_iff.mpr hy_in
          exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
        exact ⟨by clear * - hB_old hbj_lt_b1; omega, y, hy_cn, by rw [hmax]; exact hy_O⟩
    have hsr_next : sr - (bj.deg - 2) = m + c₁ - 1 + 2 * k_rem := by clear * - hsr hjb_deg; omega
    rcases ih (M := M - 1) (sr := sr - (bj.deg - 2)) (Dm := Dm1) (B_hi := B_hi1) (C_hi := C_hi1) bn cn
        (by clear * - hM4; omega) hb1 hc1 (le_trans hDm1 (le_max_left _ _)) hbnl hcnl hbnlex hcnlex
        hbn_all hcn_all hbn_rng hcn_rng (fun it hit => hb1op it (hbn_sub it hit))
        (fun it hit q hq => by
          rcases hcn_mem it hit with rfl | hin
          · rcases List.mem_cons.mp hq with rfl | hrest
            · exact ⟨by clear * - hop_df; omega, le_trans (by clear * - hop_df; omega) (le_max_right _ _)⟩
            · have := hc3op c0 (List.getElem_mem _) hhc_deg q hrest
              exact ⟨by omega, le_trans (by omega) (le_trans hDm1 (le_max_left _ _))⟩
          · have h1 := hcops it hin q hq
            exact ⟨h1.1, le_trans h1.2 (le_max_left _ _)⟩)
        (fun it hit hd3 => by
          rcases hcn_mem it hit with rfl | hin
          · exfalso; clear * - hd3 hc0'_deg; omega
          · exact hc3op it hin hd3)
        (fun it hit hd2 => by
          rcases hcn_mem it hit with rfl | hin
          · exact ⟨by rw [hc0'_O]; exact le_max_right _ _, by rw [hc0'_u1, hcn_0_eq]; exact hc0_le_top⟩
          · have h1 := hc2inv it hin hd2
            exact ⟨le_trans h1.1 (le_max_left _ _), by rw [hcn_0_eq]; exact h1.2⟩)
        hbd2' hbn_4 hbn_3 hcn_3 hsr_next hbn_big hBhi1 hChi1
        (by dsimp only [Dm1, B_hi1, C_hi1]; clear * - hDm_le; omega) hDm3'
        hs1' hs2' hsrc' hsrb' hhubb' with
      ⟨bf, cf, M', Dm', B_hi', C_hi', hM3', hM'le, hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
       hbfrng', hcfrng', hbf1', hcfops', hcf3', hcf2', hbfd2', hbf4', hbf3', hcf3l', hBhi', hChi',
       hDm_le', hDm3'', hs1'', hs2'', hwm'', hcm'', hds'', hdf'', hsrc'', hsrb'', hubb''⟩
    have hM'le' : M' ≤ M := by clear * - hM'le; omega
    have hwm_f := hwm''.trans hwm'
    have hcm_f := hcm''.trans hcm'
    have hds_f := hds''.trans hds'
    have hdf_f := hdf''.trans hdf'
    exact ⟨bf, cf, M', Dm', B_hi', C_hi', hM3', hM'le', hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
      hbfrng', hcfrng', hbf1', hcfops', hcf3', hcf2', hbfd2', hbf4', hbf3', hcf3l', hBhi', hChi',
      hDm_le', hDm3'', hs1'', hs2'', hwm_f, hcm_f, hds_f, hdf_f, hsrc'', hsrb'', hubb''⟩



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

/-- Universal F3-A low-regime Dm >= 3 box theta-certificate producer. -/
def H3 : Prop :=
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

/-- Universal F3-A theta-certificate realization (postfix 4-constructor S5Op stack). -/
def H4 : Prop :=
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

private lemma s5_call_H4_from_tg [Fact H4] {n d p q t sr b₁ c₁ d0 : ℕ}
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
  have hH4 : H4 := Fact.out
  dsimp only [H4] at hH4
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

variable [Fact H1] [Fact H2] [Fact H3] [Fact H4]

omit [Fact H2] [Fact H3] [Fact H4] in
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

omit [Fact H3] in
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

omit [Fact H3] in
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

omit [Fact H1] [Fact H2] in
private lemma s5_box_bridge_common {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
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
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hH3 : H3 := Fact.out
  dsimp only [H3] at hH3
  set n := M - 3
  have hn3 : n + 3 = M := by clear * - hM3; omega
  have hn2 : n + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin (n + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin (n + 2), (eN u).val = u.val := fun _ => rfl
  let B : Fin (n + 3) → S5Item := fun i => b_cur[i.val]'(by clear * - hblen hn3 i; omega)
  let C : Fin (n + 3) → S5Item := fun i => c_in[i.val]'(by clear * - hclen hn3 i; omega)
  let O (s : Bool) (i : Fin (n + 3)) : List ℕ := ((if s then B i else C i).ops).map s5OpDF
  let e0 : Bool → ℕ := fun s => if s then d_start else d_end
  let k0 : Bool → ℕ := fun s => if s then eb0 else ec0
  let j : Bool → Fin (n + 2) := fun s => eN.symm (if s then js else je)
  let di : Fin (n + 2) → ℕ := fun u => d_int[u.val]'(by clear * - hdil hn2 u; omega)
  let ek : Bool → Fin (n + 2) → ℕ := fun s u =>
    if s then eb_int[u.val]'(by clear * - hebl hn2 u; omega) else ec_int[u.val]'(by clear * - hecl hn2 u; omega)
  have hO_sum : ∀ s i, (O s i).sum = (if s then B i else C i).dF := fun s i => by
    have aux : ∀ ops, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
      induction ops with | nil => rfl | cons a r ih => simp [s5OpsDF, ih]
    exact aux _
  have hdf_tot : (∑ s : Bool, ∑ i : Fin (n + 3), (O s i).sum) = s5ItemsDF b_cur + s5ItemsDF c_in := by
    rw [Fintype.sum_bool]; simp_rw [hO_sum]
    rw [s5ItemsDF, s5ItemsDF, list_sum_map_eq_fin_sum b_cur (hblen.trans hn3.symm),
      list_sum_map_eq_fin_sum c_in (hclen.trans hn3.symm)]; rfl
  specialize hH3 n p q t sr b₁ c₁ Dm d_00 e0 k0 j di ek O
  simp only [hn3] at hH3
  rcases hH3 hp2 hpq hq3 hqt hMt1 hMpq hDm3
      (fun s i x hx => by
        rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
        cases s
        · exact hbd_c _ (List.getElem_mem _) op hop
        · exact hbd_b _ (List.getElem_mem _) op hop)
      (by
        have h1 : (∑ u : Fin (n + 2), di u) = d_int.sum := by
          simpa [di] using (list_sum_map_eq_fin_sum d_int (hdil.trans hn2.symm) id).symm
        simpa [e0, h1] using hd_tot)
      (by
        have h1 : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
          simpa [ek] using (list_sum_map_eq_fin_sum eb_int (hebl.trans hn2.symm) id).symm
        simpa [k0, h1] using heb_tot)
      (by
        have h1 : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
          simpa [ek] using (list_sum_map_eq_fin_sum ec_int (hecl.trans hn2.symm) id).symm
        simpa [k0, h1] using hec_tot)
      (fun hs he hje => hjs_ne hs he (by simpa [j] using congrArg eN hje))
      (by rw [hdf_tot]; clear * - hsum_f; omega)
      (fun u => by
        rw [hO_sum true u.succ, hO_sum false u.succ]
        have hu := hcost_leB (eN u)
        simp only [heN] at hu
        simp only [B, C, ek, Fin.val_succ, ite_true, Bool.false_eq_true, ite_false]
        clear * - hu; omega)
      hcond with
    ⟨m, P, tg, htg_len, hd0, hforb, hm, hF0, hF1, hF2, hW⟩
  have hB_ds : (∑ i, (B i).ds) = s5ItemsDS b_cur := by
    rw [s5ItemsDS, list_sum_map_eq_fin_sum b_cur (hblen.trans hn3.symm) S5Item.ds]
  have hC_ds : (∑ i, (C i).ds) = s5ItemsDS c_in := by
    rw [s5ItemsDS, list_sum_map_eq_fin_sum c_in (hclen.trans hn3.symm) S5Item.ds]
  have hB_wms : (List.ofFn (fun i => (B i).deg + (B i).dbw) : Multiset ℕ) = s5ItemsWMs b_cur := by
    rw [s5ItemsWMs, list_coe_map_eq_ofFn b_cur (hblen.trans hn3.symm)]
  have hC_cms : (List.ofFn (fun i => (C i).deg + (C i).dbc) : Multiset ℕ) = s5ItemsCMs c_in := by
    rw [s5ItemsCMs, list_coe_map_eq_ofFn c_in (hclen.trans hn3.symm)]
  have hB_be : (∑ i, (B i).bExt) = s5ItemsBExt b_cur := by
    rw [s5ItemsBExt, list_sum_map_eq_fin_sum b_cur (hblen.trans hn3.symm) S5Item.bExt]
  have hC_be : (∑ i, (C i).bExt) = s5ItemsBExt c_in := by
    rw [s5ItemsBExt, list_sum_map_eq_fin_sum c_in (hclen.trans hn3.symm) S5Item.bExt]
  have hB_ce : (∑ i, (B i).cExt) = s5ItemsCExt b_cur := by
    rw [s5ItemsCExt, list_sum_map_eq_fin_sum b_cur (hblen.trans hn3.symm) S5Item.cExt]
  have hC_ce : (∑ i, (C i).cExt) = s5ItemsCExt c_in := by
    rw [s5ItemsCExt, list_sum_map_eq_fin_sum c_in (hclen.trans hn3.symm) S5Item.cExt]
  have hres := s5_call_H4_from_tg (n := n) (d := d) (p := p) (q := q) (t := t) (sr := sr) (b₁ := b₁) (c₁ := c₁) (d0 := d_00)
    e0 k0 m j di ek P B C (fun i => hb_all _ (List.getElem_mem _)) (fun i => hc_all _ (List.getElem_mem _)) tg
    (fun s i => by simpa [O] using htg_len s i) hd0
    (fun hs he hje => hjs_ne hs he (by simpa [j] using congrArg eN hje))
    (by
      have h1 : (∑ u : Fin (n + 2), di u) = d_int.sum := by
        simpa [di] using (list_sum_map_eq_fin_sum d_int (hdil.trans hn2.symm) id).symm
      simpa [e0, h1] using hd_tot)
    (by
      have h1 : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
        simpa [ek] using (list_sum_map_eq_fin_sum eb_int (hebl.trans hn2.symm) id).symm
      simpa [k0, h1] using heb_tot)
    (by
      have h1 : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
        simpa [ek] using (list_sum_map_eq_fin_sum ec_int (hecl.trans hn2.symm) id).symm
      simpa [k0, h1] using hec_tot)
    (fun s => by cases s; simpa [e0, k0, C] using hc0_eq; simpa [e0, k0, B] using hb0_eq)
    (fun s u => by
      have hpu := hpt u.val (by clear * - hn2 u; omega)
      have hj_iff : ∀ s', (u = j s') ↔ (u.val = (if s' then js else je).val) := fun s' => by
        simp [j, Fin.ext_iff, eN]
      cases s
      · simpa [e0, di, ek, C, hj_iff true] using hpu.2
      · simpa [e0, di, ek, B, hj_iff false] using hpu.1)
    hforb hm hF0 hF1 hF2 hW (by rw [hB_ds, hC_ds]; exact hd)
  rw [hB_ds, hC_ds, hB_wms, hC_cms, hB_be, hC_be, hB_ce, hC_ce] at hres
  exact hres

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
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

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma s5_box_o2_eq (ops1 ops2 : List S5Op) :
    (((ops1 ++ ops2).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
    ((ops1.map s5OpDF ++ ops2.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum := by
  rw [← List.map_append, List.filter_map]; simp [Function.comp_def]

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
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

omit [Fact H1] [Fact H2] in
private lemma s5_originA1_F3_box_core {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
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
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
  have heNs : ∀ v : Fin (M - 1), (eN.symm v).val = v.val := fun _ => rfl
  refine s5_box_bridge_common hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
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

omit [Fact H1] [Fact H2] in
private lemma s5_F3A_box_core_W0pos {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 u0_box W0_box : ℕ}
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
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hn2 : (M - 3) + 2 = M - 1 := by clear * - hM3; omega
  let eN : Fin ((M - 3) + 2) ≃ Fin (M - 1) := finCongr hn2
  have heN : ∀ u : Fin ((M - 3) + 2), (eN u).val = u.val := fun _ => rfl
  refine s5_box_bridge_common hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b_cur c_in hblen hclen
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


omit [Fact H1] [Fact H2] in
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
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
      fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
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
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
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
    have hsp_c : ((c_in[0]'(by clear * - hM3 hclen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(by clear * - u hclen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsU1 c_in := by
      cases c_in with | nil => simp at hclen; clear * - hclen hM3; omega | cons a tl =>
        simp only [s5ItemsU1, s5ItemU1, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hclen ⊢; clear * - hclen; omega)
        intro i hi _; simp [List.getElem_cons_succ, s5ItemU1]
    have htot : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
        (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum =
        ebi'.sum + eci'.sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(by clear * - u hclen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hLsum ebi' hebl', hLsum eci' hecl', hmap_fr, hmap_fr, hmap_fr, hmap_fr, hmap_fr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append]; clear * - ; omega)
    rw [List.filter_append, List.length_append, htot]
    clear * - hms_df hsp_b hsp_c hebt' hect'; omega
  have hrun_core : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (hb'0 : b'[0]'(by clear * - hM3 hb'l; omega) = b_cur[0]'(by clear * - hM3 hblen; omega))
      (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr →
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = je.val then d_end else 0) + ebi'[i]'(by clear * - hi hebl'; omega) =
          (b'[i + 1]'(by clear * - hi hb'l; omega)).deg ∧
        2 + di'[i]'(by clear * - hi hdil'; omega) + (if i = js.val then d_start else 0) + eci'[i]'(by clear * - hi hecl'; omega) =
          (c_in[i + 1]'(by clear * - hi hclen; omega)).deg) →
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (∀ u : Fin (M - 1), 1 + ((b'[u.val + 1]'(by clear * - u hb'l; omega)).dF + (c_in[u.val + 1]'(by clear * - u hclen; omega)).dF) +
        (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) ≤ (t - M) + q - 1) →
      ((eb0 + ec0) + (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (ebi'[u1.val]'(by clear * - u1 hebl'; omega) + eci'[u1.val]'(by clear * - u1 hecl'; omega)) +
            (((b'[u1.val + 1]'(by clear * - u1 hb'l; omega)).ops ++ (c_in[u1.val + 1]'(by clear * - u1 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (ebi'[u2.val]'(by clear * - u2 hebl'; omega) + eci'[u2.val]'(by clear * - u2 hecl'; omega)) +
            (((b'[u2.val + 1]'(by clear * - u2 hb'l; omega)).ops ++ (c_in[u2.val + 1]'(by clear * - u2 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
        fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
        fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b' hb'l hb'ms hb'0 di' ebi' eci' hdil' hebl' hecl' hdt' hpt' hebt' hect' hcost' h2wu_ex
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_w : s5ItemsWMs b' = s5ItemsWMs b_cur := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hb'ms
    have hms_be : s5ItemsBExt b' = s5ItemsBExt b_cur := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hb'ms
    have hms_ce : s5ItemsCExt b' = s5ItemsCExt b_cur := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hb'ms
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hms_ds : s5ItemsDS b' = s5ItemsDS b_cur := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hb'ms
    have hu0_raw_eq : (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 := by
      rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hW0u0 : Dm - 2 ≤ (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
      rw [hu0_raw_eq]; rcases hDm_hub with h | ⟨h, _⟩ <;> (clear * - h; omega)
    have hCap0' : Dm + max (Dm - 2)
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hcap_sum b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect', hu0_raw_eq]; exact hCap0
    have hO_ub : ∀ u : Fin (M - 1),
        let ops0 := ((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        let u0_raw := (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length
        let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
        let opsu := ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨ ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2) := by
      intro u ops0 u0_raw O0_eff opsu; left
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
      have hO0_eq : (ops0.map s5OpDF).sum = (((c_in[0]'(by clear * - hM3 hclen; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [ops0]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hOu_eq : (opsu.map s5OpDF).sum = (((c_in[u.val + 1]'(by clear * - u hclen; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [opsu]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hu0_eq : u0_raw = (b_cur[0]'(by clear * - hM3 hblen; omega)).dF +
          ((c_in[0]'(by clear * - hM3 hclen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length := by
        dsimp only [u0_raw]; rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]
      rcases (hO_dom u).2 with hDm_b0 | hO_ok
      · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
        · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; clear * - h0_sp hu_sp hDm_b0 hdom; omega
        · dsimp only [O0_eff]; rw [hOu_eq]; dsimp only [s5ItemO] at hO0; clear * - hO0; omega
      · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; simpa only [s5ItemO, S5Item.u1, s5ItemU1] using hO_ok
    rcases s5_originA1_F3_box_core (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b' c_in hb'l hclen
        (fun it hit => hb_all it (hb'_sub it hit)) hc_all (fun it hit => hbd_b it (hb'_sub it hit)) hc_ops
        js je di' ebi' eci' hdil' hebl' hecl' hdt' (by rw [hb'0]; exact hb0_eq) hc0_eq hpt' hebt' hect' hjs_ne
        (by rw [hms_df]; exact hsum_f) hW0u0 hCap0' hO_ub hcost' (fun htight => by
          rcases h2wu_ex htight with ⟨u1, u2, hne, h1, h2⟩
          let pred : Fin (M - 1) → Bool := fun u =>
            decide (1 ≤ (ebi'[u.val]'(by clear * - u hebl'; omega) + eci'[u.val]'(by clear * - u hecl'; omega)) +
              (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(by clear * - u hclen; omega)).ops).filter
                (fun op => decide (s5OpDF op = 1))).length)
          have hnd : ((List.finRange (M - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hsub : ({u1, u2} : Finset (Fin (M - 1))) ⊆ ((List.finRange (M - 1)).filter pred).toFinset := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred, decide_eq_true_eq]
            rcases hx with rfl | rfl; exact h1; exact h2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this)
        (by rw [hms_ds]; exact hd) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩
  by_cases hnot_tight : ¬ ((eb0 + ec0) + (((b_cur[0]'(by clear * - hM3 hblen; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(by clear * - hM3 hblen; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length) ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(by clear * - u1 hebl; omega) + ec_int[u1.val]'(by clear * - u1 hecl; omega)) +
          (((b_cur[u1.val + 1]'(by clear * - u1 hblen; omega)).ops ++ (c_in[u1.val + 1]'(by clear * - u1 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(by clear * - u2 hebl; omega) + ec_int[u2.val]'(by clear * - u2 hecl; omega)) +
          (((b_cur[u2.val + 1]'(by clear * - u2 hblen; omega)).ops ++ (c_in[u2.val + 1]'(by clear * - u2 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · exact hrun_core b_cur hblen rfl rfl d_int eb_int ec_int hdil hebl hecl hd_tot hpt heb_tot hec_tot hcost_leB
      (fun htight => hnot_tight.resolve_left (fun h => h htight))
  · push Not at hnot_tight
    rcases hnot_tight with ⟨htight, hno2⟩
    have hu0_cur_eq : (((b_cur[0]'(by clear * - hM3 hblen; omega)).ops ++ (c_in[0]'(by clear * - hM3 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 := by
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hDm_hub0 : Dm - 2 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 := by
      rcases hDm_hub with h | ⟨hge, hstr | ⟨u1, u2, hne, h1, h2⟩⟩
      · exact h
      · rw [hu0_cur_eq] at htight; clear * - htight hstr hDm3; omega
      · exfalso
        have h1' : 1 ≤ (eb_int[u1.val]'(by clear * - u1 hebl; omega) + ec_int[u1.val]'(by clear * - u1 hecl; omega)) +
            (((b_cur[u1.val + 1]'(by clear * - u1 hblen; omega)).ops ++ (c_in[u1.val + 1]'(by clear * - u1 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h1; clear * - h1; omega
        have h2' : 1 ≤ (eb_int[u2.val]'(by clear * - u2 hebl; omega) + ec_int[u2.val]'(by clear * - u2 hecl; omega)) +
            (((b_cur[u2.val + 1]'(by clear * - u2 hblen; omega)).ops ++ (c_in[u2.val + 1]'(by clear * - u2 hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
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
        ∃ x y z : Perm (Fin d),
          fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
          fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
          fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
          x * y * z = 1 ∧ Transitive x y z := by
      rintro ⟨hge1, hO_str⟩
      let u0_b := (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).u1 - 1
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
    have hDm_sum0 : Dm - 2 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).dF := by
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      dsimp only [S5Item.u1, s5ItemU1] at hDm_hub0; clear * - hDm_hub0 h0_sp; omega
    have hex_b : ∃ ub : Fin (M - 1), 1 ≤ eb_int[ub.val]'(by clear * - ub hebl; omega) := by
      by_contra h0; push Not at h0
      have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz heb_tot hW0z hc1; omega
    have hex_c : ∃ uc : Fin (M - 1), 1 ≤ ec_int[uc.val]'(by clear * - uc hecl; omega) := by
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
        eb_int[v.val]'(by clear * - v hebl; omega) + ec_int[v.val]'(by clear * - v hecl; omega) = 0 := fun v hv => by
      have := hno2 u0 v hv.symm (by clear * - hu0_b; omega); clear * - this; omega
    have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
        (∀ v : Fin (M - 1), v ≠ u0 → L[v.val]'(by clear * - v hL; omega) = 0) →
        L.sum = L[u0.val]'(by clear * - u0 hL; omega) := fun L hL hz => by
      have hof : L = List.ofFn (fun k : Fin (M - 1) => L[k.val]'(by clear * - k hL; omega)) := by
        apply List.ext_getElem (by simp [hL]); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
      simp [Finset.sum_eq_zero (fun v hv => hz v (Finset.ne_of_mem_erase hv))]
    have heb_u0 : eb_int[u0.val]'(by clear * - u0 hebl; omega) = c₁ := by
      have h1 := hsum_only eb_int hebl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 heb_tot hW0z; omega
    have hec_u0 : ec_int[u0.val]'(by clear * - u0 hecl; omega) = b₁ := by
      have h1 := hsum_only ec_int hecl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 hec_tot hW0z; omega
    have hb0_3 : (b_cur[0]'(by clear * - hM3 hblen; omega)).deg = 3 := by clear * - hb0_eq hd_hub0 hW0z; omega
    have hc0_3 : (c_in[0]'(by clear * - hM3 hclen; omega)).deg = 3 := by clear * - hc0_eq hd_hub0 hW0z; omega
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
        (L[0]'(by clear * - hM3 hL; omega)).dF + (L[v.val + 1]'(by clear * - v hL; omega)).dF ≤ s5ItemsDF L := fun L hL v => by
      cases L with
      | nil => simp at hL; clear * - hL hM3; omega
      | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); clear * - this; omega
    rcases hdom_or_strict with hb_dom | (hstr | h4b | h4c | ⟨hb_ge3, hE3, hCu3_dom⟩ | ⟨u1, u2, hne12, hu1d, hu2d⟩)
    · have hc1_eq1 : c₁ = 1 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1 hd_hub0; omega
      have hdi_u0_0 : d_int[u0.val]'(by clear * - u0 hdil; omega) = 0 := by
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
          ∃ x y z : Perm (Fin d),
            fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS b_cur + s5ItemsDS c_in) 1 ∧
            fullCycleType y = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in + Multiset.replicate b₁ 1 ∧
            fullCycleType z = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in + Multiset.replicate c₁ 1 ∧
            x * y * z = 1 ∧ Transitive x y z := by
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
      by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(by clear * - v hdil; omega) = 0
      · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
        have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
        set b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
        have hbsw_l : b_sw.length = M := by simp [b_sw, hblen]
        have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
        have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[0]'(by clear * - hM3 hblen; omega) :=
          List.getElem_swap_of_ne (by clear * - ; omega) (by clear * - ; omega) _
        have hbsw_u0 : b_sw[u0.val + 1]'(by clear * - u0 hbsw_l; omega) = b_cur[v.val + 1]'(by clear * - v hblen; omega) := by
          dsimp only [b_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - v hblen; omega)]
        have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = b_cur[u0.val + 1]'(by clear * - u0 hblen; omega) := by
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
        have hbv2 : (b_cur[v.val + 1]'(by clear * - v hblen; omega)).deg = 2 := by
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
        have hbv_d2 : 2 * (b_cur[v.val + 1]'(by clear * - v hblen; omega)).dF ≤ s5ItemsDF b_cur + 1 := by
          rcases hb_d2 _ (List.getElem_mem _) hbv2 with h0 | ⟨w, hw_er, hzw⟩
          · clear * - h0; omega
          · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := b_cur) (n := v.val + 1) (by clear * - v hblen; omega)))
            have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
        have hB0_u0_v : (b_cur[0]'(by clear * - hM3 hblen; omega)).dF +
            (b_cur[u0.val + 1]'(by clear * - u0 hblen; omega)).dF +
            (b_cur[v.val + 1]'(by clear * - v hblen; omega)).dF ≤ s5ItemsDF b_cur := by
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
        have hC0_u0_v : (c_in[0]'(by clear * - hM3 hclen; omega)).dF +
            (c_in[u0.val + 1]'(by clear * - u0 hclen; omega)).dF +
            (c_in[v.val + 1]'(by clear * - v hclen; omega)).dF ≤ s5ItemsDF c_in := by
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
        have hcu10 : (c_in[0]'(by clear * - hM3 hclen; omega)).u1 ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).dF := by
          have haux : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op) → (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
            intro L; induction L with | nil => intro _; simp [s5OpsDF] | cons a tl ih =>
              intro h; have h1 := h a (by simp); have h2 := ih (fun x hx => h x (by simp [hx]))
              simp only [s5OpsDF]; by_cases ha : s5OpDF a = 1
              · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]; clear * - h1 h2; omega
              · rw [List.filter_cons_of_neg (by simpa using ha)]; clear * - h1 h2; omega
          exact haux _ (fun op hop => (hc_ops _ (List.getElem_mem _) op hop).1)
        have hno2_v := hno2 u0 v hv_ne.symm (by clear * - hu0_b; omega)
        rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at hno2_v
        have hbv_dF0 : (b_cur[v.val + 1]'(by clear * - v hblen; omega)).dF = 0 := by clear * - hno2_v; omega
        have hcv_u1_0 : ((c_in[v.val + 1]'(by clear * - v hclen; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
          clear * - hno2_v; omega
        have hCv_O : Dm - 2 ≤ (b_cur[0]'(by clear * - hM3 hblen; omega)).dF ∨
            (c_in[v.val + 1]'(by clear * - v hclen; omega)).dF ≤
              (b_cur[0]'(by clear * - hM3 hblen; omega)).dF + (c_in[0]'(by clear * - hM3 hclen; omega)).dF + 2 := by
          rcases (hO_dom v).2 with h | h
          · exact Or.inl h
          · right
            have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
            have hv_sp := hc_split _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - v hclen; omega))
            dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h hDm_hub0; clear * - h h0_sp hv_sp hcv_u1_0 hDm_hub0 hDm3; omega
        have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
        have hcost_sw : ∀ w : Fin (M - 1), 1 + ((b_sw[w.val + 1]'(by clear * - w hbsw_l; omega)).dF + (c_in[w.val + 1]'(by clear * - w hclen; omega)).dF) +
            (ebi'[w.val]'(by clear * - w hebi'_l; omega) + ec_int[w.val]'(by clear * - w hecl; omega)) ≤ (t - M) + q - 1 := fun w => by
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
        have hdi_all1 : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(by clear * - v hdil; omega) = 1 := fun v hv => by
          have hpos : 1 ≤ d_int[v.val]'(by clear * - v hdil; omega) := Nat.pos_of_ne_zero (hv_z v hv)
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
          have hle := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
          clear * - hpos h hz hle hb0_3; omega
        by_cases hb1_ge2 : 2 ≤ b₁
        · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
          have hv_ne : v ≠ u0 := fun h => by
            have := congrArg Fin.val h; dsimp only [v] at this
            split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
          have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
          have hv_di1 : d_int[v.val]'(by clear * - v hdil; omega) = 1 := hdi_all1 v hv_ne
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
          have hcost_sh : ∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(by clear * - w hblen; omega)).dF + (c_in[w.val + 1]'(by clear * - w hclen; omega)).dF) +
              (ebi'[w.val]'(by simp [ebi', hebl]) + eci'[w.val]'(by simp [eci', hecl])) ≤ (t - M) + q - 1 := fun w => by
            by_cases hwu : w = u0
            · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
              have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
            · by_cases hwv : w = v
              · subst w; simp only [ebi', eci', List.getElem_set_self]
                have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
                have hB0_v := hsum0_v b_cur hblen v
                have hC0_v := hsum0_v c_in hclen v
                have hcv_3 : 3 ≤ (c_in[v.val + 1]'(by clear * - v hclen; omega)).deg := by
                  have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
                have hsr_m2 : sr = M - 2 := by
                  have hdis : d_int.sum = M - 2 := by
                    have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(by clear * - k hdil; omega)) := by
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
                  have hCv : (c_in[v.val + 1]'(by clear * - v hclen; omega)).dF ≤ (c_in[0]'(by clear * - hM3 hclen; omega)).dF + Dm := by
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
                have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(by clear * - k hdil; omega)) := by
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


omit [Fact H1] [Fact H2] in
private lemma s5_F3A_EQ4_ordered_dmge3 {d M' p q t sr' b₁ c₁ a4 a3' c3' c2' Bf Cf : ℕ}
    (hM'5 : 5 ≤ M') (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M' + 1 ≤ t) (hMpq : M' ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (ha4_pos : 1 ≤ a4) (hc3'_pos : 1 ≤ c3') (hc2'_ge2 : 2 ≤ c2') (hsr'3 : 3 ≤ sr')
    (hBC0 : ¬ Bf + Cf = 0)
    (bn cn : List S5Item) (hbnl : bn.length = M') (hcnl : cn.length = M')
    (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
    (hbn_all : ∀ it ∈ bn, it.valid true) (hcn_all : ∀ it ∈ cn, it.valid false)
    (hbn_r : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4) (hcn_r : ∀ it ∈ cn, 2 ≤ it.deg ∧ it.deg ≤ 4)
    (hbn4e : (bn.filter (fun z => decide (z.deg = 4))).length = a4)
    (hbn3e : (bn.filter (fun z => decide (z.deg = 3))).length = a3')
    (hcn4e : (cn.filter (fun z => decide (z.deg = 4))).length = a4 + b₁)
    (hcn3e : (cn.filter (fun z => decide (z.deg = 3))).length = c3')
    (hbn_tot : a4 + a3' ≤ M') (hcn_tot : a4 + b₁ + c3' + c2' = M')
    (ha3'_eq : a3' = b₁ + c3' + c₁) (hsr'_eq : 2 * a4 + b₁ + c3' = 1 + sr')
    (hbn_att : ∀ it ∈ bn, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcn4_att : ∀ it ∈ cn, it.deg = 4 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hcn2_att : ∀ it ∈ cn, it.deg = 2 → ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hcn3_inv : ∀ it ∈ cn, it.deg = 3 →
      (∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x []) ∨
      ∃ op0 rest, it.ops = op0 :: rest ∧ 2 ≤ s5OpDF op0 ∧ s5OpDF op0 ≤ 2 + Bf + Cf ∧
        (∀ q ∈ rest, ∃ x, q = S5Op.attachW x []) ∧ s5OpsDF rest ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF)
    (hBf_lb : ∀ it ∈ bn, it.deg = 3 → Bf ≤ it.dF)
    (hCf_lb : ∀ it ∈ cn, it.deg = 2 → Cf ≤ it.dF)
    (hCf_top : 0 < Cf → Cf ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + 1)
    (hcn_d2t : ∀ z ∈ cn, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + 1)
    (hsum_fn : p + q + t = (2 * M' + 1) + s5ItemsDF bn + s5ItemsDF cn + b₁ + c₁)
    (hubbn : 3 + sr' + s5ItemsDF bn ≤ M' + b₁)
    (hubcn : 3 + sr' + s5ItemsU1 cn ≤ M' + c₁)
    (hcn_df_gt : s5ItemsU1 cn < s5ItemsDF cn)
    (hdn : d = p + q + t + sr' + s5ItemsDS bn + s5ItemsDS cn) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr' + s5ItemsDS bn + s5ItemsDS cn) 1 ∧
      fullCycleType y = s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn := hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  rcases s5_list_432_counts hbn_pw hbn_r with ⟨_, _, hbn_4, hbn_3, hbn_2⟩
  rcases s5_list_432_counts hcn_pw hcn_r with ⟨_, _, hcn_4, hcn_3, hcn_2⟩
  have hbn_att_p := s5_items_att_u1_eq_dF bn (fun it hit op hop => Or.inl (hbn_att it hit op hop))
  have hbn0_4 : (bn[0]'(by clear * - hM'5 hbnl; omega)).deg = 4 :=
    hbn_4 0 (by clear * - hM'5 hbnl; omega) (by rw [hbn4e]; clear * - ha4_pos; omega)
  have hcn0_4 : (cn[0]'(by clear * - hM'5 hcnl; omega)).deg = 4 :=
    hcn_4 0 (by clear * - hM'5 hcnl; omega) (by rw [hcn4e]; clear * - ha4_pos hb1; omega)
  let Dm := 2 + Bf + Cf
  have hDm3 : 3 ≤ Dm := by dsimp only [Dm]; clear * - hBC0; omega
  have ha4_lt : a4 < M' := by clear * - hbn_tot ha3'_eq hc3'_pos hb1 hc1; omega
  let b_sw := bn.swap 0 a4
  have hbswl : b_sw.length = M' := by simp [b_sw, hbnl]
  have hbswms : (b_sw : Multiset S5Item) = (bn : Multiset S5Item) :=
    Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
  have hbsw_sub : ∀ it ∈ b_sw, it ∈ bn := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs bn := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt bn := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt bn := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF bn := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS bn := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hbsw_0 : b_sw[0]'(by clear * - hM'5 hbswl; omega) = bn[a4]'(by clear * - ha4_lt hbnl; omega) := by
    dsimp only [b_sw]; rw [List.getElem_swap_left, dif_pos (by clear * - ha4_lt hbnl; omega)]
  have hbsw_a4 : b_sw[a4]'(by clear * - ha4_lt hbswl; omega) = bn[0]'(by clear * - hM'5 hbnl; omega) := by
    dsimp only [b_sw]; rw [List.getElem_swap_right, dif_pos (by clear * - hM'5 hbnl; omega)]
  have hbsw_other : ∀ k (hk : k < M'), k ≠ 0 → k ≠ a4 →
      b_sw[k]'(by clear * - hk hbswl; omega) = bn[k]'(by clear * - hk hbnl; omega) := fun k hk hne0 hnea => by
    dsimp only [b_sw]; rw [List.getElem_swap_of_ne (by clear * - hne0; omega) (by clear * - hnea; omega)]
  have hbsw0_deg : (b_sw[0]'(by clear * - hM'5 hbswl; omega)).deg = 3 := by
    rw [hbsw_0]; exact hbn_3 a4 (by clear * - ha4_lt hbnl; omega) (by rw [hbn4e])
      (by rw [hbn4e, hbn3e, ha3'_eq]; clear * - hc3'_pos hb1 hc1; omega)
  have hbsw_deg_k : ∀ k (hk : k < M'), 1 ≤ k →
      (k ≤ a4 → (b_sw[k]'(by clear * - hk hbswl; omega)).deg = 4) ∧
      (a4 < k → k < a4 + a3' → (b_sw[k]'(by clear * - hk hbswl; omega)).deg = 3) ∧
      (a4 + a3' ≤ k → (b_sw[k]'(by clear * - hk hbswl; omega)).deg = 2) := fun k hk hk1 => by
    refine ⟨fun hle => ?_, fun hgt hlt => ?_, fun hge => ?_⟩
    · by_cases he : k = a4
      · subst he; rw [hbsw_a4]; exact hbn0_4
      · rw [hbsw_other k hk (by clear * - hk1; omega) he]; exact hbn_4 k (by clear * - hk hbnl; omega) (by rw [hbn4e]; clear * - hle he; omega)
    · rw [hbsw_other k hk (by clear * - hk1; omega) (by clear * - hgt; omega)]
      exact hbn_3 k (by clear * - hk hbnl; omega) (by rw [hbn4e]; clear * - hgt; omega) (by rw [hbn4e, hbn3e]; exact hlt)
    · rw [hbsw_other k hk (by clear * - hk1; omega) (by clear * - hge ha3'_eq hc3'_pos hb1 hc1; omega)]
      exact hbn_2 k (by clear * - hk hbnl; omega) (by rw [hbn4e, hbn3e]; exact hge)
  let d_int : List ℕ := List.ofFn (fun i : Fin (M' - 1) =>
    min ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2))
  let eb_int : List ℕ := List.ofFn (fun i : Fin (M' - 1) =>
    ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) -
      min ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2))
  let ec_int : List ℕ := List.ofFn (fun i : Fin (M' - 1) =>
    ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2) -
      min ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2))
  have hdil : d_int.length = M' - 1 := by simp [d_int]
  have hebl : eb_int.length = M' - 1 := by simp [eb_int]
  have hecl : ec_int.length = M' - 1 := by simp [ec_int]
  have hslot_val : ∀ i (hi : i < M' - 1),
      let k := i + 1
      d_int[i]'(by clear * - hi hdil; omega) =
        (if k ≤ a4 then 2 else if k < a4 + b₁ + c3' then 1 else 0) ∧
      eb_int[i]'(by clear * - hi hebl; omega) =
        (if a4 + b₁ + c3' ≤ k ∧ k < a4 + a3' then 1 else 0) ∧
      ec_int[i]'(by clear * - hi hecl; omega) =
        (if a4 < k ∧ k < a4 + b₁ then 1 else 0) := fun i hi => by
    dsimp only [d_int, eb_int, ec_int]; simp only [List.getElem_ofFn]
    have hkM : i + 1 < M' := by clear * - hi hM'5; omega
    rcases hbsw_deg_k (i + 1) hkM (Nat.succ_pos i) with ⟨hb4, hb3, hb2⟩
    by_cases h1 : i + 1 ≤ a4
    · have hbi := hb4 h1
      have hci := hcn_4 (i + 1) (by clear * - hkM hcnl; omega) (by rw [hcn4e]; clear * - h1 hb1; omega)
      have hna : ¬ (a4 + b₁ + c3' ≤ i + 1 ∧ i + 1 < a4 + a3') := by clear * - h1 hb1 hc3'_pos; omega
      have hnb : ¬ (a4 < i + 1 ∧ i + 1 < a4 + b₁) := by clear * - h1; omega
      rw [hbi, hci, if_pos h1, if_neg hna, if_neg hnb]; exact ⟨rfl, rfl, rfl⟩
    · by_cases h2 : i + 1 < a4 + b₁
      · have hbi := hb3 (by clear * - h1; omega) (by clear * - h2 ha3'_eq hc3'_pos hc1; omega)
        have hci := hcn_4 (i + 1) (by clear * - hkM hcnl; omega) (by rw [hcn4e]; exact h2)
        have hlt2 : i + 1 < a4 + b₁ + c3' := by clear * - h2; omega
        have hna : ¬ (a4 + b₁ + c3' ≤ i + 1 ∧ i + 1 < a4 + a3') := by clear * - hlt2; omega
        have hnb : a4 < i + 1 ∧ i + 1 < a4 + b₁ := ⟨by clear * - h1; omega, h2⟩
        rw [hbi, hci, if_neg h1, if_pos hlt2, if_neg hna, if_pos hnb]; exact ⟨rfl, rfl, rfl⟩
      · by_cases h3 : i + 1 < a4 + b₁ + c3'
        · have hbi := hb3 (by clear * - h1; omega) (by clear * - h3 ha3'_eq hc1; omega)
          have hci := hcn_3 (i + 1) (by clear * - hkM hcnl; omega) (by rw [hcn4e]; clear * - h2; omega) (by rw [hcn4e, hcn3e]; exact h3)
          have hna : ¬ (a4 + b₁ + c3' ≤ i + 1 ∧ i + 1 < a4 + a3') := by clear * - h3; omega
          have hnb : ¬ (a4 < i + 1 ∧ i + 1 < a4 + b₁) := by clear * - h2; omega
          rw [hbi, hci, if_neg h1, if_pos h3, if_neg hna, if_neg hnb]; exact ⟨rfl, rfl, rfl⟩
        · by_cases h4 : i + 1 < a4 + a3'
          · have hbi := hb3 (by clear * - h1; omega) h4
            have hci := hcn_2 (i + 1) (by clear * - hkM hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - h3; omega)
            have hna : a4 + b₁ + c3' ≤ i + 1 ∧ i + 1 < a4 + a3' := ⟨by clear * - h3; omega, h4⟩
            have hnb : ¬ (a4 < i + 1 ∧ i + 1 < a4 + b₁) := by clear * - h2; omega
            rw [hbi, hci, if_neg h1, if_neg h3, if_pos hna, if_neg hnb]; exact ⟨rfl, rfl, rfl⟩
          · have hbi := hb2 (by clear * - h4; omega)
            have hci := hcn_2 (i + 1) (by clear * - hkM hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - h3; omega)
            have hna : ¬ (a4 + b₁ + c3' ≤ i + 1 ∧ i + 1 < a4 + a3') := by clear * - h4; omega
            have hnb : ¬ (a4 < i + 1 ∧ i + 1 < a4 + b₁) := by clear * - h2; omega
            rw [hbi, hci, if_neg h1, if_neg h3, if_neg hna, if_neg hnb]; exact ⟨rfl, rfl, rfl⟩
  have hsum_range : ∀ A B, 1 ≤ A → A ≤ B → B ≤ M' →
      (∑ i : Fin (M' - 1), if A ≤ i.val + 1 ∧ i.val + 1 < B then (1 : ℕ) else 0) = B - A := fun A B hA1 hAB hBM => by
    rw [Finset.sum_boole, Nat.cast_id]
    have hcard : (Finset.univ.filter (fun i : Fin (M' - 1) => A ≤ i.val + 1 ∧ i.val + 1 < B)).card = (Finset.range (B - A)).card :=
      Finset.card_bij (fun i _ => i.val + 1 - A)
        (fun i hi => by simp at hi ⊢; clear * - hi; omega)
        (fun i₁ h₁ i₂ h₂ heq => by simp at h₁ h₂; apply Fin.ext; clear * - h₁ h₂ heq; omega)
        (fun n hn => ⟨⟨n + A - 1, by simp at hn; clear * - hn hA1 hAB hBM; omega⟩,
          by simp at hn ⊢; clear * - hn hA1 hAB hBM; omega, by simp at hn ⊢; clear * - hn hA1; omega⟩)
    rw [hcard, Finset.card_range]
  have hdtot : 0 + 0 + 0 + d_int.sum = sr' := by
    simp only [zero_add, d_int, List.sum_ofFn]
    have heq : ∑ i : Fin (M' - 1), min ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2) =
        (∑ i : Fin (M' - 1), if 1 ≤ i.val + 1 ∧ i.val + 1 < a4 + 1 then (1 : ℕ) else 0) +
        (∑ i : Fin (M' - 1), if 1 ≤ i.val + 1 ∧ i.val + 1 < a4 + b₁ + c3' then (1 : ℕ) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun i _ => ?_)
      have hs := (hslot_val i.val i.isLt).1; dsimp only [d_int] at hs; simp only [List.getElem_ofFn] at hs
      rw [hs]; clear * - hb1; split_ifs <;> omega
    rw [heq, hsum_range 1 (a4 + 1) le_rfl (by omega) (by clear * - ha4_lt; omega),
      hsum_range 1 (a4 + b₁ + c3') le_rfl (by clear * - ha4_pos hb1; omega) (by clear * - hcn_tot; omega)]
    clear * - hsr'_eq ha4_pos hb1; omega
  have hebtot : 0 + eb_int.sum = c₁ := by
    simp only [zero_add, eb_int, List.sum_ofFn]
    have heq : ∑ i : Fin (M' - 1), (((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) -
        min ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2)) =
        ∑ i : Fin (M' - 1), if a4 + b₁ + c3' ≤ i.val + 1 ∧ i.val + 1 < a4 + a3' then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun i _ => by have hs := (hslot_val i.val i.isLt).2.1; dsimp only [eb_int] at hs; simp only [List.getElem_ofFn] at hs; exact hs)
    rw [heq, hsum_range (a4 + b₁ + c3') (a4 + a3') (by clear * - ha4_pos; omega) (by clear * - ha3'_eq; omega) hbn_tot]
    clear * - ha3'_eq; omega
  have hectot : 1 + ec_int.sum = b₁ := by
    simp only [ec_int, List.sum_ofFn]
    have heq : ∑ i : Fin (M' - 1), (((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2) -
        min ((b_sw[i.val + 1]'(by clear * - i hbswl; omega)).deg - 2) ((cn[i.val + 1]'(by clear * - i hcnl; omega)).deg - 2)) =
        ∑ i : Fin (M' - 1), if a4 + 1 ≤ i.val + 1 ∧ i.val + 1 < a4 + b₁ then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun i _ => by
        have hs := (hslot_val i.val i.isLt).2.2; dsimp only [ec_int] at hs; simp only [List.getElem_ofFn] at hs
        rw [hs]; clear * - ; split_ifs <;> omega)
    rw [heq, hsum_range (a4 + 1) (a4 + b₁) (by omega) (by clear * - hb1; omega) (by clear * - hcn_tot; omega)]
    clear * - hb1; omega
  have hbd_b : ∀ it ∈ b_sw, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    have := hbn_att_p.2.1 it (hbsw_sub it hit) op hop; clear * - this hDm3; omega
  have hbd_c : ∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    rcases (show it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2 by have := hcn_r it hit; clear * - this; omega) with hd4 | hd3 | hd2
    · rcases hcn4_att it hit hd4 op hop with ⟨x, rfl⟩; simp only [s5OpDF, s5OpsDF]; clear * - hDm3; omega
    · rcases hcn3_inv it hit hd3 with hatt | ⟨op0, rest, hops, h2, hub, hratt, _⟩
      · rcases hatt op hop with ⟨x, rfl⟩; simp only [s5OpDF, s5OpsDF]; clear * - hDm3; omega
      · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hmem
        · dsimp only [Dm]; clear * - h2 hub; omega
        · rcases hratt op hmem with ⟨x, rfl⟩; simp only [s5OpDF, s5OpsDF]; clear * - hDm3; omega
    · rcases hcn2_att it hit hd2 op hop with ⟨x, rfl⟩; simp only [s5OpDF, s5OpsDF]; clear * - hDm3; omega
  have hcn0_u1 : (cn[0]'(by clear * - hM'5 hcnl; omega)).u1 = (cn[0]'(by clear * - hM'5 hcnl; omega)).dF :=
    (s5Item_u1_only_O0 _ (fun q hq => by rcases hcn4_att _ (List.getElem_mem _) hcn0_4 q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])).2
  have hbsw_u1_eq : ∀ it ∈ b_sw, it.u1 = it.dF := fun it hit =>
    (s5Item_u1_only_O0 it (hbn_att_p.2.1 it (hbsw_sub it hit))).2
  have hcn2_u1_eq : ∀ it ∈ cn, it.deg = 2 → it.u1 = it.dF := fun it hit hd2 =>
    (s5Item_u1_only_O0 it (fun q hq => by rcases hcn2_att it hit hd2 q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])).2
  have hBf_b0 : Bf ≤ (b_sw[0]'(by clear * - hM'5 hbswl; omega)).dF := by
    rw [hbsw_0]; exact hBf_lb _ (List.getElem_mem _) (by rw [← hbsw_0]; exact hbsw0_deg)
  have hCf_c0 : Cf ≤ (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + 1 := by
    by_cases h0 : Cf = 0; rw [h0]; omega; exact hCf_top (by clear * - h0; omega)
  have hW0u0 : Dm - 2 ≤ (0 + 1) + (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
    rw [List.filter_append, List.length_append]
    change Dm - 2 ≤ (0 + 1) + ((b_sw[0]'(by clear * - hM'5 hbswl; omega)).u1 + (cn[0]'(by clear * - hM'5 hcnl; omega)).u1)
    rw [hbsw_u1_eq _ (List.getElem_mem _), hcn0_u1]; dsimp only [Dm]; clear * - hBf_b0 hCf_c0; omega
  have hCap0_ge : Dm + max (Dm - 2)
      (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
      (0 + 1) +
      (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
      ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) =>
        (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
        (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum := by
    have htot_eq : (0 + 1) + (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) =>
          (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
          (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum =
        b₁ + c₁ + s5ItemsDF bn + s5ItemsU1 cn := by
      have hLsum : ∀ (L : List ℕ) (hL : L.length = M' - 1), L.sum = ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => L[u.val]'(by clear * - u hL; omega))).sum := by
        intro L hL; rw [← List.ofFn_eq_map]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
      have hsp_b : (b_sw[0]'(by clear * - hM'5 hbswl; omega)).u1 +
          ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).u1)).sum = s5ItemsDF bn := by
        rw [← hms_df, hbsw_u1_eq _ (List.getElem_mem _)]
        have hm : (List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).u1) =
            (List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).dF) :=
          List.map_congr_left (fun u _ => hbsw_u1_eq _ (List.getElem_mem _))
        rw [hm]; exact (s5_list_sum_head_tail S5Item.dF (by clear * - hM'5; omega) b_sw hbswl).symm
      have hsp_c : (cn[0]'(by clear * - hM'5 hcnl; omega)).u1 +
          ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (cn[u.val + 1]'(by clear * - u hcnl; omega)).u1)).sum = s5ItemsU1 cn :=
        (s5_list_sum_head_tail s5ItemU1 (by clear * - hM'5; omega) cn hcnl).symm
      have hmp : ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) =>
          (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
          (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum =
          eb_int.sum + ec_int.sum +
          ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).u1)).sum +
          ((List.finRange (M' - 1)).map (fun u : Fin (M' - 1) => (cn[u.val + 1]'(by clear * - u hcnl; omega)).u1)).sum := by
        rw [hLsum eb_int hebl, hLsum ec_int hecl,
          ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
          List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append, S5Item.u1, s5ItemU1]; clear * - ; omega)
      rw [List.filter_append, List.length_append, hmp]; change (0 + 1) + ((b_sw[0]'(by clear * - hM'5 hbswl; omega)).u1 + (cn[0]'(by clear * - hM'5 hcnl; omega)).u1) + _ = _
      clear * - hsp_b hsp_c hebtot hectot; omega
    rw [htot_eq, List.filter_append, List.length_append]
    change Dm + max (Dm - 2) ((b_sw[0]'(by clear * - hM'5 hbswl; omega)).u1 + (cn[0]'(by clear * - hM'5 hcnl; omega)).u1) ≤ _
    rw [hbsw_u1_eq _ (List.getElem_mem _), hbsw_0]
    have hB_pair : (bn[a4]'(by clear * - ha4_lt hbnl; omega)).dF + Bf ≤ s5ItemsDF bn := by
      have hof : s5ItemsDF bn = ∑ j : Fin M', (bn[j.val]'(by clear * - j hbnl; omega)).dF := by
        dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl]); intro j hj _; simp
      rw [hof]
      have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (bn[j.val]'(by clear * - j hbnl; omega)).dF)
        (Finset.subset_univ ({⟨a4, ha4_lt⟩, ⟨a4 + 1, by clear * - hbn_tot ha3'_eq hc3'_pos hb1 hc1; omega⟩} : Finset (Fin M')))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hsub
      have h2 := hBf_lb _ (List.getElem_mem (n := a4 + 1) (by clear * - hbn_tot ha3'_eq hc3'_pos hb1 hc1 hbnl; omega))
        (hbn_3 (a4 + 1) (by clear * - hbn_tot ha3'_eq hc3'_pos hb1 hc1 hbnl; omega) (by rw [hbn4e]; omega) (by rw [hbn4e, hbn3e, ha3'_eq]; clear * - hc3'_pos hb1 hc1; omega))
      dsimp only at hsub; clear * - hsub h2; omega
    have h2B : 2 * Bf ≤ s5ItemsDF bn := by
      have h1 := hBf_lb _ (List.getElem_mem (n := a4) (by clear * - ha4_lt hbnl; omega))
        (hbn_3 a4 (by clear * - ha4_lt hbnl; omega) (by rw [hbn4e]) (by rw [hbn4e, hbn3e, ha3'_eq]; clear * - hc3'_pos hb1 hc1; omega))
      clear * - hB_pair h1; omega
    have hC_pair : (cn[0]'(by clear * - hM'5 hcnl; omega)).u1 + Cf ≤ s5ItemsU1 cn := by
      have hof : s5ItemsU1 cn = ∑ j : Fin M', (cn[j.val]'(by clear * - j hcnl; omega)).u1 := by
        dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro j hj _; simp
      rw [hof]
      have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cn[j.val]'(by clear * - j hcnl; omega)).u1)
        (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨M' - 1, by clear * - hM'5; omega⟩} : Finset (Fin M')))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM'5; omega)] at hsub
      have hd2 : (cn[M' - 1]'(by clear * - hM'5 hcnl; omega)).deg = 2 :=
        hcn_2 (M' - 1) (by clear * - hM'5 hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - hcn_tot hc2'_ge2; omega)
      have h2 := hCf_lb _ (List.getElem_mem _) hd2; rw [← hcn2_u1_eq _ (List.getElem_mem _) hd2] at h2
      dsimp only at hsub; clear * - hsub h2; omega
    have h2C : 2 * Cf ≤ s5ItemsU1 cn := by
      have hof : s5ItemsU1 cn = ∑ j : Fin M', (cn[j.val]'(by clear * - j hcnl; omega)).u1 := by
        dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro j hj _; simp
      rw [hof]
      have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cn[j.val]'(by clear * - j hcnl; omega)).u1)
        (Finset.subset_univ ({⟨M' - 2, by clear * - hM'5; omega⟩, ⟨M' - 1, by clear * - hM'5; omega⟩} : Finset (Fin M')))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM'5; omega)] at hsub
      have hd1 : (cn[M' - 2]'(by clear * - hM'5 hcnl; omega)).deg = 2 :=
        hcn_2 (M' - 2) (by clear * - hM'5 hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - hcn_tot hc2'_ge2; omega)
      have hd2 : (cn[M' - 1]'(by clear * - hM'5 hcnl; omega)).deg = 2 :=
        hcn_2 (M' - 1) (by clear * - hM'5 hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - hcn_tot hc2'_ge2; omega)
      have h1 := hCf_lb _ (List.getElem_mem _) hd1; rw [← hcn2_u1_eq _ (List.getElem_mem _) hd1] at h1
      have h2 := hCf_lb _ (List.getElem_mem _) hd2; rw [← hcn2_u1_eq _ (List.getElem_mem _) hd2] at h2
      dsimp only at hsub; clear * - hsub h1 h2; omega
    dsimp only [Dm]; clear * - hB_pair h2B hC_pair h2C hb1 hc1; omega
  have hO_ub : ∀ u : Fin (M' - 1),
      let ops0 := ((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      let u0_raw := (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length
      let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
      let opsu := ((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
      (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨ ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2) := by
    intro u ops0 u0_raw O0_eff opsu; left
    have hb0_gt : (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum = 0 := by
      have hflt : (b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
        List.filter_eq_nil_iff.mpr (fun q hq => by have := hbn_att_p.2.1 _ (hbsw_sub _ (List.getElem_mem _)) q hq; simp [this])
      simp [hflt]
    have hc_le : (((cn[u.val + 1]'(by clear * - u hcnl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum ≤ Dm := by
      rcases (show (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 4 ∨ (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 3 ∨ (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 2
        by have := hcn_r (cn[u.val + 1]'(by clear * - u hcnl; omega)) (List.getElem_mem _); clear * - this; omega) with hd4 | hd3 | hd2
      · have hflt : (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
          List.filter_eq_nil_iff.mpr (fun q hq => by rcases hcn4_att _ (List.getElem_mem _) hd4 q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])
        simp [hflt]
      · rcases hcn3_inv _ (List.getElem_mem _) hd3 with hatt | ⟨op0, rest, hops, h2, hub, hratt, _⟩
        · have hflt : (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
            List.filter_eq_nil_iff.mpr (fun q hq => by rcases hatt q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])
          simp [hflt]
        · have hflt_r : rest.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
            List.filter_eq_nil_iff.mpr (fun q hq => by rcases hratt q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])
          rw [hops, List.filter_cons, if_pos (by simp [h2]), hflt_r]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          exact hub
      · have hflt : (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
          List.filter_eq_nil_iff.mpr (fun q hq => by rcases hcn2_att _ (List.getElem_mem _) hd2 q hq with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF])
        simp [hflt]
    dsimp only [opsu, O0_eff]; rw [List.filter_append, List.map_append, List.sum_append, hb0_gt, zero_add]
    clear * - hc_le; omega
  have hcost_leB := s5_F3A_EQ4_ordered_dmge3_cost hM'5 hp2 hpq hq3 hqt hMt1 hb1 hc1 hc3'_pos hc2'_ge2 hsr'3
    bn cn b_sw hbnl hcnl hbswl hbnlex hcnlex hbn_r hcn_r hbn4e hbn3e hcn4e hcn3e hbn_tot hcn_tot ha3'_eq ha4_lt
    hcn4_att hcn2_att hcn3_inv hBf_lb hCf_lb hcn_d2t hsum_fn hubbn hubcn hcn_df_gt hbsw_sub hms_df hbsw_0 hbsw_other
    hbsw0_deg hcn0_4 eb_int ec_int hebl hecl (fun i hi => (hslot_val i hi).2.1) (fun i hi => (hslot_val i hi).2.2)
  have h2wu_if_tight : (0 + 1) + (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
      max (Dm - 2) (((b_sw[0]'(by clear * - hM'5 hbswl; omega)).ops ++ (cn[0]'(by clear * - hM'5 hcnl; omega)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
      2 ≤ ((List.finRange (M' - 1)).filter (fun u : Fin (M' - 1) =>
        decide (1 ≤ (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
          (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length))).length := by
    intro htight
    rw [List.filter_append, List.length_append] at htight
    change (0 + 1) + ((b_sw[0]'(by clear * - hM'5 hbswl; omega)).u1 + (cn[0]'(by clear * - hM'5 hcnl; omega)).u1) ≤
      max (Dm - 2) ((b_sw[0]'(by clear * - hM'5 hbswl; omega)).u1 + (cn[0]'(by clear * - hM'5 hcnl; omega)).u1) at htight
    rw [hbsw_u1_eq _ (List.getElem_mem _), hcn0_u1] at htight
    have hCf_pos : 1 ≤ Cf := by dsimp only [Dm] at htight; clear * - htight hBf_b0; omega
    let u1 : Fin (M' - 1) := ⟨M' - 3, by clear * - hM'5; omega⟩
    let u2 : Fin (M' - 1) := ⟨M' - 2, by clear * - hM'5; omega⟩
    have hne : u1 ≠ u2 := by intro h; have := congrArg Fin.val h; dsimp only [u1, u2] at this; clear * - this hM'5; omega
    have hge1 : ∀ u : Fin (M' - 1), u = u1 ∨ u = u2 →
        1 ≤ (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
          (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length := fun u hu => by
      rw [List.filter_append, List.length_append]
      have hd2 : (cn[u.val + 1]'(by clear * - u hcnl; omega)).deg = 2 := by
        rcases hu with rfl | rfl <;>
          exact hcn_2 _ (by clear * - hM'5 hcnl; omega) (by rw [hcn4e, hcn3e]; dsimp only [u1, u2]; clear * - hcn_tot hc2'_ge2 hM'5; omega)
      have hcf := hCf_lb _ (List.getElem_mem _) hd2
      rw [← hcn2_u1_eq _ (List.getElem_mem _) hd2] at hcf
      change 1 ≤ _ + ((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).u1 + (cn[u.val + 1]'(by clear * - u hcnl; omega)).u1)
      clear * - hcf hCf_pos; omega
    let pred : Fin (M' - 1) → Bool := fun u =>
      decide (1 ≤ (eb_int[u.val]'(by clear * - u hebl; omega) + ec_int[u.val]'(by clear * - u hecl; omega)) +
        (((b_sw[u.val + 1]'(by clear * - u hbswl; omega)).ops ++ (cn[u.val + 1]'(by clear * - u hcnl; omega)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)
    have hnd : ((List.finRange (M' - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub : ({u1, u2} : Finset (Fin (M' - 1))) ⊆ ((List.finRange (M' - 1)).filter pred).toFinset := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred, decide_eq_true_eq]
      exact hge1 x hx
    have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
  let j0 : Fin (M' - 1) := ⟨0, by clear * - hM'5; omega⟩
  rcases s5_originA1_F3_box_core (d := d) (by clear * - hM'5; omega) hp2 hpq hq3 hqt (by clear * - hMt1; omega)
      (by clear * - hMpq; omega) hDm3 b_sw cn hbswl hcnl
      (fun it hit => hbn_all it (hbsw_sub it hit)) hcn_all hbd_b hbd_c
      j0 j0 d_int eb_int ec_int hdil hebl hecl hdtot
      (by clear * - hbsw0_deg; omega) (by clear * - hcn0_4; omega)
      (fun i hi => by
        simp only [d_int, eb_int, ec_int, List.getElem_ofFn, ite_self]
        have hb2 := (hbn_all _ (hbsw_sub _ (List.getElem_mem (n := i + 1) (by clear * - hi hbswl; omega)))).1
        have hc2 := (hcn_all _ (List.getElem_mem (n := i + 1) (by clear * - hi hcnl; omega))).1
        clear * - hb2 hc2; omega)
      hebtot hectot (fun h => by omega) (by rw [hms_df]; exact hsum_fn)
      hW0u0 hCap0_ge hO_ub hcost_leB h2wu_if_tight (by rw [hms_ds]; exact hdn) with
    ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hms_ds], by rw [hy, hms_w, hms_be], by rw [hz, hms_ce], hxyz, htr⟩


private lemma s5_F3A_EQ4_ordered {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg = 4)
    (hcf0 : (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg = 4)
    (hbf_last : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg = 2)
    (_hcf_last : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg = 2)
    (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).dF + 1)
    (hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).dF + 1)
    (hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []))
    (ha4_le : (bf.filter (fun z => decide (z.deg = 4))).length ≤ (cf.filter (fun z => decide (z.deg = 4))).length)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hbr : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨(hbf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => clear * - hbf0; omega | succ m =>
      have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hi; clear * - this hbf0; omega
  have hcr : ∀ it ∈ cf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨(hcf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => clear * - hcf0; omega | succ m =>
      have := list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (by omega) hi; clear * - this hcf0; omega
  let a4 := (bf.filter (fun z => decide (z.deg = 4))).length
  let a3 := (bf.filter (fun z => decide (z.deg = 3))).length
  let a2 := (bf.filter (fun z => decide (z.deg = 2))).length
  let c4 := (cf.filter (fun z => decide (z.deg = 4))).length
  let c3 := (cf.filter (fun z => decide (z.deg = 3))).length
  let c2 := (cf.filter (fun z => decide (z.deg = 2))).length
  rcases s5_list_432_counts hbpw hbr with ⟨hb_tot, hb_s2, hb_4, hb_3, hb_2⟩
  rcases s5_list_432_counts hcpw hcr with ⟨hc_tot, hc_s2, hc_4, hc_3, hc_2⟩
  change a4 + a3 + a2 = bf.length at hb_tot; change (bf.map (fun z => z.deg - 2)).sum = 2 * a4 + a3 at hb_s2
  change c4 + c3 + c2 = cf.length at hc_tot; change (cf.map (fun z => z.deg - 2)).sum = 2 * c4 + c3 at hc_s2
  rw [hbfl] at hb_tot; rw [hcfl] at hc_tot
  have hsb : 2 * a4 + a3 = 1 + sr + c₁ := by
    have := list_sum_sub2_items bf (fun z hz => (hbr z hz).1); clear * - this hb_s2 hs1 hbfl; omega
  have hsc : 2 * c4 + c3 = 1 + sr + b₁ := by
    have := list_sum_sub2_items cf (fun z hz => (hcr z hz).1); clear * - this hc_s2 hs1 hs2 hcfl; omega
  have ha4_pos : 1 ≤ a4 := by
    have hm : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bf.filter (fun z => decide (z.deg = 4)) :=
      List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hbf0]⟩
    exact List.length_pos_of_mem hm
  have ha2_pos : 1 ≤ a2 := by
    have hm : bf[M - 1]'(by clear * - hM4 hbfl; omega) ∈ bf.filter (fun z => decide (z.deg = 2)) :=
      List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hbf_last]⟩
    exact List.length_pos_of_mem hm
  have hdcap_eq : s5DcapAll bf cf + 1 = a4 + min (a4 + a3) (c4 + c3) := by
    rw [s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl (by clear * - hbf0; omega) (by clear * - hcf0; omega)]
    have hof : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
    rw [hof]
    have hpt : ∀ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) =
        (if i.val < a4 then (1 : ℕ) else 0) + (if i.val < min (a4 + a3) (c4 + c3) then 1 else 0) := fun i => by
      by_cases h1 : i.val < a4
      · have hbi := hb_4 i.val (by clear * - i hbfl; omega) h1
        have hci := hc_4 i.val (by clear * - i hcfl; omega) (by clear * - h1 ha4_le; omega)
        rw [if_pos h1, if_pos (by clear * - h1 ha4_le; omega)]; clear * - hbi hci; omega
      · rw [if_neg h1]; by_cases h2 : i.val < min (a4 + a3) (c4 + c3)
        · rw [if_pos h2]
          have hbi := hb_3 i.val (by clear * - i hbfl; omega) (by clear * - h1; omega) (by clear * - h2; omega)
          have hci_ge : 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg := by
            by_cases h3 : i.val < c4
            · have := hc_4 i.val (by clear * - i hcfl; omega) h3; clear * - this; omega
            · have := hc_3 i.val (by clear * - i hcfl; omega) (by clear * - h3; omega) (by clear * - h2; omega); clear * - this; omega
          clear * - hbi hci_ge; omega
        · rw [if_neg h2]
          by_cases hb3 : a4 + a3 ≤ i.val
          · have hbi := hb_2 i.val (by clear * - i hbfl; omega) hb3; clear * - hbi; omega
          · have hc2i : c4 + c3 ≤ i.val := by clear * - h2 hb3; omega
            have hci := hc_2 i.val (by clear * - i hcfl; omega) hc2i; clear * - hci; omega
    simp_rw [hpt, Finset.sum_add_distrib]
    have hind : ∀ K, K ≤ M → (∑ i : Fin M, if i.val < K then (1 : ℕ) else 0) = K := fun K hKM => by
      rw [Finset.sum_boole, Nat.cast_id]
      have hcard : (Finset.univ.filter (fun i : Fin M => i.val < K)).card = (Finset.range K).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by simp at hi ⊢; exact hi)
          (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by simp at hn; clear * - hn hKM; omega⟩, by simp at hn ⊢; exact hn, rfl⟩)
      rw [hcard, Finset.card_range]
    rw [hind a4 (by clear * - hb_tot; omega), hind (min (a4 + a3) (c4 + c3)) (by clear * - hb_tot; omega)]
  have hc_lt_a : c4 + c3 < a4 + a3 := by clear * - hdcap_eq hsb hover hc1; omega
  let need := c4 - a4 - b₁
  have hneed_pos : 1 ≤ need := by dsimp only [need]; clear * - hdcap_eq hc_lt_a hsc hover; omega
  have hc4_rel : a4 + b₁ + need = c4 := by dsimp only [need]; clear * - hdcap_eq hc_lt_a hsc hover; omega
  have hsr_rel : a4 + c4 + c3 + need = 1 + sr := by clear * - hc4_rel hsc; omega
  have ha3_lb : need + 3 ≤ a3 := by clear * - hsb hsr_rel hc4_rel hneed_pos hb1 hc1; omega
  have hc2_lb : need + 2 ≤ c2 := by clear * - hb_tot hc_tot hsb hsr_rel hc4_rel ha2_pos hc1; omega
  have hsr_lb : need ≤ sr := by clear * - hsr_rel ha4_pos hc4_rel hb1; omega
  have hb_att_p := s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
  have hub_b_df : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [← hb_att_p.2.2.2.2]; exact hub_b
  rcases s5_F3A_EQ4_loop need bf cf hM4 hb1 hc1 ha4_pos ha2_pos hbfl hcfl hbflex hcflex hbf_all hcf_all
      hbr hcr rfl rfl rfl rfl rfl rfl hc4_rel ha3_lb hc2_lb hsr_lb hbf_att
      (fun it hit _ => hcf_att it hit) (fun it hit _ => hcf_att it hit)
      (fun it hit _ => Or.inl (hcf_att it hit)) (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
      (fun h => by clear * - h; omega) hbf_d2t hcf_d2t hone2f hs1 hs2 hsrc hsrb hub_b_df hub_c with
    ⟨bn, cn, Bf, Cf, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn_r, hcn_r,
     hbn4e, hbn3e, hbn2e, hcn4e, hcn3e, hcn2e, hbn_att, hcn4_att, hcn2_att, hcn3_inv,
     hBf_lb, hCf_lb, hCf_top, hbn_d2t, hcn_d2t, hone2n, hs1n, hs2n, hwmn, hcmn, hdsn, hdf_n,
     hsrcn, hsrbn, hubbn, hubcn, hcn_df_lb, hcn_u1_le⟩
  set M' := M - need
  set sr' := sr - need
  have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn := hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; clear * - h; omega)
  rcases s5_list_432_counts hbn_pw hbn_r with ⟨hbn_tot, hbn_s2, hbn_4, hbn_3, hbn_2⟩
  rcases s5_list_432_counts hcn_pw hcn_r with ⟨hcn_tot, hcn_s2, hcn_4, hcn_3, hcn_2⟩
  rw [hbn4e, hbn3e, hbn2e, hbnl] at hbn_tot
  rw [hcn4e, hcn3e, hcn2e, hcnl] at hcn_tot
  have ha3'_eq : a3 - need = need + b₁ + c3 + c₁ := by clear * - hsb hsr_rel hc4_rel; omega
  have hc2'_eq : c2 - need = c₁ + a2 := by clear * - hb_tot hc_tot ha3'_eq hc4_rel; omega
  have hM'5 : 5 ≤ M' := by clear * - hbn_tot ha4_pos ha3'_eq hneed_pos hb1 hc1 ha2_pos; omega
  have hsr'3 : 3 ≤ sr' := by clear * - hsr_rel hc4_rel ha4_pos hneed_pos hb1; omega
  have hbn0_4 : (bn[0]'(by clear * - hM'5 hbnl; omega)).deg = 4 :=
    hbn_4 0 (by clear * - hM'5 hbnl; omega) (by rw [hbn4e]; clear * - ha4_pos; omega)
  have hcn0_4 : (cn[0]'(by clear * - hM'5 hcnl; omega)).deg = 4 :=
    hcn_4 0 (by clear * - hM'5 hcnl; omega) (by rw [hcn4e]; clear * - ha4_pos hb1; omega)
  have hsum_fn : p + q + t = (2 * M' + 1) + s5ItemsDF bn + s5ItemsDF cn + b₁ + c₁ := by
    clear * - hsum_f hdf_n; omega
  have hdn : d = p + q + t + sr' + s5ItemsDS bn + s5ItemsDS cn := by clear * - hd hdsn; omega
  have hbn_att_p := s5_items_att_u1_eq_dF bn (fun it hit op hop => Or.inl (hbn_att it hit op hop))
  have hdcap_n : s5DcapAll bn cn = sr' := by
    have h1 := s5DcapAll_add_one_eq bn cn (by clear * - hM'5; omega) hbnl hcnl (by clear * - hbn0_4; omega) (by clear * - hcn0_4; omega)
    have hof : (((bn.map (fun it => it.deg - 2)).zip (cn.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin M', min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
    rw [hof] at h1
    have hpt : ∀ i : Fin M', min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2) =
        (if i.val < a4 then (1 : ℕ) else 0) + (if i.val < a4 + b₁ + (c3 + need) then 1 else 0) := fun i => by
      by_cases hlt1 : i.val < a4
      · have hbi := hbn_4 i.val (by clear * - i hbnl; omega) (by rw [hbn4e]; exact hlt1)
        have hci := hcn_4 i.val (by clear * - i hcnl; omega) (by rw [hcn4e]; clear * - hlt1; omega)
        rw [if_pos hlt1, if_pos (by clear * - hlt1; omega)]; clear * - hbi hci; omega
      · rw [if_neg hlt1]; by_cases hlt2 : i.val < a4 + b₁ + (c3 + need)
        · rw [if_pos hlt2]
          have hbi := hbn_3 i.val (by clear * - i hbnl; omega) (by rw [hbn4e]; clear * - hlt1; omega)
            (by rw [hbn4e, hbn3e, ha3'_eq]; clear * - hlt2; omega)
          have hci_ge : 3 ≤ (cn[i.val]'(by clear * - i hcnl; omega)).deg := by
            by_cases hlt3 : i.val < a4 + b₁
            · have := hcn_4 i.val (by clear * - i hcnl; omega) (by rw [hcn4e]; exact hlt3); clear * - this; omega
            · have := hcn_3 i.val (by clear * - i hcnl; omega) (by rw [hcn4e]; clear * - hlt3; omega) (by rw [hcn4e, hcn3e]; exact hlt2); clear * - this; omega
          clear * - hbi hci_ge; omega
        · rw [if_neg hlt2]
          have hci := hcn_2 i.val (by clear * - i hcnl; omega) (by rw [hcn4e, hcn3e]; clear * - hlt2; omega)
          clear * - hci; omega
    simp_rw [hpt, Finset.sum_add_distrib] at h1
    have hind : ∀ K, K ≤ M' → (∑ i : Fin M', if i.val < K then (1 : ℕ) else 0) = K := fun K hKM => by
      rw [Finset.sum_boole, Nat.cast_id]
      have hcard : (Finset.univ.filter (fun i : Fin M' => i.val < K)).card = (Finset.range K).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by simp at hi ⊢; exact hi)
          (fun _ _ _ _ h => Fin.ext h) (fun n hn => ⟨⟨n, by simp at hn; clear * - hn hKM; omega⟩, by simp at hn ⊢; exact hn, rfl⟩)
      rw [hcard, Finset.card_range]
    rw [hind a4 (by clear * - hbn_tot; omega), hind (a4 + b₁ + (c3 + need)) (by clear * - hcn_tot; omega)] at h1
    clear * - h1 hsr_rel hc4_rel; omega
  by_cases hBC0 : Bf + Cf = 0
  · have h2_c : ∀ it ∈ cn, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
      rcases (show it.deg = 4 ∨ it.deg = 3 ∨ it.deg = 2 by have := hcn_r it hit; clear * - this; omega) with hd4 | hd3 | hd2
      · rcases hcn4_att it hit hd4 op hop with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF]
      · rcases hcn3_inv it hit hd3 with hatt | ⟨op0, rest, hops, _, hub, hratt, _⟩
        · rcases hatt op hop with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF]
        · rw [hops] at hop; rcases List.mem_cons.mp hop with rfl | hmem
          · clear * - hub hBC0; omega
          · rcases hratt op hmem with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF]
      · rcases hcn2_att it hit hd2 op hop with ⟨x, rfl⟩; simp [s5OpDF, s5OpsDF]
    have hdeg2_side : ((∀ i (hi : i < M'), (bn[i]'(by clear * - hi hbnl; omega)).deg = 2 →
          2 * (bn[i]'(by clear * - hi hbnl; omega)).dF ≤ s5ItemsDF bn + 2) ∧ (∀ it ∈ cn, it.deg = 2 → it.dF = 0)) ∨
        ((∀ i (hi : i < M'), (cn[i]'(by clear * - hi hcnl; omega)).deg = 2 →
          2 * (cn[i]'(by clear * - hi hcnl; omega)).dF ≤ s5ItemsDF cn + 2) ∧ (∀ it ∈ bn, it.deg = 2 → it.dF = 0)) := by
      rcases hone2n with hb2z | hc2z
      · right; refine ⟨fun i hi hd2 => ?_, fun it hit h2 => by simp [S5Item.dF, hb2z it hit h2, s5OpsDF]⟩
        by_cases hnil : (cn[i]'(by clear * - hi hcnl; omega)).ops = []
        · simp [S5Item.dF, hnil, s5OpsDF]
        · have hle := hcn_d2t _ (List.getElem_mem _) hd2 hnil
          have hi_pos : 0 < i := by
            by_contra h0
            have : i = 0 := by clear * - h0; omega
            subst this; clear * - hd2 hcn0_4; omega
          have hsum0i : (cn[0]'(by clear * - hM'5 hcnl; omega)).dF + (cn[i]'(by clear * - hi hcnl; omega)).dF ≤ s5ItemsDF cn := by
            have hof : s5ItemsDF cn = ∑ j : Fin M', (cn[j.val]'(by clear * - j hcnl; omega)).dF := by
              dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcnl]); intro j hj _; simp
            rw [hof]
            have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cn[j.val]'(by clear * - j hcnl; omega)).dF)
              (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨i, hi⟩} : Finset (Fin M')))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hi_pos; omega)] at hsub; exact hsub
          clear * - hle hsum0i; omega
      · left; refine ⟨fun i hi hd2 => ?_, fun it hit h2 => by simp [S5Item.dF, hc2z it hit h2, s5OpsDF]⟩
        by_cases hnil : (bn[i]'(by clear * - hi hbnl; omega)).ops = []
        · simp [S5Item.dF, hnil, s5OpsDF]
        · have hle := hbn_d2t _ (List.getElem_mem _) hd2 hnil
          have hi_pos : 0 < i := by
            by_contra h0
            have : i = 0 := by clear * - h0; omega
            subst this; clear * - hd2 hbn0_4; omega
          have hsum0i : (bn[0]'(by clear * - hM'5 hbnl; omega)).dF + (bn[i]'(by clear * - hi hbnl; omega)).dF ≤ s5ItemsDF bn := by
            have hof : s5ItemsDF bn = ∑ j : Fin M', (bn[j.val]'(by clear * - j hbnl; omega)).dF := by
              dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl]); intro j hj _; simp
            rw [hof]
            have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (bn[j.val]'(by clear * - j hbnl; omega)).dF)
              (Finset.subset_univ ({⟨0, by clear * - hM'5; omega⟩, ⟨i, hi⟩} : Finset (Fin M')))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hi_pos; omega)] at hsub; exact hsub
          clear * - hle hsum0i; omega
    rcases s5_F3A_terminal_Dm2 (by clear * - hM'5; omega) hp2 hpq hq3 hqt
        hb1 hc1 bn cn hbnl hcnl hbnlex hcnlex hbn_all (by clear * - hbn0_4; omega)
        hcn_all (by clear * - hcn0_4; omega)
        (fun it hit q hq => by have := hbn_att_p.2.1 it hit q hq; clear * - this; omega) h2_c
        hs1n hs2n hsum_fn hsrcn hsrbn hdeg2_side
        (fun h0 _ => by exfalso; clear * - h0 hcn_df_lb hneed_pos; omega)
        (fun ⟨h3, _, _, _, _⟩ => by have := h3 _ (List.getElem_mem (n := 0) (by clear * - hM'5 hbnl; omega)); clear * - this hbn0_4; omega)
        (Or.inl (le_of_eq hdcap_n.symm)) hdn with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hdsn], by rw [hy, hwmn], by rw [hz, hcmn], hxyz, htr⟩
  · have hc_att_p := s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
    have hcn_df_gt : s5ItemsU1 cn < s5ItemsDF cn := by
      have hu_eq : s5ItemsU1 cn ≤ s5ItemsDF cf := by rw [← hc_att_p.2.2.2.2]; exact hcn_u1_le
      clear * - hu_eq hcn_df_lb hneed_pos; omega
    by_cases hlow : M' + 1 ≤ t ∧ M' ≤ p + q - 2
    swap
    · rcases s5_originA_hi_regime_close (d := d) (by clear * - hM'5; omega) hp2 hpq hq3 hqt hlow hb1 hc1
          bn cn hbnl hcnl hbnlex hcnlex hbn_all (by clear * - hbn0_4; omega) hcn_all (by clear * - hcn0_4; omega)
          (fun h0 _ => by exfalso; clear * - h0 hcn_df_lb hneed_pos; omega)
          hs1n hs2n hsum_fn hsrcn hsrbn (Or.inl (le_of_eq hdcap_n.symm)) hdn with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hdsn], by rw [hy, hwmn], by rw [hz, hcmn], hxyz, htr⟩
    rcases hlow with ⟨hMt1', hMpq'⟩
    rcases s5_F3A_EQ4_ordered_dmge3 (c2' := c2 - need) hM'5 hp2 hpq hq3 hqt hMt1'
        hMpq' hb1 hc1 ha4_pos (by clear * - hneed_pos; omega)
        (by clear * - hc2'_eq hc1 ha2_pos; omega) hsr'3 hBC0 bn cn hbnl hcnl hbnlex hcnlex
        hbn_all hcn_all hbn_r hcn_r hbn4e hbn3e hcn4e hcn3e (by clear * - hbn_tot; omega)
        (by clear * - hcn_tot; omega) (by clear * - ha3'_eq; omega) (by dsimp only [sr']; clear * - hsr_rel hc4_rel hsr_lb; omega)
        hbn_att hcn4_att hcn2_att hcn3_inv hBf_lb hCf_lb hCf_top hcn_d2t
        hsum_fn hubbn hubcn hcn_df_gt hdn with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hdsn], by rw [hy, hwmn], by rw [hz, hcmn], hxyz, htr⟩


private lemma s5_F3A_EQ4_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg = 4)
    (hcf0 : (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg = 4)
    (hbf_last : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg = 2)
    (hcf_last : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg = 2)
    (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).dF + 1)
    (hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → z.dF ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).dF + 1)
    (hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases ha4 : (bf.filter (fun z => decide (z.deg = 4))).length ≤ (cf.filter (fun z => decide (z.deg = 4))).length
  · exact s5_F3A_EQ4_ordered hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_last hcf_last hbf_att hcf_att hbf_d2t hcf_d2t
      hone2f ha4 hs1 hs2 hsum_f hsrc hsrb hub_b hub_c hover hd
  · have hb_sym := (s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))).1
    have hc_sym := (s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))).1
    rcases s5ItemsFlip_agg bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, _, _, _, _⟩
    rcases s5ItemsFlip_agg cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, _, _, _⟩
    apply s5_F3A_flip_sol bf cf hb_sym hc_sym
    have hflt_map : ∀ (L : List S5Item), ((L.map s5ItemFlip).filter (fun z => decide (z.deg = 4))).length =
        (L.filter (fun z => decide (z.deg = 4))).length := fun L => by
      induction L with | nil => simp | cons a tl ih =>
        by_cases h : a.deg = 4 <;> simp [s5ItemFlip, h, ih]
    have hdcap_fl : s5DcapAll (cf.map s5ItemFlip) (bf.map s5ItemFlip) = s5DcapAll bf cf := by
      have h1 := s5DcapAll_add_one_eq (M := M) (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by clear * - hM4; omega)
        (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl]) (by simp [s5ItemFlip, hcf0]) (by simp [s5ItemFlip, hbf0])
      have h2 := s5DcapAll_add_one_eq (M := M) cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hcf0; omega) (by clear * - hbf0; omega)
      have h3 := s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hcf0; omega) (by clear * - hbf0; omega)
      have hmb : (bf.map s5ItemFlip).map (fun it => it.deg - 2) = bf.map (fun it => it.deg - 2) := by
        simp [List.map_map, Function.comp, s5ItemFlip]
      have hmc : (cf.map s5ItemFlip).map (fun it => it.deg - 2) = cf.map (fun it => it.deg - 2) := by
        simp [List.map_map, Function.comp, s5ItemFlip]
      rw [hmb, hmc] at h1; clear * - h1 h2 h3; omega
    exact s5_F3A_EQ4_ordered hM4 hp2 hpq hq3 hqt hc1 hb1
      (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
      (s5_flip_lex_pw cf hcflex hc_sym) (s5_flip_lex_pw bf hbflex hb_sym)
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hcf_all a ha))
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hbf_all a ha))
      (by simp [s5ItemFlip, hcf0]) (by simp [s5ItemFlip, hbf0])
      (by simp [s5ItemFlip, hcf_last]) (by simp [s5ItemFlip, hbf_last])
      (fun it hit op hop => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; rcases (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩; rcases hcf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
      (fun it hit op hop => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; rcases (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩; rcases hbf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
      (fun z hz hz2 hne => by
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        have hpa := s5ItemFlip_props a (hc_sym a ha)
        simp only [List.getElem_map]
        rw [hpa.2.1, (s5ItemFlip_props _ (hc_sym _ (List.getElem_mem _))).2.1]
        exact hcf_d2t a ha hz2 (fun h => hne (hpa.2.2.2.2.2.2.2.2.1.mpr h)))
      (fun z hz hz2 hne => by
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        have hpa := s5ItemFlip_props a (hb_sym a ha)
        simp only [List.getElem_map]
        rw [hpa.2.1, (s5ItemFlip_props _ (hb_sym _ (List.getElem_mem _))).2.1]
        exact hbf_d2t a ha hz2 (fun h => hne (hpa.2.2.2.2.2.2.2.2.1.mpr h)))
      (by rcases hone2f with hb_c2 | hc_c2
          · right; intro z hz hz2; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hb_c2 a ha hz2)
          · left; intro z hz hz2; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hc_c2 a ha hz2))
      (by rw [hflt_map, hflt_map]; clear * - ha4; omega)
      (by rw [hfl_cdg]; clear * - hs1 hs2; omega) (by rw [hfl_cdg, hfl_bdg]; clear * - hs2; omega)
      (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f; omega) hsrb hsrc
      (by rw [hfl_cu1]; exact hub_c) (by rw [hfl_bu1]; exact hub_b)
      (by rw [hdcap_fl]; exact hover) (by rw [hfl_cds, hfl_bds]; clear * - hd; omega)


/-! ###### Part 5g.4d: `F3-A` `b4c3` (`b[0] = 4 ∧ c[0] = 3`) Finisher (Direct & Mid-Loop) -/


private lemma s5_F3A_b4_c3_all3_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4)
    (hcf0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 3)
    (hcf_last : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 3)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hover : s5DcapAll bf cf < sr)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨(hbf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hbf0; omega
    | succ j => have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hcall3 : ∀ it ∈ cf, it.deg = 3 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    have hle : (cf[i]'hi).deg ≤ 3 := by
      cases i with
      | zero => clear * - hcf0; omega
      | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hcf0; omega
    have hge : 3 ≤ (cf[i]'hi).deg := by
      by_cases he : i = M - 1; subst he; clear * - hcf_last; omega
      have := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
      clear * - this hcf_last; omega
    clear * - hle hge; omega
  rcases s5_list_432_counts hbpw hbrng with ⟨hbtot, hbsum2, hb4g, hb3g, hb2g⟩
  let k := (bf.filter (fun z => decide (z.deg = 4))).length
  let m := (bf.filter (fun z => decide (z.deg = 3))).length
  have hbs2_eq : 2 * k + m = 1 + sr + c₁ := by
    have h1 := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
    dsimp only [k, m]; clear * - h1 hbsum2 hs1 hbfl; omega
  have hc_sum3 : M = 1 + sr + b₁ := by
    have h1 : (cf.map S5Item.deg).sum = 3 * M := by
      have : cf.map S5Item.deg = List.replicate M 3 := by
        apply List.ext_getElem (by simp [hcfl]); intro i hi _
        simp [hcall3 _ (List.getElem_mem _)]
      rw [this, List.sum_replicate]; simp; omega
    clear * - h1 hs1 hs2; omega
  have hdcap_eq : s5DcapAll bf cf = k + m - 1 := by
    have hkm_pos : 1 ≤ k + m := by
      have : 0 < k := by
        have hmem : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bf.filter (fun z => decide (z.deg = 4)) :=
          List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hbf0]⟩
        exact List.length_pos_iff_exists_mem.mpr ⟨_, hmem⟩
      clear * - this; omega
    have hkm_le : k + m ≤ M := by dsimp only [k, m]; clear * - hbtot hbfl; omega
    dsimp only [s5DcapAll, s5DcapInt]
    have hzip : (bf.tail.zip cf.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2)) =
        List.ofFn (fun i : Fin (M - 1) => if i.val + 1 < k + m then 1 else 0) := by
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_tail, List.getElem_ofFn]
      have hci : (cf[i + 1]'(by simp [hbfl, hcfl] at hi; clear * - hi hcfl; omega)).deg = 3 :=
        hcall3 _ (List.getElem_mem _)
      rw [hci]; by_cases hlt : i + 1 < k + m
      · simp only [hlt, ↓reduceIte]
        by_cases h4 : i + 1 < k
        · rw [hb4g (i + 1) (by simp [hbfl, hcfl] at hi; clear * - hi hbfl; omega) h4]; rfl
        · rw [hb3g (i + 1) (by simp [hbfl, hcfl] at hi; clear * - hi hbfl; omega) (by clear * - h4; omega) hlt]; rfl
      · simp only [hlt, ↓reduceIte]
        rw [hb2g (i + 1) (by simp [hbfl, hcfl] at hi; clear * - hi hbfl; omega) (by clear * - hlt; omega)]; simp
    have hhead : (bf.headD ⟨3, []⟩).deg = 4 ∧ (cf.headD ⟨3, []⟩).deg = 3 := by
      cases hb : bf with | nil => simp [hb] at hbfl; omega | cons _ _ =>
      cases hc : cf with | nil => simp [hc] at hcfl; omega | cons _ _ =>
        simp [hb] at hbf0; simp [hc] at hcf0; exact ⟨hbf0, hcf0⟩
    rw [hhead.1, hhead.2, hzip, List.sum_ofFn]
    have hcard : ∑ i : Fin (M - 1), (if i.val + 1 < k + m then 1 else 0) = k + m - 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hsub : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < k + m)).card = k + m - 1 := by
        have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < k + m)).card =
            (Finset.range (k + m - 1)).card := by
          refine Finset.card_bij (fun i _ => i.val) (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_range.mpr (by clear * - hi hkm_pos; omega))
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨n, by clear * - hn' hkm_le; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' hkm_pos; omega, rfl⟩)
        rw [hbij, Finset.card_range]
      exact hsub
    rw [hcard]; simp
  have hc1_lt_k : c₁ < k := by clear * - hbs2_eq hdcap_eq hover; omega
  let k_rem := k - c₁
  have hk_rem_pos : 1 ≤ k_rem := by dsimp only [k_rem]; clear * - hc1_lt_k; omega
  have hsr_init : sr = m + c₁ - 1 + 2 * k_rem := by dsimp only [k_rem]; clear * - hbs2_eq hc1_lt_k hc1; omega
  have hcf3_len : (cf.filter (fun z => decide (z.deg = 3))).length = m + b₁ + c₁ + 2 * k_rem := by
    have hflt : cf.filter (fun z => decide (z.deg = 3)) = cf :=
      List.filter_eq_self.mpr (fun z hz => by simp [hcall3 z hz])
    rw [hflt, hcfl, hc_sum3]; clear * - hsr_init hb1 hc1; omega
  have hbig_init : (bf.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤ 1 := by
    by_contra hge2
    have h2b1 : 2 * b₁ ≤ s5ItemsDF bf := by
      have hsub := list_filter_sum_le (L := bf) (f := S5Item.dF) (p := fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))
      have hlb := list_length_mul_le_sum (L := (bf.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).map S5Item.dF) (a := b₁)
        (fun x hx => by
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
          have h1 := (s5Item_u1_only_O0 z (hbf_op1 z hm.1)).2
          clear * - h1 hm; omega)
      simp only [List.length_map] at hlb
      have hmul : 2 * b₁ ≤ (bf.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length * b₁ :=
        Nat.mul_le_mul_right b₁ (by clear * - hge2; omega)
      dsimp only [s5ItemsDF]; clear * - hsub hlb hmul; omega
    clear * - h2b1 hub_b hc_sum3; omega
  rcases s5_F3A_b4_c3_all3_loop k_rem (m := m) (Dm := 1) (B_hi := 0) (C_hi := 0) bf cf
      (by clear * - hM4; omega) hb1 hc1 le_rfl hbfl hcfl hbflex hcflex hbf_all hcf_all hbrng
      (fun it hit => by have := hcall3 it hit; omega) hbf_op1
      (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) (fun it hit _ => hcf_op1 it hit)
      (fun it hit hd2 => by have := hcall3 it hit; omega) hbf_d2
      (by dsimp only [k_rem, k]; clear * - hc1_lt_k; omega) rfl hcf3_len hsr_init hbig_init
      (fun _ _ _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _) (by omega) (fun h => by omega)
      hs1 hs2 hsrc hsrb hub_b with
    ⟨bf', cf', M', Dm', B_hi', C_hi', hM3', hM'_le, hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
     hbfrng', hcfrng', hbf1', hcfops', hcf3', hcf2', hbfd2', hbf4', hbf3', hcf3l', hBhi', hChi',
     hDm_le', hDm3'', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hubb'⟩
  have hbpw' := s5Lex_to_deg_pw hbflex'
  have hcpw' := s5Lex_to_deg_pw hcflex'
  rcases s5_list_432_counts hbpw' hbfrng' with ⟨hbtot', _, hb4g', hb3g', hb2g'⟩
  rcases s5_list_32_counts hcpw' hcfrng' with ⟨hctot', _, hc3g', hc2g'⟩
  have hbf0' : (bf'[0]'(by clear * - hM3' hbfl'; omega)).deg = 4 :=
    hb4g' 0 (by clear * - hM3' hbfl'; omega) (by rw [hbf4']; clear * - hc1; omega)
  have hcf0' : (cf'[0]'(by clear * - hM3' hcfl'; omega)).deg = 3 :=
    hc3g' 0 (by clear * - hM3' hcfl'; omega) (by rw [hcf3l']; clear * - hb1 hc1; omega)
  have hcf1' : (cf'[1]'(by clear * - hM3' hcfl'; omega)).deg = 3 :=
    hc3g' 1 (by clear * - hM3' hcfl'; omega) (by rw [hcf3l']; clear * - hb1 hc1; omega)
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by
    clear * - hsum_f hdf'; omega
  have hd' : d = p + q + t + (m + c₁ - 1) + s5ItemsDS bf' + s5ItemsDS cf' := by
    clear * - hd hds'; omega
  have hcm_le_M' : c₁ + m + b₁ ≤ M' := by
    have : (cf'.filter (fun z => decide (z.deg = 3))).length ≤ cf'.length := List.length_filter_le _ _
    clear * - this hcfl' hcf3l'; omega
  have hcf0_u1 : (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF = (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 :=
    (s5Item_u1_only_O0 _ (hcf3' _ (List.getElem_mem _) hcf0')).2.symm
  have hbf0_u1 : (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF = (bf'[0]'(by clear * - hM3' hbfl'; omega)).u1 :=
    (s5Item_u1_only_O0 _ (hbf1' _ (List.getElem_mem _))).2.symm
  have hsum_dF_pair : ∀ (L : List S5Item) (hL : L.length = M') (i : Fin (M' - 1)),
      (L[0]'(by clear * - hM3' hL; omega)).dF + (L[i.val + 1]'(by clear * - i hL; omega)).dF ≤ s5ItemsDF L := fun L hL i => by
    rcases List.exists_cons_of_ne_nil (l := L) (by intro h; subst h; simp at hL; clear * - hL hM3'; omega) with ⟨a, tl, rfl⟩
    simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i.val) (by simp only [List.length_cons] at hL; clear * - hL i; omega)))
    omega
  have h2D_b2' : ∀ i (hi : i < M'), (bf'[i]'(by clear * - hi hbfl'; omega)).deg = 2 →
      2 * (bf'[i]'(by clear * - hi hbfl'; omega)).dF ≤ s5ItemsDF bf' + 1 := fun i hi hd2 => by
    rcases hbfd2' _ (List.getElem_mem _) hd2 with h0 | ⟨w, hwer, hzw⟩
    · omega
    · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf') (n := i) (by clear * - hi hbfl'; omega)))
      have hsum := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hms
      rw [Multiset.coe_erase] at hsum
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
      have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwer)
      dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
  have hdcap' : m + c₁ - 1 ≤ s5DcapAll bf' cf' := by
    dsimp only [s5DcapAll, s5DcapInt]
    have hzip : ((bf'.tail.zip cf'.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M' - 1), min ((bf'[i.val + 1]'(by clear * - i hbfl'; omega)).deg - 2)
          ((cf'[i.val + 1]'(by clear * - i hcfl'; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl', hcfl']); intro i hi _; simp
    rw [hzip]
    have hge : ∑ i : Fin (M' - 1), (if i.val + 1 < c₁ + m then 1 else 0) ≤
        ∑ i : Fin (M' - 1), min ((bf'[i.val + 1]'(by clear * - i hbfl'; omega)).deg - 2)
          ((cf'[i.val + 1]'(by clear * - i hcfl'; omega)).deg - 2) :=
      Finset.sum_le_sum (fun i _ => by
        by_cases hlt : i.val + 1 < c₁ + m
        · simp only [hlt, ↓reduceIte]
          have hci : (cf'[i.val + 1]'(by clear * - i hcfl'; omega)).deg = 3 :=
            hc3g' (i.val + 1) (by clear * - i hcfl'; omega) (by rw [hcf3l']; clear * - hlt hb1; omega)
          have hbi : 3 ≤ (bf'[i.val + 1]'(by clear * - i hbfl'; omega)).deg := by
            by_cases h4 : i.val + 1 < c₁
            · rw [hb4g' (i.val + 1) (by clear * - i hbfl'; omega) (by rw [hbf4']; exact h4)]; omega
            · rw [hb3g' (i.val + 1) (by clear * - i hbfl'; omega) (by rw [hbf4']; clear * - h4; omega) (by rw [hbf4', hbf3']; exact hlt)]
          clear * - hci hbi; omega
        · simp [hlt])
    have hcard : ∑ i : Fin (M' - 1), (if i.val + 1 < c₁ + m then 1 else 0) = m + c₁ - 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : (Finset.univ.filter (fun i : Fin (M' - 1) => i.val + 1 < c₁ + m)).card =
          (Finset.range (m + c₁ - 1)).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by clear * - hi hc1; omega))
          (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
            have hn' := Finset.mem_range.mp hn
            exact ⟨⟨n, by clear * - hn' hcm_le_M' hb1 hc1; omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' hc1; omega, rfl⟩)
      rw [hbij, Finset.card_range]
    clear * - hge hcard; omega
  have hsol : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate ((m + c₁ - 1) + s5ItemsDS bf' + s5ItemsDS cf') 1 ∧
      fullCycleType y = s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hDm2 : Dm' ≤ 2
    · exact s5_F3A_terminal_Dm2_gen hM3' hp2 hpq hq3 hqt hb1 hc1 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' (by clear * - hbf0'; omega) hcfall' (by clear * - hcf0'; omega)
        (fun it hit op hop => by rw [hbf1' it hit op hop]; omega)
        (fun it hit op hop => le_trans (hcfops' it hit op hop).2 hDm2)
        hs1' hs2' hsum_f' hsrc' hsrb'
        (fun i hi hd2 => by have := h2D_b2' i hi hd2; clear * - this; omega)
        (fun i hi hd2 => by
          have hi0 : 0 < i := by
            by_contra hz; have h0 : i = 0 := by clear * - hz; omega
            subst h0; clear * - hd2 hcf0'; omega
          have hpair := hsum_dF_pair cf' hcfl' ⟨i - 1, by clear * - hi hi0; omega⟩
          simp only [show i - 1 + 1 = i by clear * - hi0; omega] at hpair
          have h2inv := hcf2' _ (List.getElem_mem (l := cf') (n := i) (by clear * - hi hcfl'; omega)) hd2
          have hsp := s5Item_dF_eq_u1_add_O (cf'[i]'(by clear * - hi hcfl'; omega)) (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
          clear * - hpair h2inv hsp hcf0_u1 hDm2; omega)
        (Or.inr (Or.inr (Or.inl (by clear * - hbf0'; omega))))
        (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0'; omega)
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega)); clear * - this hbf0'; omega)
        (Or.inl hdcap') hd'
    · have hDm3 : 3 ≤ Dm' := by clear * - hDm2; omega
      by_cases hlow : M' + 1 ≤ t ∧ M' ≤ p + q - 2
      swap
      · exact s5_originA_hi_regime_close hM3' hp2 hpq hq3 hqt hlow hb1 hc1 bf' cf' hbfl' hcfl'
          hbflex' hcflex' hbfall' (by clear * - hbf0'; omega) hcfall' (by clear * - hcf0'; omega)
          (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0'; omega)
          hs1' hs2' hsum_f' hsrc' hsrb' (Or.inl hdcap') hd'
      rcases hlow with ⟨hMt1', hMpq'⟩
      rcases hDm3'' hDm3 with ⟨hBhi_b1, y_dm, hy_dm_in, hy_dm_O⟩
      have hBhi_le0 : B_hi' ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF := by
        rw [hbf0_u1]; exact hBhi' _ (List.getElem_mem _) hbf0'
      have hChi_le0 : C_hi' ≤ (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 :=
        hChi' _ (List.getElem_mem _) hcf0'
      have hChi_le1 : C_hi' ≤ (cf'[1]'(by clear * - hM3' hcfl'; omega)).u1 :=
        hChi' _ (List.getElem_mem _) hcf1'
      have h2Chi_le : 2 * C_hi' ≤ s5ItemsU1 cf' := by
        have hpair : (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 + (cf'[1]'(by clear * - hM3' hcfl'; omega)).u1 ≤ s5ItemsU1 cf' := by
          rcases List.exists_cons_of_ne_nil (l := cf') (by intro h; subst h; simp at hcfl'; clear * - hcfl' hM3'; omega) with ⟨a, tl, hcf_eq⟩
          rcases List.exists_cons_of_ne_nil (l := tl) (by intro h; subst h; rw [hcf_eq] at hcfl'; simp at hcfl'; clear * - hcfl' hM3'; omega) with ⟨b, rest, htl_eq⟩
          subst htl_eq
          simp only [hcf_eq, s5ItemsU1, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          change a.u1 + b.u1 ≤ a.u1 + (b.u1 + (rest.map s5ItemU1).sum); omega
        clear * - hpair hChi_le0 hChi_le1; omega
      have hBhi_leDb : B_hi' ≤ s5ItemsDF bf' := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega)))
        dsimp only [s5ItemsDF]; clear * - this hBhi_le0; omega
      have hCap0 : 2 * (Dm' - 1) ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' := by
        clear * - hDm_le' hBhi_b1 hBhi_leDb h2Chi_le hc1; omega
      have hCap0_alloc : Dm' + max (Dm' - 2) ((bf'[0]'(by clear * - hM3' hbfl'; omega)).dF + (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1) ≤
          b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' := by
        have hbf0_le : (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF ≤ s5ItemsDF bf' :=
          List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
        have hcf01 : (cf'[0]'(by clear * - hM3' hcfl'; omega)).u1 + (cf'[1]'(by clear * - hM3' hcfl'; omega)).u1 ≤ s5ItemsU1 cf' := by
          rcases List.exists_cons_of_ne_nil (l := cf') (by intro h; subst h; simp at hcfl'; clear * - hcfl' hM3'; omega) with ⟨a, tl, hcf_eq⟩
          rcases List.exists_cons_of_ne_nil (l := tl) (by intro h; subst h; rw [hcf_eq] at hcfl'; simp at hcfl'; clear * - hcfl' hM3'; omega) with ⟨b, rest, htl_eq⟩
          subst htl_eq
          simp only [hcf_eq, s5ItemsU1, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
          change a.u1 + b.u1 ≤ a.u1 + (b.u1 + (rest.map s5ItemU1).sum); omega
        clear * - hCap0 hDm_le' hBhi_b1 hc1 hbf0_le hcf01 hChi_le1; omega
      have hDc_ge_u1_Dm : s5ItemsU1 cf' + Dm' ≤ s5ItemsDF cf' := by
        have hsum_O : s5ItemsDF cf' = s5ItemsU1 cf' + (cf'.map s5ItemO).sum := by
          dsimp only [s5ItemsDF, s5ItemsU1]
          have h1 : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
              (L.map S5Item.dF).sum = (L.map S5Item.u1).sum + (L.map s5ItemO).sum := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro hall
              have ha := s5Item_dF_eq_u1_add_O a (hall a (by simp))
              have htl := ih (fun it hit => hall it (by simp [hit]))
              simp only [List.map_cons, List.sum_cons]; clear * - ha htl; omega
          exact h1 cf' (fun it hit op hop => (hcfops' it hit op hop).1)
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemO) hy_dm_in)
        clear * - hsum_O hle hy_dm_O; omega
      have hCap_df : 3 * Dm' - 2 ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsDF cf' := by
        clear * - hCap0 hDc_ge_u1_Dm hDm3; omega
      let di : List ℕ := List.ofFn (fun u : Fin (M' - 1) => if u.val + 1 < c₁ + m then 1 else 0)
      let ebi : List ℕ := List.ofFn (fun u : Fin (M' - 1) => if u.val + 1 < c₁ then 1 else 0)
      let eci : List ℕ := List.ofFn (fun u : Fin (M' - 1) => if c₁ + m ≤ u.val + 1 ∧ u.val + 1 < c₁ + m + b₁ then 1 else 0)
      have hdi_sum : di.sum = m + c₁ - 1 := by
        dsimp only [di]; rw [List.sum_ofFn, Finset.sum_boole, Nat.cast_id]
        have hbij : (Finset.univ.filter (fun u : Fin (M' - 1) => u.val + 1 < c₁ + m)).card = (Finset.range (m + c₁ - 1)).card :=
          Finset.card_bij (fun u _ => u.val) (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact Finset.mem_range.mpr (by clear * - hu hc1; omega))
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨n, by clear * - hn' hcm_le_M' hb1 hc1; omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' hc1; omega, rfl⟩)
        rw [hbij, Finset.card_range]
      have hebi_sum : ebi.sum = c₁ - 1 := by
        dsimp only [ebi]; rw [List.sum_ofFn, Finset.sum_boole, Nat.cast_id]
        have hbij : (Finset.univ.filter (fun u : Fin (M' - 1) => u.val + 1 < c₁)).card = (Finset.range (c₁ - 1)).card :=
          Finset.card_bij (fun u _ => u.val) (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact Finset.mem_range.mpr (by clear * - hu hc1; omega))
            (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨n, by clear * - hn' hcm_le_M' hb1 hc1; omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' hc1; omega, rfl⟩)
        rw [hbij, Finset.card_range]
      have heci_sum : eci.sum = b₁ := by
        dsimp only [eci]; rw [List.sum_ofFn, Finset.sum_boole, Nat.cast_id]
        have hbij : (Finset.univ.filter (fun u : Fin (M' - 1) => c₁ + m ≤ u.val + 1 ∧ u.val + 1 < c₁ + m + b₁)).card =
            (Finset.range b₁).card :=
          Finset.card_bij (fun u _ => u.val + 1 - (c₁ + m)) (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact Finset.mem_range.mpr (by clear * - hu; omega))
            (fun u1 hu1 u2 hu2 h => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
              exact Fin.ext (by clear * - hu1 hu2 h; omega))
            (fun n hn => by
              have hn' := Finset.mem_range.mp hn
              exact ⟨⟨c₁ + m + n - 1, by clear * - hn' hcm_le_M' hc1; omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' hc1; omega,
                by dsimp only; clear * - hc1; omega⟩)
        rw [hbij, Finset.card_range]
      exact s5_F3A_dmge3_close_alloc (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := 1) (ec0 := 0)
        hM3' hp2 hpq hq3 hqt hMt1' hMpq' hb1 hc1 hDm3 bf' cf' hbfl' hcfl'
        hbfall' hcfall' hbf1' hcfops' hbfd2'
        hCap0_alloc hCap_df
        (by clear * - hDc_ge_u1_Dm; omega)
        (fun u => by
          by_cases hcu3 : (cf'[u.val + 1]'(by clear * - u hcfl'; omega)).deg = 3
          · have hrel := List.pairwise_iff_getElem.mp hcflex' 0 (u.val + 1) (by clear * - hM3' hcfl'; omega) (by clear * - u hcfl'; omega) (by omega)
            have hO0 := (s5Item_u1_only_O0 (cf'[u.val + 1]'(by clear * - u hcfl'; omega)) (hcf3' _ (List.getElem_mem _) hcu3)).1
            dsimp only [s5LexItems] at hrel; exact ⟨Or.inl (by clear * - hrel hcf0' hcu3; omega), Or.inr (by clear * - hO0; omega)⟩
          · have hcu2 : (cf'[u.val + 1]'(by clear * - u hcfl'; omega)).deg = 2 := by
              have := hcfrng' _ (List.getElem_mem (l := cf') (n := u.val + 1) (by clear * - u hcfl'; omega)); clear * - this hcu3; omega
            have h2 := hcf2' _ (List.getElem_mem (l := cf') (n := u.val + 1) (by clear * - u hcfl'; omega)) hcu2
            have hsp := s5Item_dF_eq_u1_add_O (cf'[u.val + 1]'(by clear * - u hcfl'; omega))
              (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
            exact ⟨Or.inl (by clear * - h2 hsp hcf0_u1; omega), Or.inr (by clear * - h2; omega)⟩)
        (Or.inr (Or.inl (fun it hit => by have := (hcfrng' it hit).2; clear * - this hcf0'; omega)))
        (Or.inl (fun it hit => by have := (hbfrng' it hit).2; clear * - this hbf0'; omega))
        hubb'
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega)); clear * - this hbf0'; omega)
        ⟨0, by clear * - hM3'; omega⟩ ⟨0, by clear * - hM3'; omega⟩ di ebi eci
        (by simp [di]) (by simp [ebi]) (by simp [eci])
        (Or.inl (by clear * - hDm_le' hBhi_le0 hChi_le0; omega))
        (by rw [hdi_sum]; omega) (by clear * - hbf0'; omega) (by clear * - hcf0'; omega)
        (fun i hi => by
          simp only [di, ebi, eci, List.getElem_ofFn, ite_self]
          by_cases h1 : i + 1 < c₁
          · have h2 : i + 1 < c₁ + m := by clear * - h1; omega
            have h3 : ¬ (c₁ + m ≤ i + 1 ∧ i + 1 < c₁ + m + b₁) := by clear * - h2; omega
            simp only [h1, h2, h3, ↓reduceIte]
            exact ⟨by rw [hb4g' (i + 1) (by clear * - hi hbfl'; omega) (by rw [hbf4']; exact h1)],
              by rw [hc3g' (i + 1) (by clear * - hi hcfl'; omega) (by rw [hcf3l']; clear * - h2 hb1; omega)]⟩
          · by_cases h2 : i + 1 < c₁ + m
            · have h3 : ¬ (c₁ + m ≤ i + 1 ∧ i + 1 < c₁ + m + b₁) := by clear * - h2; omega
              simp only [h1, h2, h3, ↓reduceIte]
              exact ⟨by rw [hb3g' (i + 1) (by clear * - hi hbfl'; omega) (by rw [hbf4']; clear * - h1; omega) (by rw [hbf4', hbf3']; exact h2)],
                by rw [hc3g' (i + 1) (by clear * - hi hcfl'; omega) (by rw [hcf3l']; clear * - h2 hb1; omega)]⟩
            · by_cases h3 : i + 1 < c₁ + m + b₁
              · have h3' : c₁ + m ≤ i + 1 ∧ i + 1 < c₁ + m + b₁ := ⟨by clear * - h2; omega, h3⟩
                simp only [h1, h2, h3', and_self, ↓reduceIte]
                exact ⟨by rw [hb2g' (i + 1) (by clear * - hi hbfl'; omega) (by rw [hbf4', hbf3']; clear * - h2; omega)],
                  by rw [hc3g' (i + 1) (by clear * - hi hcfl'; omega) (by rw [hcf3l']; clear * - h3; omega)]⟩
              · have h3' : ¬ (c₁ + m ≤ i + 1 ∧ i + 1 < c₁ + m + b₁) := by clear * - h3; omega
                simp only [h1, h2, h3', ↓reduceIte]
                exact ⟨by rw [hb2g' (i + 1) (by clear * - hi hbfl'; omega) (by rw [hbf4', hbf3']; clear * - h2; omega)],
                  by rw [hc2g' (i + 1) (by clear * - hi hcfl'; omega) (by rw [hcf3l']; clear * - h3; omega)]⟩)
        (by rw [hebi_sum]; clear * - hc1; omega) (by rw [heci_sum]; clear * -; omega)
        (fun h => by clear * - h; omega) (fun h => by clear * - h; omega) hsum_f'
        (fun u => by
          have hpair_b := hsum_dF_pair bf' hbfl' u
          have hpair_c := hsum_dF_pair cf' hcfl' u
          have hBu_Db : (bf'[u.val + 1]'(by clear * - u hbfl'; omega)).dF ≤ s5ItemsDF bf' := by clear * - hpair_b; omega
          simp only [ebi, eci, List.getElem_ofFn]
          by_cases h1 : u.val + 1 < c₁
          · have hne : ¬ (c₁ + m ≤ u.val + 1 ∧ u.val + 1 < c₁ + m + b₁) := by clear * - h1; omega
            simp only [h1, hne, ↓reduceIte]
            have hbd4 := hb4g' (u.val + 1) (by clear * - u hbfl'; omega) (by rw [hbf4']; exact h1)
            have hcd3 := hc3g' (u.val + 1) (by clear * - u hcfl'; omega) (by rw [hcf3l']; clear * - h1 hb1; omega)
            have hrel_b := List.pairwise_iff_getElem.mp hbflex' 0 (u.val + 1) (by clear * - hM3' hbfl'; omega) (by clear * - u hbfl'; omega) (by omega)
            have hrel_c := List.pairwise_iff_getElem.mp hcflex' 0 (u.val + 1) (by clear * - hM3' hcfl'; omega) (by clear * - u hcfl'; omega) (by omega)
            dsimp only [s5LexItems] at hrel_b hrel_c
            exact s5_b4c3_all3_cost_le hM3' hp2 hpq hq3 hqt hMt1' hb1 hc1 hDm3 hsum_f' hCap_df (by clear * - hDc_ge_u1_Dm; omega)
              (Or.inr (Or.inr ⟨rfl, by clear * - hrel_b hbf0' hbd4 hpair_b; omega, hBu_Db, by clear * - hrel_c hcf0' hcd3 hpair_c; omega⟩))
          · by_cases h2 : u.val + 1 < c₁ + m
            · have hne : ¬ (c₁ + m ≤ u.val + 1 ∧ u.val + 1 < c₁ + m + b₁) := by clear * - h2; omega
              simp only [h1, hne, ↓reduceIte]
              have hcd3 := hc3g' (u.val + 1) (by clear * - u hcfl'; omega) (by rw [hcf3l']; clear * - h2 hb1; omega)
              have hrel_c := List.pairwise_iff_getElem.mp hcflex' 0 (u.val + 1) (by clear * - hM3' hcfl'; omega) (by clear * - u hcfl'; omega) (by omega)
              dsimp only [s5LexItems] at hrel_c
              exact s5_b4c3_all3_cost_le hM3' hp2 hpq hq3 hqt hMt1' hb1 hc1 hDm3 hsum_f' hCap_df (by clear * - hDc_ge_u1_Dm; omega)
                (Or.inl ⟨rfl, hBu_Db, by clear * - hubb'; omega, by clear * - hrel_c hcf0' hcd3 hpair_c; omega⟩)
            · have hbd2 := hb2g' (u.val + 1) (by clear * - u hbfl'; omega) (by rw [hbf4', hbf3']; clear * - h2; omega)
              have h2Bu := h2D_b2' (u.val + 1) (by clear * - u; omega) hbd2
              by_cases h3 : u.val + 1 < c₁ + m + b₁
              · have hc3m : c₁ + m ≤ u.val + 1 ∧ u.val + 1 < c₁ + m + b₁ := ⟨by clear * - h2; omega, h3⟩
                simp only [h1, hc3m, and_self, ↓reduceIte]
                have hcd3 := hc3g' (u.val + 1) (by clear * - u hcfl'; omega) (by rw [hcf3l']; clear * - h3; omega)
                have hrel_c := List.pairwise_iff_getElem.mp hcflex' 0 (u.val + 1) (by clear * - hM3' hcfl'; omega) (by clear * - u hcfl'; omega) (by omega)
                dsimp only [s5LexItems] at hrel_c
                exact s5_b4c3_all3_cost_le hM3' hp2 hpq hq3 hqt hMt1' hb1 hc1 hDm3 hsum_f' hCap_df (by clear * - hDc_ge_u1_Dm; omega)
                  (Or.inr (Or.inr ⟨rfl, h2Bu, hBu_Db, by clear * - hrel_c hcf0' hcd3 hpair_c; omega⟩))
              · have hne : ¬ (c₁ + m ≤ u.val + 1 ∧ u.val + 1 < c₁ + m + b₁) := by clear * - h3; omega
                simp only [h1, hne, ↓reduceIte]
                have hcd2 := hc2g' (u.val + 1) (by clear * - u hcfl'; omega) (by rw [hcf3l']; clear * - h3; omega)
                have h2c := hcf2' (cf'[u.val + 1]'(by clear * - u hcfl'; omega)) (List.getElem_mem _) hcd2
                have hsp := s5Item_dF_eq_u1_add_O (cf'[u.val + 1]'(by clear * - u hcfl'; omega))
                  (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
                exact s5_b4c3_all3_cost_le hM3' hp2 hpq hq3 hqt hMt1' hb1 hc1 hDm3 hsum_f' hCap_df (by clear * - hDc_ge_u1_Dm; omega)
                  (Or.inr (Or.inl ⟨rfl, h2Bu, hBu_Db, by clear * - h2c hsp hcf0_u1 hpair_c; omega⟩)))
        hd'
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩





end

private lemma f3a_n2_zero_of_flat (w : Bool) (L : List (ℕ × List ℕ))
    (h0 : L.countP (fun z => z.1 == 2 && !z.2.isEmpty) = 0) :
    ∀ z ∈ L.map (f3aFlatToItem w), z.deg = 2 → z.ops = [] := by
  intro z hz hz2
  rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
  have hcp := List.countP_eq_zero.mp h0 r hr
  have hr2 : r.1 = 2 := hz2
  have hnil : r.2 = [] := by
    cases hrc : r.2 with
    | nil => rfl
    | cons x xs => simp [hr2, hrc] at hcp
  exact (f3aFlatToItem_props w r).2.1.mpr hnil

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

private lemma f3a_filter_ge3_eq_countP (w : Bool) (L : List (ℕ × List ℕ)) :
    ((L.map (f3aFlatToItem w)).filter (fun z => decide (3 ≤ z.deg))).length =
    L.countP (fun z => decide (3 ≤ z.1)) := by
  induction L with
  | nil => rfl
  | cons r tl ih =>
    simp only [List.map_cons, List.filter_cons, List.countP_cons, f3aFlatToItem]
    by_cases h3 : 3 ≤ r.1 <;> simp [h3, ih]


theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hone2 hbd2t hcd2t hcase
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
  have hbf0 : 3 ≤ (bf[0]'(by clear * - hbfl hM4; omega)).deg := by rw [hbH_eq] at hbH3; simpa [bf, f3aFlatToItem] using hbH3
  have hcf0 : 3 ≤ (cf[0]'(by clear * - hcfl hM4; omega)).deg := by rw [hcH_eq] at hcH3; simpa [cf, f3aFlatToItem] using hcH3
  have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    simpa using (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop
  have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    simpa using (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop
  have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hbfl hM4; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg := by
    intro it hit hne; rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hcfl hM4; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg := by
    intro it hit hne; rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := by
    intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have pr := f3aFlatToItem_props true r
    rcases hokb.2.2 r hr hz2 with hnil | ⟨w, hw, hw3, hwle⟩
    · left; rw [pr.2.2.1, hnil]; rfl
    · right
      have pw := f3aFlatToItem_props true w
      have hne : f3aFlatToItem true w ≠ f3aFlatToItem true r := fun heq => by
        have := congrArg S5Item.deg heq; simp [f3aFlatToItem] at this; omega
      exact ⟨f3aFlatToItem true w, (List.mem_erase_of_ne hne).mpr (List.mem_map_of_mem hw), by rw [pr.2.2.1, pw.2.2.1]; exact hwle⟩
  have hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1 := by
    intro z hz hz2; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have pr := f3aFlatToItem_props false r
    rcases hokc.2.2 r hr hz2 with hnil | ⟨w, hw, hw3, hwle⟩
    · left; rw [pr.2.2.1, hnil]; rfl
    · right
      have pw := f3aFlatToItem_props false w
      have hne : f3aFlatToItem false w ≠ f3aFlatToItem false r := fun heq => by
        have := congrArg S5Item.deg heq; simp [f3aFlatToItem] at this; omega
      exact ⟨f3aFlatToItem false w, (List.mem_erase_of_ne hne).mpr (List.mem_map_of_mem hw), by rw [pr.2.2.1, pw.2.2.1]; exact hwle⟩
  have hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.ops ≠ [] → (bf[0]'(by clear * - hbfl hM4; omega)).deg = 2 + (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg →
      z.dF ≤ (bf[0]'(by clear * - hbfl hM4; omega)).dF + 1 := by
    intro z hz hz2 hzne heq; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have pr := f3aFlatToItem_props true r
    have hrne : r.2 ≠ [] := fun h0 => hzne (pr.2.1.mpr h0)
    have h1 := hbd2t r hr hz2 hrne (by rw [hbH_eq, hcL_eq]; simpa [bf, cf, f3aFlatToItem] using heq)
    rw [hbH_eq] at h1
    have p0 := f3aFlatToItem_props true (bF[0]'(by clear * - hM4; omega))
    simp only [bf, List.getElem_map]; rw [pr.2.2.1, p0.2.2.1]; exact h1
  have hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(by clear * - hcfl hM4; omega)).deg = 2 + (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg →
      z.dF ≤ (cf[0]'(by clear * - hcfl hM4; omega)).dF + 1 := by
    intro z hz hz2 hzne heq; rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have pr := f3aFlatToItem_props false r
    have hrne : r.2 ≠ [] := fun h0 => hzne (pr.2.1.mpr h0)
    have h1 := hcd2t r hr hz2 hrne (by rw [hcH_eq, hbL_eq]; simpa [bf, cf, f3aFlatToItem] using heq)
    rw [hcH_eq] at h1
    have p0 := f3aFlatToItem_props false (cF[0]'(by rw [hcFl]; clear * - hM4; omega))
    simp only [cf, List.getElem_map]; rw [pr.2.2.1, p0.2.2.1]; exact h1
  have hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []) := by
    rcases hone2 with hb0 | hc0
    · exact Or.inl (f3a_n2_zero_of_flat true bF hb0)
    · exact Or.inr (f3a_n2_zero_of_flat false cF hc0)
  have hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
  have hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
  have hsumf' : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
  have hub_b' : 3 + sr + s5ItemsU1 bf ≤ M + b₁ := by rw [hbfu1]; exact hubb
  have hub_c' : 3 + sr + s5ItemsU1 cf ≤ M + c₁ := by rw [hcfu1]; exact hubc
  have hsrc' : sr + 3 ≤ M + c₁ := by clear * - hub_c'; omega
  have hsrb' : sr + 3 ≤ M + b₁ := by clear * - hub_b'; omega
  have hover' : s5DcapAll bf cf < sr := by
    have h1 : bF.map (·.1 - 2) = bf.map (fun it => it.deg - 2) := by
      have hL : bF.map (·.1 - 2) = (bF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : bf.map (fun it => it.deg - 2) = (bf.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hbfdeg]
    have h2 : cF.map (·.1 - 2) = cf.map (fun it => it.deg - 2) := by
      have hL : cF.map (·.1 - 2) = (cF.map (·.1)).map (· - 2) := by simp [List.map_map, Function.comp_def]
      have hR : cf.map (fun it => it.deg - 2) = (cf.map S5Item.deg).map (· - 2) := by simp [List.map_map, Function.comp_def]
      rw [hL, hR, hcfdeg]
    rw [h1, h2, ← s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0, Nat.add_sub_cancel] at hover
    exact hover

  have hBp := s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
  have hCp := s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hcase with ⟨hb4_f, hc4_f, hbL2_f, hcL2_f⟩ | ⟨hb3_f, hc4_f, hall3_f⟩
    · have hB4 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 4 := by rw [hbH_eq] at hb4_f; simpa [bf, f3aFlatToItem] using hb4_f
      have hC4 : (cf[0]'(by clear * - hcfl hM4; omega)).deg = 4 := by rw [hcH_eq] at hc4_f; simpa [cf, f3aFlatToItem] using hc4_f
      have hbL2 : (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg = 2 := by rw [hbL_eq] at hbL2_f; simpa [bf, f3aFlatToItem] using hbL2_f
      have hcL2 : (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg = 2 := by rw [hcL_eq] at hcL2_f; simpa [cf, f3aFlatToItem] using hcL2_f
      exact s5_F3A_EQ4_finish hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
        hbf_all hcf_all hB4 hC4 hbL2 hcL2 hbf_att hcf_att
        (fun z hz h2 hne => hbf_d2t z hz h2 hne (by rw [hB4, hcL2]))
        (fun z hz h2 hne => hcf_d2t z hz h2 hne (by rw [hC4, hbL2]))
        hone2f hs1' hs2' hsumf' hsrc' hsrb' hub_b' hub_c' hover' rfl
    · have hB3 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 3 := by rw [hbH_eq] at hb3_f; simpa [bf, f3aFlatToItem] using hb3_f
      have hC4 : (cf[0]'(by clear * - hcfl hM4; omega)).deg = 4 := by rw [hcH_eq] at hc4_f; simpa [cf, f3aFlatToItem] using hc4_f
      refine s5_F3A_flip_sol bf cf hBp.1 hCp.1 ?_
      let Bf := cf.map s5ItemFlip; let Cf := bf.map s5ItemFlip
      have hBfl : Bf.length = M := by simp [Bf, hcfl]
      have hCfl : Cf.length = M := by simp [Cf, hbfl]
      have hBfag := s5_items_flip_agg cf hCp.1; have hCfag := s5_items_flip_agg bf hBp.1
      have hBf0 : (Bf[0]'(by clear * - hM4 hBfl; omega)).deg = 4 := by
        simp only [Bf, List.getElem_map]; rw [(s5ItemFlip_props _ (hCp.1 _ (List.getElem_mem _))).1]; exact hC4
      have hCf0 : (Cf[0]'(by clear * - hM4 hCfl; omega)).deg = 3 := by
        simp only [Cf, List.getElem_map]; rw [(s5ItemFlip_props _ (hBp.1 _ (List.getElem_mem _))).1]; exact hB3
      have hCflast3 : (Cf[M - 1]'(by clear * - hM4 hCfl; omega)).deg = 3 := by
        simp only [Cf, List.getElem_map]; rw [(s5ItemFlip_props _ (hBp.1 _ (List.getElem_mem _))).1]
        have hmem : bF[M - 1]'(by clear * - hM4; omega) ∈ bF := List.getElem_mem _
        simpa [bf, f3aFlatToItem] using hall3_f _ hmem
      have hBfop1 : ∀ it ∈ Bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hfl : ∀ (ops : List S5Op), (∀ q ∈ ops, ∃ x, q = S5Op.attachW x []) → ∀ q ∈ s5OpsFlip ops, s5OpDF q = 1 := by
          intro ops h; induction ops with
          | nil => intro _ hq; simp [s5OpsFlip] at hq
          | cons x xs ih =>
            intro q hq; rcases List.mem_cons.mp hq with rfl | hr
            · rcases h x (by simp) with ⟨v, rfl⟩; simp [s5OpFlip, s5OpsFlip, s5OpDF, s5OpsDF]
            · exact ih (fun y hy => h y (by simp [hy])) q hr
        exact hfl a.ops (hcf_att a ha) op hop
      have hCfop1 : ∀ it ∈ Cf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hfl : ∀ (ops : List S5Op), (∀ q ∈ ops, ∃ x, q = S5Op.attachC x []) → ∀ q ∈ s5OpsFlip ops, s5OpDF q = 1 := by
          intro ops h; induction ops with
          | nil => intro _ hq; simp [s5OpsFlip] at hq
          | cons x xs ih =>
            intro q hq; rcases List.mem_cons.mp hq with rfl | hr
            · rcases h x (by simp) with ⟨v, rfl⟩; simp [s5OpFlip, s5OpsFlip, s5OpDF, s5OpsDF]
            · exact ih (fun y hy => h y (by simp [hy])) q hr
        exact hfl a.ops (hbf_att a ha) op hop
      have hov' : s5DcapAll Bf Cf < sr := by
        have h1 : s5DcapAll Bf Cf = s5DcapAll cf bf := by
          have ha := s5DcapAll_add_one_eq Bf Cf (by clear * - hM4; omega) hBfl hCfl (by clear * - hBf0; omega) (by clear * - hCf0; omega)
          have hb := s5DcapAll_add_one_eq cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
          have hmb : Bf.map (fun it => it.deg - 2) = cf.map (fun it => it.deg - 2) := by
            simp only [Bf, List.map_map]; exact List.map_congr_left (fun a ha => by simp [(s5ItemFlip_props a (hCp.1 a ha)).1])
          have hmc : Cf.map (fun it => it.deg - 2) = bf.map (fun it => it.deg - 2) := by
            simp only [Cf, List.map_map]; exact List.map_congr_left (fun a ha => by simp [(s5ItemFlip_props a (hBp.1 a ha)).1])
          rw [hmb, hmc] at ha; clear * - ha hb; omega
        rw [h1, s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0]; exact hover'
      have hS1' : (Bf.map S5Item.deg).sum = (2 * M + 1) + sr + b₁ := by
        have hm : Bf.map S5Item.deg = cf.map S5Item.deg := by
          simp only [Bf, List.map_map]; exact List.map_congr_left (fun a ha => (s5ItemFlip_props a (hCp.1 a ha)).1)
        rw [hm]; clear * - hs1' hs2'; omega
      have hS2' : (Bf.map S5Item.deg).sum + c₁ = (Cf.map S5Item.deg).sum + b₁ := by
        have hm1 : Bf.map S5Item.deg = cf.map S5Item.deg := by
          simp only [Bf, List.map_map]; exact List.map_congr_left (fun a ha => (s5ItemFlip_props a (hCp.1 a ha)).1)
        have hm2 : Cf.map S5Item.deg = bf.map S5Item.deg := by
          simp only [Cf, List.map_map]; exact List.map_congr_left (fun a ha => (s5ItemFlip_props a (hBp.1 a ha)).1)
        rw [hm1, hm2]; clear * - hs2'; omega
      exact s5_F3A_b4_c3_all3_finish hM4 hp2 hpq hq3 hqt hc1 hb1 Bf Cf hBfl hCfl
        (s5_flip_lex_pw cf hcflex hCp.1) (s5_flip_lex_pw bf hbflex hBp.1)
        (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact s5ItemFlip_valid a false (hcf_all a ha) (hCp.1 a ha))
        (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact s5ItemFlip_valid a true (hbf_all a ha) (hBp.1 a ha))
        hBf0 hCf0 hCflast3 hBfop1 hCfop1 (s5_flip_d2_inv cf hCp.1 hcf_d2)
        hS1' hS2' (by rw [hBfag.2.2.2.1, hCfag.2.2.2.1]; clear * - hsumf'; omega) hsrb' hsrc'
        (by rw [hBfag.2.2.2.1, ← hCp.2.2.2.2]; exact hub_c') hov'
        (by rw [hBfag.2.2.2.2.1, hCfag.2.2.2.2.1]; omega)
  rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
  exact hres


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
