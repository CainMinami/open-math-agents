import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction H3.R1.H3.R1 for F3-A b3_cge5, b4_cge4_yc3, and b4_c5_xb4_flip

Dispatches the three pure Dmge3 subbranches of head_le4 into universal H1 (high-regime), H2 (Dm<=2), H3 (Dm>=3), and H4 (theta realization).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1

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


private lemma s5Lex_to_deg_pw {L : List S5Item} (h : List.Pairwise s5LexItems L) :
    List.Pairwise (fun a b => a.deg ≥ b.deg) L :=
  h.imp (fun hab => by dsimp only [s5LexItems] at hab; omega)


private lemma s5ItemO_cons_of_ge2 (d : ℕ) (op : S5Op) (ops : List S5Op) (h2 : 2 ≤ s5OpDF op) :
    s5ItemO ⟨d, op :: ops⟩ = s5OpDF op + s5ItemO ⟨d, ops⟩ := by
  simp [s5ItemO, h2]


private lemma s5g2_headD_eq_getElem0 {M : ℕ} (L : List S5Item) (hM : 1 ≤ M) (hL : L.length = M) :
    L.headD ⟨3, []⟩ = L[0]'(by omega) := by
  rcases List.exists_cons_of_ne_nil (l := L) (by intro h; subst h; simp at hL; omega) with ⟨a, tl, rfl⟩
  rfl


private lemma s5_F3A_b4_cge4_yc3_loop :
    ∀ (steps : ℕ) {M b₁ c₁ sr Dm B_hi : ℕ} (b c : List S5Item),
      M ≤ steps → (hM3 : 3 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 4) → ((b[0]'(by clear * - hM3 hbl; omega)).deg = 4) →
      (3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg → ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + 2) →
      (∀ it ∈ c, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg →
        ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (∀ it ∈ c, it.deg = 2 → s5ItemO it ≤ Dm ∧ it.u1 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).dF) →
      (4 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg → ∀ it ∈ c, 3 ≤ it.deg) →
      (∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1) →
      (b.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤ 1 →
      (c.filter (fun z => decide (4 ≤ z.deg))).length +
        (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ≤ b₁ + c₁ - 2 →
      ((b.filter (fun z => decide (z.deg = 4))).length - c₁) + 1 ≤
        (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length →
      (4 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg →
        ((b.filter (fun z => decide (z.deg = 4))).length - c₁) + 3 ≤
          (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length) →
      (∀ it ∈ b, it.deg = 4 → B_hi ≤ it.u1) →
      Dm ≤ 2 + B_hi →
      (3 ≤ Dm → B_hi + 1 ≤ b₁ ∧ ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      ∃ (bf cf : List S5Item) (M' srf Dm' B_hi' : ℕ)
        (hM3' : 3 ≤ M') (_ : M' ≤ M) (hbfl' : bf.length = M') (hcfl' : cf.length = M'), 1 ≤ Dm' ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4) ∧
        ((bf[0]'(by clear * - hM3' hbfl'; omega)).deg = 4) ∧ (3 ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg → (cf[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + 2) ∧
        (∀ it ∈ cf, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg →
          (cf[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + (bf[M' - 1]'(by clear * - hM3' hbfl'; omega)).deg) ∧
        (∀ it ∈ cf, it.deg = 2 → s5ItemO it ≤ Dm' ∧ it.u1 ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).dF) ∧
        (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1) ∧
        (∀ it ∈ bf, it.deg = 4 → B_hi' ≤ it.u1) ∧
        (3 ≤ Dm' → B_hi' + 1 ≤ b₁ ∧ ∃ y ∈ cf, Dm' ≤ s5ItemO y) ∧
        Dm' ≤ 2 + B_hi' ∧
        (bf.map S5Item.deg).sum = (2 * M' + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf =
          s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf =
          s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * M' + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ M' + c₁ ∧ srf + 3 ≤ M' + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ M' + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ M' = 3) := by
  intro steps
  induction steps with
  | zero => intro M _ _ _ _ _ _ _ hle hM3; omega
  | succ steps ih =>
    intro M b₁ c₁ sr Dm B_hi b c hMle hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hball hcall
      hbrng hb0 hc0 hb1op hcops hcOgap hc0gap hc2inv hcge4_all3 hbd2 hbig hcO_bud hcl3_ge1
      hcl3_p1 hBhi hDm_le hDm3 hs1 hs2 hsrc hsrb hubb
    by_cases hdone : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, M, sr, Dm, B_hi, hM3, le_rfl, hbl, hcl, hDm1, hblex, hclex, hball, hcall,
        hbrng, hb0, hc0, hb1op, hcops, hcOgap, hc0gap, hc2inv, hbd2, hBhi,
        hDm3, hDm_le, hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hubb, hdone⟩
    · push Not at hdone
      rcases hdone with ⟨hover, hMne3⟩
      have hM4 : 4 ≤ M := by clear * - hM3 hMne3; omega
      have hbpw := s5Lex_to_deg_pw hblex
      have hcpw := s5Lex_to_deg_pw hclex
      rcases s5_list_432_counts hbpw hbrng with ⟨hbtot, hbsum2, hb4g, hb3g, hb2g⟩
      let k := (b.filter (fun z => decide (z.deg = 4))).length
      let m := (b.filter (fun z => decide (z.deg = 3))).length
      have hbs2_eq : 2 * k + m = 1 + sr + c₁ := by
        have h1 := list_sum_sub2_items b (fun it hit => (hball it hit).1)
        dsimp only [k, m]; clear * - h1 hbsum2 hs1 hbl; omega
      have hcr_ge3 : (c.filter (fun z => decide (3 ≤ z.deg))).length ≥ k + m := by
        by_cases hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
        · have hall3 := hcge4_all3 hc4
          have hflt : c.filter (fun z => decide (3 ≤ z.deg)) = c :=
            List.filter_eq_self.mpr (fun z hz => by simp [hall3 z hz])
          rw [hflt, hcl]; dsimp only [k, m]; clear * - hbtot hbl; omega
        · have hcrng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => by
            refine ⟨(hcall it hit).1, ?_⟩
            rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
            cases i with
            | zero => clear * - hc4; omega
            | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc4; omega
          rcases s5_list_32_counts hcpw hcrng with ⟨_, hcsum2, _, _⟩
          have hcs2_eq : (c.filter (fun z => decide (z.deg = 3))).length = 1 + sr + b₁ := by
            have h1 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
            clear * - h1 hcsum2 hs1 hs2 hcl; omega
          have heq_f : c.filter (fun z => decide (3 ≤ z.deg)) = c.filter (fun z => decide (z.deg = 3)) :=
            List.filter_congr (fun z hz => by have := hcrng z hz; simp; clear * - this; omega)
          rw [heq_f, hcs2_eq]
          have hkm_le_sr : k + m ≤ sr := by
            by_contra hgt
            have hdcap_ge : sr ≤ s5DcapAll b c := by
              dsimp only [s5DcapAll, s5DcapInt]
              have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
                  ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
                    (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
                rw [← List.sum_ofFn]; congr 1
                apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
              rw [hzip]
              have hge : ∑ i : Fin (M - 1), (if i.val + 1 < min (k + m) (1 + sr + b₁) then 1 else 0) ≤
                  ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
                    (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) :=
                Finset.sum_le_sum (fun i _ => by
                  by_cases hlt : i.val + 1 < min (k + m) (1 + sr + b₁)
                  · simp only [hlt, ↓reduceIte]
                    have hci : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = 3 :=
                      (s5_list_32_counts hcpw hcrng).2.2.1 (i.val + 1) (by clear * - i hcl; omega)
                        (by rw [hcs2_eq]; clear * - hlt; omega)
                    have hbi : 3 ≤ (b[i.val + 1]'(by clear * - i hbl; omega)).deg := by
                      by_cases h4 : i.val + 1 < k
                      · rw [hb4g (i.val + 1) (by clear * - i hbl; omega) h4]; omega
                      · rw [hb3g (i.val + 1) (by clear * - i hbl; omega) (by clear * - h4; omega) (by clear * - hlt; omega)]
                    clear * - hci hbi; omega
                  · simp [hlt])
              have hmin_eq : min (k + m) (1 + sr + b₁) ≥ sr + 1 := by clear * - hgt hb1; omega
              have hsr1_le : sr + 1 ≤ M := by
                have h1 : k + m ≤ M := by dsimp only [k, m]; clear * - hbtot hbl; omega
                have h2 : 1 + sr + b₁ ≤ M := by
                  have := List.length_filter_le (fun z : S5Item => decide (z.deg = 3)) c
                  clear * - this hcs2_eq hcl; omega
                clear * - h1 h2 hmin_eq; omega
              have hcard : sr ≤ ∑ i : Fin (M - 1), (if i.val + 1 < min (k + m) (1 + sr + b₁) then 1 else 0) := by
                rw [Finset.sum_boole, Nat.cast_id]
                have hsub : (Finset.univ.filter (fun i : Fin (M - 1) => i.val < sr)).card ≤
                    (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < min (k + m) (1 + sr + b₁))).card :=
                  Finset.card_le_card (fun i hi => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; clear * - hi hmin_eq; omega)
                have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val < sr)).card = (Finset.range sr).card :=
                  Finset.card_bij (fun i _ => i.val) (fun i hi => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi)
                    (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
                      have hn' := Finset.mem_range.mp hn
                      exact ⟨⟨n, by clear * - hn' hsr1_le; omega⟩, by simp [hn'], rfl⟩)
                rw [hbij, Finset.card_range] at hsub; exact hsub
              clear * - hge hcard; omega
            clear * - hdcap_ge hover; omega
          clear * - hkm_le_sr hb1; omega
      have hkm_le_sr : k + m - 1 ≤ s5DcapAll b c := by
        dsimp only [s5DcapAll, s5DcapInt]
        have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
            ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
              (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
        rw [hzip]
        have hge3_take : ∀ i (hi : i < M), i < (c.filter (fun z => decide (3 ≤ z.deg))).length →
            3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi hlt => by
          by_contra hlt3
          have h2 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 2 := by clear * - hlt3; omega
          have hsp : c = c.take i ++ c.drop i := (List.take_append_drop i c).symm
          have hdrop : (c.drop i).filter (fun z => decide (3 ≤ z.deg)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz => by
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              simp only [List.getElem_drop, decide_eq_true_eq]
              cases j with
              | zero => simp; clear * - h2; omega
              | succ r =>
                have := list_pairwise_ge_getElem hcpw (i := i) (j := i + (r + 1)) (by omega)
                  (by simp [hcl] at hj; clear * - hj hcl; omega)
                clear * - this h2; omega)
          have hle : (c.filter (fun z => decide (3 ≤ z.deg))).length ≤ i := by
            conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
            have := List.length_filter_le (fun z : S5Item => decide (3 ≤ z.deg)) (c.take i)
            rw [List.length_take] at this; clear * - this; omega
          clear * - hle hlt; omega
        have hkm_le_M : k + m ≤ M := by dsimp only [k, m]; clear * - hbtot hbl; omega
        have hge : ∑ i : Fin (M - 1), (if i.val + 1 < k + m then 1 else 0) ≤
            ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
              (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) :=
          Finset.sum_le_sum (fun i _ => by
            by_cases hlt : i.val + 1 < k + m
            · simp only [hlt, ↓reduceIte]
              have hci : 3 ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg :=
                hge3_take (i.val + 1) (by clear * - i; omega) (by clear * - hlt hcr_ge3; omega)
              have hbi : 3 ≤ (b[i.val + 1]'(by clear * - i hbl; omega)).deg := by
                by_cases h4 : i.val + 1 < k
                · rw [hb4g (i.val + 1) (by clear * - i hbl; omega) h4]; omega
                · rw [hb3g (i.val + 1) (by clear * - i hbl; omega) (by clear * - h4; omega) hlt]
              clear * - hci hbi; omega
            · simp [hlt])
        have hkm_pos : 1 ≤ k + m := by
          have : b[0]'(by clear * - hM4 hbl; omega) ∈ b.filter (fun z => decide (3 ≤ z.deg)) :=
            List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hb0]⟩
          have h1 : (b.filter (fun z => decide (3 ≤ z.deg))).length = k + m := by
            dsimp only [k, m]; clear * - hbrng; induction b with
            | nil => simp
            | cons a tl ih =>
              have ha := hbrng a (by simp); have htl := ih (fun z hz => hbrng z (by simp [hz]))
              rcases (show a.deg = 4 ∨ a.deg = 3 ∨ a.deg = 2 by clear * - ha; omega) with h4 | h3 | h2
              · simp [h4]; clear * - htl; omega
              · simp [h3]; clear * - htl; omega
              · simp [h2]; clear * - htl; omega
          have hpos := List.length_pos_iff_exists_mem.mpr ⟨_, this⟩
          clear * - h1 hpos; omega
        have hcard : ∑ i : Fin (M - 1), (if i.val + 1 < k + m then 1 else 0) = k + m - 1 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < k + m)).card =
              (Finset.range (k + m - 1)).card :=
            Finset.card_bij (fun i _ => i.val) (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact Finset.mem_range.mpr (by clear * - hi hkm_pos; omega))
              (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
                have hn' := Finset.mem_range.mp hn
                exact ⟨⟨n, by clear * - hn' hkm_le_M; omega⟩,
                  by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' hkm_pos; omega, rfl⟩)
          rw [hbij, Finset.card_range]
        clear * - hge hcard; omega
      have hc1_lt_k : c₁ < k := by clear * - hbs2_eq hkm_le_sr hover; omega
      have hk2 : 2 ≤ k := by clear * - hc1 hc1_lt_k; omega
      have hsr_ge2 : 2 ≤ sr := by clear * - hbs2_eq hc1_lt_k hc1; omega
      let jb := k - 1
      have hjbM : jb < M := by dsimp only [jb, k]; have := List.length_filter_le (fun z : S5Item => decide (z.deg = 4)) b; clear * - this hbl hk2; omega
      have hjb_pos : 0 < jb := by dsimp only [jb]; clear * - hk2; omega
      have hjb_deg : (b[jb]'(by clear * - hjbM hbl; omega)).deg = 4 :=
        hb4g jb (by clear * - hjbM hbl; omega) (by dsimp only [jb, k]; clear * - hk2; omega)
      have hb0_deg : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4 :=
        hb4g 0 (by clear * - hM4 hbl; omega) (by clear * - hk2; omega)
      let bj := b[jb]'(by clear * - hjbM hbl; omega)
      have hbj_deg : bj.deg = 4 := hjb_deg
      have hbj_u1_eq : bj.dF = bj.u1 := (s5Item_u1_only_O0 bj (hb1op _ (List.getElem_mem _))).2.symm
      have hbj_le4 : ∀ i (hi : i < M), i < jb → bj.u1 ≤ (b[i]'(by clear * - hi hbl; omega)).u1 := fun i hi hilt => by
        have hdi : (b[i]'(by clear * - hi hbl; omega)).deg = 4 := hb4g i (by clear * - hi hbl; omega) (by change i < k - 1 at hilt; clear * - hilt; omega)
        have hrel := List.pairwise_iff_getElem.mp hblex i jb (by clear * - hi hbl; omega) (by clear * - hjbM hbl; omega) hilt
        have hui : (b[i]'(by clear * - hi hbl; omega)).dF = (b[i]'(by clear * - hi hbl; omega)).u1 :=
          (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
        dsimp only [s5LexItems] at hrel
        change (b[i]'(by clear * - hi hbl; omega)).deg > bj.deg ∨
          ((b[i]'(by clear * - hi hbl; omega)).deg = bj.deg ∧ (b[i]'(by clear * - hi hbl; omega)).dF ≥ bj.dF) at hrel
        clear * - hrel hdi hbj_deg hui hbj_u1_eq; omega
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
            · exact ⟨hb0_deg, by change b₁ ≤ (b[0]'(by clear * - hM4 hbl; omega)).u1; clear * - h0u hge; omega⟩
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
      -- Choose (hc, jc) in c: jc is always a clean (3, ops = []); hc is last max-deg in Phase 1,
      -- or a (3, O = 0) item != 0, != jc (preferring dirty) in Phase 2.
      have hpick_c : ∃ hc jc, ∃ hhcM : hc < M, ∃ hjcM : jc < M, jc ≠ hc ∧
          ((c)[jc]'(by clear * - hjcM hcl; omega)).deg = 3 ∧
          ((c)[jc]'(by clear * - hjcM hcl; omega)).ops = [] ∧
          3 ≤ ((c)[hc]'(by clear * - hhcM hcl; omega)).deg ∧
          (3 ≤ ((c)[hc]'(by clear * - hhcM hcl; omega)).deg - 1 ∨
            ∃ kc, ∃ hkcM : kc < M, kc ≠ hc ∧ kc ≠ jc ∧ 3 ≤ ((c)[kc]'(by clear * - hkcM hcl; omega)).deg) ∧
          (4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg →
            ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
            (hc = 0 ∨ ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF)) ∧
          (((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 →
            hc ≠ 0 ∧ jc ≠ 0 ∧ s5ItemO ((c)[hc]'(by clear * - hhcM hcl; omega)) = 0 ∧
            ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = 3 ∧
            (((c)[hc]'(by clear * - hhcM hcl; omega)).ops = [] →
              (k - c₁ - 1) + 1 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length - 2)) := by
        have hcl_pos : 0 < (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
          clear * - hcl3_ge1 hc1_lt_k; omega
        by_cases hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
        · let D := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
          let sD := Finset.univ.filter (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg = D)
          have hsD_ne : sD.Nonempty := ⟨⟨0, by clear * - hM4; omega⟩, by simp [sD, D]⟩
          let hc_fin := sD.max' hsD_ne
          have hhc_deg : ((c)[hc_fin.val]'(by clear * - hc_fin hcl; omega)).deg = D :=
            (Finset.mem_filter.mp (Finset.max'_mem sD hsD_ne)).2
          rcases List.length_pos_iff_exists_mem.mp hcl_pos with ⟨z_cl, hz_cl⟩
          have hz_p := List.mem_filter.mp hz_cl; simp only [decide_eq_true_eq] at hz_p
          rcases List.getElem_of_mem hz_p.1 with ⟨jc, hjc, rfl⟩
          have hjc_ne : jc ≠ hc_fin.val := fun h => by
            subst h; have := hz_p.2.1; clear * - this hhc_deg hc4; omega
          exact ⟨hc_fin.val, jc, hc_fin.isLt, by clear * - hjc hcl; omega, hjc_ne, hz_p.2.1, hz_p.2.2,
            by clear * - hhc_deg hc4; omega, Or.inl (by clear * - hhc_deg hc4; omega),
            fun _ => ⟨hhc_deg, Or.inr le_rfl⟩, fun h3 => by clear * - h3 hc4; omega⟩
        · have hc0_3 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 := by clear * - hc0 hc4; omega
          have hcrng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => by
            refine ⟨(hcall it hit).1, ?_⟩
            rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
            cases i with
            | zero => clear * - hc0_3; omega
            | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0_3; omega
          have hc4_zero : (c.filter (fun z => decide (4 ≤ z.deg))).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro z hz; have := (hcrng z hz).2; simp; clear * - this; omega
          have hnO3_le : (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ≤ b₁ + c₁ - 2 := by
            rw [hc4_zero] at hcO_bud; clear * - hcO_bud; omega
          rcases s5_list_32_counts hcpw hcrng with ⟨_, hcsum2, _, _⟩
          have hr3_eq : (c.filter (fun z => decide (z.deg = 3))).length = 1 + sr + b₁ := by
            have h1 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
            clear * - h1 hcsum2 hs1 hs2 hcl; omega
          have hrO0_ge : 2 * (k - c₁) + 2 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by
            have hsp : (c.filter (fun z => decide (z.deg = 3))).length =
                (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length +
                (c.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length := by
              clear * - ; induction c with
              | nil => simp
              | cons a tl ih =>
                by_cases hd : a.deg = 3
                · by_cases hO : s5ItemO a = 0
                  · have ht1 : a.deg = 3 ∧ s5ItemO a = 0 := ⟨hd, hO⟩
                    have hf2 : ¬ (a.deg = 3 ∧ 0 < s5ItemO a) := fun h => by clear * - h hO; omega
                    simp only [List.filter_cons, decide_eq_true hd, decide_eq_true ht1, decide_eq_false hf2,
                      Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    clear * - ih; omega
                  · have hf1 : ¬ (a.deg = 3 ∧ s5ItemO a = 0) := fun h => hO h.2
                    have ht2 : a.deg = 3 ∧ 0 < s5ItemO a := ⟨hd, by clear * - hO; omega⟩
                    simp only [List.filter_cons, decide_eq_true hd, decide_eq_false hf1, decide_eq_true ht2,
                      Bool.false_eq_true, ↓reduceIte, List.length_cons]
                    clear * - ih; omega
                · have hf1 : ¬ (a.deg = 3 ∧ s5ItemO a = 0) := fun h => hd h.1
                  have hf2 : ¬ (a.deg = 3 ∧ 0 < s5ItemO a) := fun h => hd h.1
                  simp only [List.filter_cons, decide_eq_false hd, decide_eq_false hf1, decide_eq_false hf2,
                    Bool.false_eq_true, ↓reduceIte]
                  clear * - ih; omega
            clear * - hsp hr3_eq hnO3_le hbs2_eq hc1_lt_k hb1 hc1; omega
          let s_cl := Finset.univ.filter (fun i : Fin M =>
            ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).ops = [])
          have hs_cl_card : s_cl.card = (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
            have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
              apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
            conv_rhs => rw [hmap, List.filter_map]
            rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            congr 1; ext i; simp [s_cl, Function.comp]
          have hs_cl_ge2 : 2 ≤ s_cl.card := by rw [hs_cl_card]; clear * - hcl3_ge1 hc1_lt_k; omega
          have hex_jc : ∃ jc : Fin M, jc ∈ s_cl ∧ jc.val ≠ 0 := by
            by_contra hno; push Not at hno
            have hsub : s_cl ⊆ {⟨0, by clear * - hM4; omega⟩} := fun i hi => by
              simp [Fin.ext_iff, hno i hi]
            have := Finset.card_le_card hsub; simp at this; clear * - this hs_cl_ge2; omega
          rcases hex_jc with ⟨jc_fin, hjc_mem, hjc_ne0⟩
          have hjc_p := (Finset.mem_filter.mp hjc_mem).2
          let s_dO0 := Finset.univ.filter (fun i : Fin M =>
            i.val ≠ 0 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 ∧
            s5ItemO ((c)[i.val]'(by clear * - i hcl; omega)) = 0 ∧
            ((c)[i.val]'(by clear * - i hcl; omega)).ops ≠ [])
          by_cases hd_ne : s_dO0.Nonempty
          · rcases hd_ne with ⟨hc_fin, hhc_mem⟩
            have hhc_p := (Finset.mem_filter.mp hhc_mem).2
            have hjc_ne : jc_fin.val ≠ hc_fin.val := fun h => by
              have hEq : jc_fin = hc_fin := Fin.ext h; subst hEq; exact hhc_p.2.2.2 hjc_p.2
            exact ⟨hc_fin.val, jc_fin.val, hc_fin.isLt, jc_fin.isLt, hjc_ne, hjc_p.1, hjc_p.2,
              by clear * - hhc_p; omega,
              Or.inr ⟨0, by clear * - hM4; omega, hhc_p.1.symm, hjc_ne0.symm, by clear * - hc0_3; omega⟩,
              fun h4 => by clear * - h4 hc0_3; omega,
              fun _ => ⟨hhc_p.1, hjc_ne0, hhc_p.2.2.1, hhc_p.2.1, fun hnil => absurd hnil hhc_p.2.2.2⟩⟩
          · have hno_d : ∀ i : Fin M, i.val ≠ 0 → ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 →
                s5ItemO ((c)[i.val]'(by clear * - i hcl; omega)) = 0 →
                ((c)[i.val]'(by clear * - i hcl; omega)).ops = [] := fun i hi0 hd3 hO0 => by
              by_contra hne
              exact hd_ne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hd3, hO0, hne⟩⟩
            have hs_cl_big : 2 * (k - c₁) + 1 ≤ s_cl.card := by
              let s_O0 := Finset.univ.filter (fun i : Fin M =>
                ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 ∧ s5ItemO ((c)[i.val]'(by clear * - i hcl; omega)) = 0)
              have hs_O0_card : s_O0.card = (c.filter (fun z => decide (z.deg = 3 ∧ s5ItemO z = 0))).length := by
                have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
                  apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
                conv_rhs => rw [hmap, List.filter_map]
                rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                congr 1; ext i; simp [s_O0, Function.comp]
              have hsub : s_O0.erase ⟨0, by clear * - hM4; omega⟩ ⊆ s_cl := fun i hi => by
                have h1 := Finset.mem_erase.mp hi
                have h2 := (Finset.mem_filter.mp h1.2).2
                have hi0 : i.val ≠ 0 := fun h => h1.1 (Fin.ext h)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, hno_d i hi0 h2.1 h2.2⟩
              have hcard := Finset.card_le_card hsub
              have her : s_O0.card - 1 ≤ (s_O0.erase ⟨0, by clear * - hM4; omega⟩).card := Finset.pred_card_le_card_erase
              rw [hs_O0_card] at her; clear * - hcard her hrO0_ge; omega
            have hs_cl_ge3 : 3 ≤ s_cl.card := by clear * - hs_cl_big hc1_lt_k; omega
            have hex_hc : ∃ hc : Fin M, hc ∈ s_cl ∧ hc.val ≠ 0 ∧ hc.val ≠ jc_fin.val := by
              by_contra hno; push Not at hno
              have hsub : s_cl ⊆ {⟨0, by clear * - hM4; omega⟩, jc_fin} := fun i hi => by
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                by_cases h0 : i.val = 0; exact Or.inl h0; exact Or.inr (hno i hi h0)
              have := Finset.card_le_card hsub
              have hle2 : ({⟨0, by clear * - hM4; omega⟩, jc_fin} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
              clear * - this hle2 hs_cl_ge3; omega
            rcases hex_hc with ⟨hc_fin, hhc_mem, hhc_ne0, hhc_nejc⟩
            have hhc_p := (Finset.mem_filter.mp hhc_mem).2
            exact ⟨hc_fin.val, jc_fin.val, hc_fin.isLt, jc_fin.isLt, hhc_nejc.symm, hjc_p.1, hjc_p.2,
              by clear * - hhc_p; omega,
              Or.inr ⟨0, by clear * - hM4; omega, hhc_ne0.symm, hjc_ne0.symm, by clear * - hc0_3; omega⟩,
              fun h4 => by clear * - h4 hc0_3; omega,
              fun _ => ⟨hhc_ne0, hjc_ne0, by simp [s5ItemO, hhc_p.2], hhc_p.1,
                fun _ => by rw [← hs_cl_card]; clear * - hs_cl_big hc1_lt_k; omega⟩⟩
      rcases hpick_c with ⟨hc, jc, hhcM, hjcM, hjc_ne, hjc_deg, hjc_nil, hhc_ge3, hc_keep3, hp1_hc, hp2_hc⟩
      rcases s5_pk_step_pairC_host b c hM4 hbl hcl hball hcall hjbM hhcM hjcM hjc_ne
          ⟨0, by clear * - hM4; omega, hjb_pos.ne, by clear * - hb0_deg; omega⟩
          (hc_keep3.imp (fun h => by clear * - h hjb_deg hjc_deg; omega) id)
          (by clear * - hjb_deg hjc_deg; omega) (by clear * - hjb_deg hjc_deg hhc_ge3; omega)
          (by clear * - hjb_deg hsr_ge2; omega) hs1 hs2 hsrc hsrb with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
         hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
      let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
      let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
      have hcj_deg : cj.deg = 3 := hjc_deg
      have hc0_ge3 : 3 ≤ c0.deg := hhc_ge3
      have hc0_eq_p1 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg → c0.deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg :=
        fun h => (hp1_hc h).1
      have hc0_p2 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 →
          hc ≠ 0 ∧ jc ≠ 0 ∧ s5ItemO c0 = 0 ∧ c0.deg = 3 ∧
          (c0.ops = [] → (k - c₁ - 1) + 1 ≤ (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length - 2) := hp2_hc
      let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
      let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
      have hcj_dF0 : cj.dF = 0 := by simp [cj, S5Item.dF, hjc_nil, s5OpsDF]
      have hop_df : s5OpDF op = 2 + bj.u1 := by
        dsimp only [op, s5OpDF]; change 2 + bj.dF + cj.dF = 2 + bj.u1; clear * - hbj_u1_eq hcj_dF0; omega
      have hc0'_deg : c0'.deg = c0.deg - 1 := by dsimp only [c0']; clear * - hbj_deg hcj_deg; omega
      have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
        have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
      have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
        have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hc_in
        · exact Or.inl rfl
        · exact Or.inr (Multiset.mem_coe.mp hc_in)
      have hbn_pw := s5Lex_to_deg_pw hbnlex
      have hcn_pw := s5Lex_to_deg_pw hcnlex
      have hbn_rng : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => hbrng it (hbn_sub it hit)
      have hbn_4 : (bn.filter (fun z => decide (z.deg = 4))).length = k - 1 := by
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 4)).card) hbn_eq
        change (Multiset.filter (fun z : S5Item => z.deg = 4) (bj ::ₘ (bn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => z.deg = 4) (b : Multiset S5Item)).card at h1
        simp only [Multiset.filter_cons, hbj_deg, ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
          Multiset.filter_coe, Multiset.coe_card] at h1
        dsimp only [k]; clear * - h1; omega
      have hbn_big : (bn.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤ 1 := by
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 4 ∧ b₁ ≤ z.u1)).card) hbn_eq
        simp only [Multiset.filter_coe, Multiset.coe_card] at h1
        have hle : (bn.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length ≤
            (b.filter (fun z => decide (z.deg = 4 ∧ b₁ ≤ z.u1))).length := by
          rw [← h1]; simp only [Multiset.filter_cons]; split_ifs <;> simp
        exact le_trans hle hbig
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
                congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
              rw [h1]
              have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega) = b[0]'(by clear * - hM4 hbl; omega)) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hi with rfl | rfl; exact rfl; exact he.symm
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; exact hjb_pos.ne (congrArg Fin.val h))] at hc; exact hc
            exact List.count_pos_iff.mp (by rw [if_pos he] at hcnt; clear * - hcnt hge2; omega)
          · have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
            rw [if_neg he] at hcnt; exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
        have hbn0_4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 :=
          (s5_list_432_counts hbn_pw hbn_rng).2.2.1 0 (by clear * - hM4 hbnl; omega) (by rw [hbn_4]; clear * - hk2; omega)
        rcases List.getElem_of_mem hmem0 with ⟨k0, hk0, hk0_eq⟩
        have hle1 : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
          cases k0 with | zero => rw [hk0_eq] | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hk0 (by omega)
            rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hbn0_4 hb0_deg; omega
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k1, hk1, hk1_eq⟩
        have hle2 : (bn[0]'(by clear * - hM4 hbnl; omega)).dF ≤ (b[0]'(by clear * - hM4 hbl; omega)).dF := by
          cases k1 with | zero => rw [hk1_eq] | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hblex 0 (j + 1) (by clear * - hM4 hbl; omega) hk1 (by omega)
            rw [hk1_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hbn0_4 hb0_deg; omega
        clear * - hle1 hle2; omega
      have hcn0_le : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
        · rw [h, hc0'_deg]; rcases List.getElem_of_mem (List.getElem_mem (l := c) (n := hc) (by clear * - hhcM hcl; omega)) with ⟨i, hi, heq⟩
          have hle : c0.deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            cases hc with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hhcM hcl; omega)
          clear * - hle; omega
        · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
          rw [← heq]; cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
      have hbn_last_ge : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
        rw [← heq]; by_cases he : i = M - 1; subst he; exact le_rfl
        exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbl; omega) (by clear * - hM4 hbl; omega)
      have hc0'_O_eq : s5ItemO c0' = 2 + bj.u1 + s5ItemO c0 := by
        have hge2 : 2 ≤ s5OpDF op := by clear * - hop_df; omega
        have h1 := s5ItemO_cons_of_ge2 (c0.deg - (bj.deg - cj.deg)) op c0.ops hge2
        change s5ItemO ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩ = 2 + bj.u1 + s5ItemO c0
        rw [h1, hop_df]; rfl
      have hc0'_O_pos : 0 < s5ItemO c0' := by rw [hc0'_O_eq]; clear * -; omega
      have hcO_bud' : (cn.filter (fun z => decide (4 ≤ z.deg))).length +
          (cn.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length ≤ b₁ + c₁ - 2 := by
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => 4 ≤ z.deg)).card) hcn_eq
        have h2 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 3 ∧ 0 < s5ItemO z)).card) hcn_eq
        change (Multiset.filter (fun z : S5Item => 4 ≤ z.deg) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => 4 ≤ z.deg) (c0' ::ₘ (c : Multiset S5Item))).card at h1
        change (Multiset.filter (fun z : S5Item => z.deg = 3 ∧ 0 < s5ItemO z) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => z.deg = 3 ∧ 0 < s5ItemO z) (c0' ::ₘ (c : Multiset S5Item))).card at h2
        have hcj_n4 : ¬ (4 ≤ cj.deg) := by clear * - hcj_deg; omega
        have hcj_O0 : ¬ (cj.deg = 3 ∧ 0 < s5ItemO cj) := by simp [cj, s5ItemO, hjc_nil]
        simp only [Multiset.filter_cons, hcj_n4, hcj_O0, ↓reduceIte, Multiset.card_add, Multiset.card_zero,
          Multiset.filter_coe, Multiset.coe_card] at h1 h2
        by_cases hc0_ge5 : 5 ≤ c0.deg
        · have hge4 : 4 ≤ c0.deg := by clear * - hc0_ge5; omega
          have hge4' : 4 ≤ c0'.deg := by clear * - hc0_ge5 hc0'_deg; omega
          have hne3 : ¬ (c0.deg = 3 ∧ 0 < s5ItemO c0) := by clear * - hc0_ge5; omega
          have hne3' : ¬ (c0'.deg = 3 ∧ 0 < s5ItemO c0') := by clear * - hc0_ge5 hc0'_deg; omega
          simp only [hge4, hge4', hne3, hne3', ↓reduceIte, Multiset.card_singleton, Multiset.card_zero] at h1 h2
          clear * - h1 h2 hcO_bud; omega
        · by_cases hc0_eq4 : c0.deg = 4
          · have hge4 : 4 ≤ c0.deg := by clear * - hc0_eq4; omega
            have hn4' : ¬ (4 ≤ c0'.deg) := by clear * - hc0_eq4 hc0'_deg; omega
            have hne3 : ¬ (c0.deg = 3 ∧ 0 < s5ItemO c0) := by clear * - hc0_eq4; omega
            have he3' : c0'.deg = 3 ∧ 0 < s5ItemO c0' := ⟨by clear * - hc0_eq4 hc0'_deg; omega, hc0'_O_pos⟩
            simp only [hge4, hn4', ↓reduceIte, Multiset.card_singleton, Multiset.card_zero] at h1
            simp only [hne3, he3', and_self, ↓reduceIte, Multiset.card_singleton, Multiset.card_zero] at h2
            clear * - h1 h2 hcO_bud; omega
          · have hc0_eq3 : c0.deg = 3 := by clear * - hc0_ge3 hc0_ge5 hc0_eq4; omega
            have hn4 : ¬ (4 ≤ c0.deg) := by clear * - hc0_eq3; omega
            have hn4' : ¬ (4 ≤ c0'.deg) := by clear * - hc0_eq3 hc0'_deg; omega
            have hn3' : ¬ (c0'.deg = 3 ∧ 0 < s5ItemO c0') := by clear * - hc0_eq3 hc0'_deg; omega
            simp only [hn4, hn4', ↓reduceIte, Multiset.card_zero] at h1
            simp only [hn3', ↓reduceIte, Multiset.card_zero] at h2
            split_ifs at h2
            · simp only [Multiset.card_singleton] at h2; clear * - h1 h2 hcO_bud; omega
            · simp only [Multiset.card_zero] at h2; clear * - h1 h2 hcO_bud; omega
      have hcl3_next : (cn.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length =
          (c.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length - 1 - (if c0.deg = 3 ∧ c0.ops = [] then 1 else 0) := by
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 3 ∧ z.ops = [])).card) hcn_eq
        change (Multiset.filter (fun z : S5Item => z.deg = 3 ∧ z.ops = []) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => z.deg = 3 ∧ z.ops = []) (c0' ::ₘ (c : Multiset S5Item))).card at h1
        have hcj_cl : cj.deg = 3 ∧ cj.ops = [] := ⟨hcj_deg, hjc_nil⟩
        have hc0'_ncl : ¬ (c0'.deg = 3 ∧ c0'.ops = []) := by simp [c0']
        simp only [Multiset.filter_cons, hcj_cl, hc0'_ncl, and_self, ↓reduceIte, Multiset.card_add,
          Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h1
        by_cases hc0cl : c0.deg = 3 ∧ c0.ops = []
        · rw [if_pos hc0cl]; simp only [hc0cl, and_self, ↓reduceIte, Multiset.card_singleton] at h1; clear * - h1; omega
        · rw [if_neg hc0cl]; simp only [hc0cl, ↓reduceIte, Multiset.card_zero] at h1; clear * - h1; omega
      have hcl3_ge1' : ((bn.filter (fun z => decide (z.deg = 4))).length - c₁) + 1 ≤
          (cn.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
        rw [hbn_4, hcl3_next]
        by_cases hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
        · have hc0_d4 : c0.deg ≠ 3 := by have := hc0_eq_p1 hc4; clear * - this hc4; omega
          have hncl : ¬ (c0.deg = 3 ∧ c0.ops = []) := fun h => hc0_d4 h.1
          simp only [hncl, ↓reduceIte]; have := hcl3_p1 hc4; dsimp only [k] at this ⊢; clear * - this hc1_lt_k; omega
        · have hc0_3 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 := by clear * - hc0 hc4; omega
          have hp2 := hc0_p2 hc0_3
          by_cases hnil : c0.ops = []
          · have hc0cl : c0.deg = 3 ∧ c0.ops = [] := ⟨hp2.2.2.2.1, hnil⟩
            rw [if_pos hc0cl]; have := hp2.2.2.2.2 hnil; dsimp only [k] at this ⊢; clear * - this hc1_lt_k; omega
          · have hncl : ¬ (c0.deg = 3 ∧ c0.ops = []) := fun h => hnil h.2
            rw [if_neg hncl]; dsimp only [k] at hcl3_ge1 ⊢; clear * - hcl3_ge1 hc1_lt_k; omega
      have hcl3_p1' : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg →
          ((bn.filter (fun z => decide (z.deg = 4))).length - c₁) + 3 ≤
            (cn.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := fun hc4' => by
        have hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := le_trans hc4' hcn0_le
        have hc0_d4 : c0.deg ≠ 3 := by have := hc0_eq_p1 hc4; clear * - this hc4; omega
        have hncl : ¬ (c0.deg = 3 ∧ c0.ops = []) := fun h => hc0_d4 h.1
        rw [hbn_4, hcl3_next]; rw [if_neg hncl]
        have := hcl3_p1 hc4; dsimp only [k] at this ⊢; clear * - this hc1_lt_k; omega
      have hcge4_all3' : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg → ∀ it ∈ cn, 3 ≤ it.deg := fun hc4' it hit => by
        have hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := le_trans hc4' hcn0_le
        rcases hcn_mem it hit with rfl | hin
        · have := hc0_eq_p1 hc4; clear * - this hc4 hc0'_deg; omega
        · exact hcge4_all3 hc4 it hin
      have hcn0_dF_ge : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 →
          ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := fun hc0_3 => by
        have hp2 := hc0_p2 hc0_3
        have hmem0 : (c)[0]'(by clear * - hM4 hcl; omega) ∈ cn := by
          have hcnt := congrArg (fun ms : Multiset S5Item => ms.count ((c)[0]'(by clear * - hM4 hcl; omega))) hcn_eq
          change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) =
            (c0' ::ₘ (c : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) at hcnt
          have hne_c0' : (c)[0]'(by clear * - hM4 hcl; omega) ≠ c0' := fun h => by
            have := congrArg S5Item.deg h; clear * - this hc0_3 hc0'_deg hp2; omega
          simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
          rw [if_neg hne_c0'] at hcnt
          have hcnt_c : (if (c)[0]'(by clear * - hM4 hcl; omega) = cj then 1 else 0) +
              (if (c)[0]'(by clear * - hM4 hcl; omega) = c0 then 1 else 0) < c.count ((c)[0]'(by clear * - hM4 hcl; omega)) := by
            have h1 : c.count ((c)[0]'(by clear * - hM4 hcl; omega)) =
                (Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega))).card := by
              have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
                apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
              generalize hx : (c)[0]'(by clear * - hM4 hcl; omega) = x
              conv_lhs => rw [hmap]
              rw [List.count_eq_length_filter, List.filter_map, List.length_map,
                ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
              congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
            rw [h1]
            by_cases h1e : (c)[0]'(by clear * - hM4 hcl; omega) = cj <;> by_cases h2e : (c)[0]'(by clear * - hM4 hcl; omega) = c0
            · have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨hc, hhcM⟩, ⟨jc, hjcM⟩} : Finset (Fin M)) ⊆
                  Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hi with rfl | rfl | rfl; exact rfl; exact h2e.symm; exact h1e.symm
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, hp2.1.symm, hp2.2.1.symm]),
                Finset.card_pair (by intro h; exact hjc_ne (congrArg Fin.val h).symm)] at hcard
              rw [if_pos h1e, if_pos h2e]; clear * - hcard; omega
            · have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨jc, hjcM⟩} : Finset (Fin M)) ⊆
                  Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hi with rfl | rfl; exact rfl; exact h1e.symm
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; exact hp2.2.1 (congrArg Fin.val h).symm)] at hcard
              rw [if_pos h1e, if_neg h2e]; clear * - hcard; omega
            · have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨hc, hhcM⟩} : Finset (Fin M)) ⊆
                  Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hi with rfl | rfl; exact rfl; exact h2e.symm
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; exact hp2.1 (congrArg Fin.val h).symm)] at hcard
              rw [if_neg h1e, if_pos h2e]; clear * - hcard; omega
            · have hpos : 0 < (Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega))).card :=
                Finset.card_pos.mpr ⟨⟨0, by clear * - hM4; omega⟩, by simp⟩
              rw [if_neg h1e, if_neg h2e]; clear * - hpos; omega
          exact List.count_pos_iff.mp (by clear * - hcnt hcnt_c; split_ifs at hcnt hcnt_c <;> omega)
        have hcn0_3 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 3 := by clear * - hcn0 hcn0_le hc0_3; omega
        rcases List.getElem_of_mem hmem0 with ⟨k0, hk0, hk0_eq⟩
        cases k0 with | zero => rw [hk0_eq] | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hk0 (by omega)
          rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hcn0_3 hc0_3; omega
      have hbd2' : ∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1 := fun z hz hzd2 => by
        rcases hbd2 z (hbn_sub z hz) hzd2 with h0 | ⟨w, hwer, hzw⟩
        · exact Or.inl h0
        · by_cases hwbj : w = bj
          · right; subst hwbj
            have hne : bn[0]'(by clear * - hM4 hbnl; omega) ≠ z := fun h => by
              have hd0 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 :=
                (s5_list_432_counts hbn_pw hbn_rng).2.2.1 0 (by clear * - hM4 hbnl; omega) (by rw [hbn_4]; clear * - hk2; omega)
              rw [h] at hd0; clear * - hd0 hzd2; omega
            have hbj_le0 := hbj_le4 0 (by clear * - hM4; omega) hjb_pos
            have hb0_u1 : (b[0]'(by clear * - hM4 hbl; omega)).dF = (b[0]'(by clear * - hM4 hbl; omega)).u1 :=
              (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
            exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), (List.mem_erase_of_ne hne).mpr (List.getElem_mem _),
              by rw [hbn_0_eq, hb0_u1]; clear * - hzw hbj_le0 hbj_u1_eq; omega⟩
          · right; refine ⟨w, ?_, hzw⟩
            have hne_bz : bj ≠ z := fun h => by rw [← h] at hzd2; clear * - hzd2 hbj_deg; omega
            have hms : (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) = ((b.erase z : List S5Item) : Multiset S5Item) := by
              have h1 := congrArg (fun ms : Multiset S5Item => ms.erase z) hbn_eq
              rw [Multiset.erase_cons_tail _ hne_bz, Multiset.coe_erase, Multiset.coe_erase] at h1; exact h1
            have hwm : w ∈ (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) := by rw [hms]; exact Multiset.mem_coe.mpr hwer
            rcases Multiset.mem_cons.mp hwm with rfl | hw'; exact absurd rfl hwbj; exact Multiset.mem_coe.mp hw'
      let Dm1 := max Dm (2 + bj.u1)
      let B_hi1 := max B_hi bj.u1
      have hhubb' : 3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ := by
        have hbn_eq' : (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) := hbn_eq
        have hdf_b := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hbn_eq'
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdf_b
        dsimp only [s5ItemsDF] at hubb ⊢; clear * - hubb hdf_b hbj_deg hsr_ge2; omega
      have hBhi1 : ∀ it ∈ bn, it.deg = 4 → B_hi1 ≤ it.u1 := fun it hit hd4 => by
        dsimp only [B_hi1]; apply max_le (hBhi it (hbn_sub it hit) hd4)
        by_cases he : it = bj
        · subst he; exact le_rfl
        · rcases List.getElem_of_mem (hbn_sub it hit) with ⟨idx, hidx, rfl⟩
          by_cases hlt : idx < jb
          · exact hbj_le4 idx (by clear * - hidx hbl; omega) hlt
          · have hidx_lt : idx < k := by
              by_contra hge
              have hd_le3 : (b[idx]'hidx).deg ≤ 3 := by
                by_cases h3 : idx < k + m
                · have := hb3g idx hidx (by clear * - hge; omega) h3; clear * - this; omega
                · have := hb2g idx hidx (by clear * - h3; omega); clear * - this; omega
              clear * - hd4 hd_le3; omega
            have hkeq : idx = jb := by dsimp only [jb] at hlt ⊢; clear * - hlt hidx_lt; omega
            exact absurd (by subst hkeq; rfl) he
      have hDm3' : 3 ≤ Dm1 → B_hi1 + 1 ≤ b₁ ∧ ∃ y ∈ cn, Dm1 ≤ s5ItemO y := fun h3 => by
        dsimp only [Dm1, B_hi1] at h3 ⊢
        by_cases hle : Dm ≤ 2 + bj.u1
        · have hmax : max Dm (2 + bj.u1) = 2 + bj.u1 := max_eq_right hle
          have hB_old : B_hi + 1 ≤ b₁ := by
            by_cases h3old : 3 ≤ Dm
            · exact (hDm3 h3old).1
            · by_cases hb0z : B_hi = 0
              · clear * - hb0z hb1; omega
              · have hbj_ge := hBhi bj (List.getElem_mem _) hjb_deg; clear * - hbj_ge hbj_lt_b1; omega
          exact ⟨by clear * - hB_old hbj_lt_b1; omega, c0', hc0'_in, by rw [hc0'_O_eq, hmax]; omega⟩
        · have hmax : max Dm (2 + bj.u1) = Dm := max_eq_left (by clear * - hle; omega)
          have h3old : 3 ≤ Dm := by clear * - h3 hmax; omega
          rcases hDm3 h3old with ⟨hB_old, y, hy_in, hy_O⟩
          by_cases hyc0 : y = c0
          · subst hyc0; exact ⟨by clear * - hB_old hbj_lt_b1; omega, c0', hc0'_in, by rw [hc0'_O_eq, hmax]; clear * - hy_O; omega⟩
          · have hne_cj : y ≠ cj := fun h => by
              rw [h] at hy_O; have : s5ItemO cj = 0 := by simp [cj, s5ItemO, hjc_nil]
              clear * - this hy_O h3old; omega
            have hy_cn : y ∈ cn := by
              have hcnt := congrArg (fun ms : Multiset S5Item => ms.count y) hcn_eq
              change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count y =
                (c0' ::ₘ (c : Multiset S5Item)).count y at hcnt
              simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
              rw [if_neg hne_cj, if_neg hyc0] at hcnt
              have hpos : 0 < c.count y := List.count_pos_iff.mpr hy_in
              exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
            exact ⟨by clear * - hB_old hbj_lt_b1; omega, y, hy_cn, by rw [hmax]; exact hy_O⟩
      have hcOgap' : ∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg → (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + 2 := fun it hit hOpos h3 => by
        rcases hcn_mem it hit with rfl | hin
        · by_cases hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
          · have := hc0_eq_p1 hc4; clear * - this hcn0_le hc0'_deg; omega
          · clear * - hc4 hcn0_le h3; omega
        · exact le_trans hcn0_le (hcOgap it hin hOpos h3)
      have hc0gap' : ∀ it ∈ cn, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg →
          (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := fun it hit hne hO0 h3 => by
        rcases hcn_mem it hit with rfl | hin
        · exfalso; clear * - hc0'_O_pos hO0; omega
        · exact le_trans hcn0_le (le_trans (hc0gap it hin hne hO0 h3) (by clear * - hbn_last_ge; omega))
      have hc2inv' : ∀ it ∈ cn, it.deg = 2 → s5ItemO it ≤ Dm1 ∧ it.u1 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := fun it hit hd2 => by
        have hc0_3 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 3 := by
          by_contra hne3; have hc4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by clear * - hc0 hne3; omega
          have hall3 := hcge4_all3 hc4
          rcases hcn_mem it hit with rfl | hin
          · have := hc0_eq_p1 hc4; clear * - this hc4 hc0'_deg hd2; omega
          · have := hall3 it hin; clear * - this hd2; omega
        have hdF_ge := hcn0_dF_ge hc0_3
        rcases hcn_mem it hit with rfl | hin
        · have hp2 := hc0_p2 hc0_3
          have hrel := List.pairwise_iff_getElem.mp hclex 0 hc (by clear * - hM4 hcl; omega) (by clear * - hhcM hcl; omega)
            (Nat.pos_of_ne_zero hp2.1)
          have hc0_u1_le : c0.u1 ≤ c0.dF := by
            have := s5Item_dF_eq_u1_add_O c0 (fun q hq => (hcops _ (List.getElem_mem _) q hq).1); clear * - this; omega
          have hc0'_u1 : c0'.u1 = c0.u1 := by
            have h1 : s5OpDF op ≠ 1 := by clear * - hop_df; omega
            simp [c0', S5Item.u1, s5ItemU1, h1]
          dsimp only [s5LexItems] at hrel
          change ((c)[0]'(by clear * - hM4 hcl; omega)).deg > c0.deg ∨
            (((c)[0]'(by clear * - hM4 hcl; omega)).deg = c0.deg ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≥ c0.dF) at hrel
          exact ⟨by rw [hc0'_O_eq, hp2.2.2.1]; dsimp only [Dm1]; clear * -; omega,
            by rw [hc0'_u1]; clear * - hc0_u1_le hrel hc0_3 hp2 hdF_ge; omega⟩
        · have h1 := hc2inv it hin hd2
          exact ⟨le_trans h1.1 (le_max_left _ _), le_trans h1.2 hdF_ge⟩
      rcases ih (M := M - 1) (sr := sr - (bj.deg - 2)) (Dm := Dm1) (B_hi := B_hi1) bn cn
          (by clear * - hMle; omega) (by clear * - hM4; omega) hb1 hc1 (le_trans hDm1 (le_max_left _ _))
          hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn_rng
          ((s5_list_432_counts hbn_pw hbn_rng).2.2.1 0 (by clear * - hM4 hbnl; omega) (by rw [hbn_4]; clear * - hk2; omega)) hcn0
          (fun it hit => hb1op it (hbn_sub it hit))
          (fun it hit q hq => by
            rcases hcn_mem it hit with rfl | hin
            · rcases List.mem_cons.mp hq with rfl | hrest
              · exact ⟨by clear * - hop_df; omega, le_trans (by clear * - hop_df; omega) (le_max_right _ _)⟩
              · have := hcops c0 (List.getElem_mem _) q hrest; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩
            · have := hcops it hin q hq; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩)
          hcOgap' hc0gap' hc2inv' hcge4_all3' hbd2' hbn_big hcO_bud' hcl3_ge1' hcl3_p1' hBhi1
          (by dsimp only [Dm1, B_hi1]; clear * - hDm_le; omega) hDm3'
          hs1' hs2' hsrc' hsrb' hhubb' with
        ⟨bf, cf, M', srf, Dm', B_hi', hM3', hM'le, hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
         hbfrng', hbf0', hcf0', hbf1', hcfops', hcfOgap', hcf0gap', hcf2inv', hbfd2', hBhi', hDm3'',
         hDm_le', hs1'', hs2'', hwm'', hcm'', hds'', hdf'', hsrc'', hsrb'', hubb'', hdone'⟩
      have hM'le' : M' ≤ M := by clear * - hM'le; omega
      have hwm_f := hwm''.trans hwm'
      have hcm_f := hcm''.trans hcm'
      have hds_f := hds''.trans hds'
      have hdf_f := hdf''.trans hdf'
      exact ⟨bf, cf, M', srf, Dm', B_hi', hM3', hM'le', hbfl', hcfl', hDm1', hbflex', hcflex',
        hbfall', hcfall', hbfrng', hbf0', hcf0', hbf1', hcfops', hcfOgap', hcf0gap', hcf2inv', hbfd2', hBhi',
        hDm3'', hDm_le', hs1'', hs2'', hwm_f, hcm_f, hds_f, hdf_f, hsrc'', hsrb'', hubb'', hdone'⟩



private lemma s5_F3A_b3_cge5_loop :
    ∀ (steps : ℕ) {M b₁ c₁ sr Dm B_hi : ℕ} (b c : List S5Item),
      M ≤ steps → (hM3 : 3 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 3) → ((b[0]'(by clear * - hM3 hbl; omega)).deg = 3) →
      (4 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧ ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + 2) →
      (∀ it ∈ c, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg →
        ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (∀ z ∈ c, z.deg = 2 → s5ItemO z = 0 ∧ z.dF ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).dF + 1) →
      (∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1) →
      sr + 2 ≤ (c.filter (fun z => decide (3 ≤ z.deg))).length +
        (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length →
      (∀ it ∈ b, it.deg = 3 → B_hi ≤ it.u1) →
      Dm ≤ 2 + B_hi →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      ∃ (bf cf : List S5Item) (M' srf Dm' B_hi' : ℕ)
        (hM3' : 3 ≤ M') (_ : M' ≤ M) (hbfl' : bf.length = M') (hcfl' : cf.length = M'), 1 ≤ Dm' ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 3) ∧
        ((bf[0]'(by clear * - hM3' hbfl'; omega)).deg = 3) ∧ (4 ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧ (cf[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + 2) ∧
        (∀ it ∈ cf, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg →
          (cf[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + (bf[M' - 1]'(by clear * - hM3' hbfl'; omega)).deg) ∧
        (∀ z ∈ cf, z.deg = 2 → s5ItemO z = 0 ∧ z.dF ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).dF + 1) ∧
        (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1) ∧
        (∀ it ∈ bf, it.deg = 3 → B_hi' ≤ it.u1) ∧
        (3 ≤ Dm' → 2 ≤ (bf.filter (fun z => decide (z.deg = 3))).length ∧ ∃ y ∈ cf, Dm' ≤ s5ItemO y) ∧
        Dm' ≤ 2 + B_hi' ∧
        (bf.map S5Item.deg).sum = (2 * M' + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf =
          s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf =
          s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * M' + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ M' + c₁ ∧ srf + 3 ≤ M' + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ M' + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ M' = 3) := by
  intro steps
  induction steps with
  | zero => intro M _ _ _ _ _ _ _ hle hM3; omega
  | succ steps ih =>
    intro M b₁ c₁ sr Dm B_hi b c hMle hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hball hcall
      hbrng hb0 hc0 hb1op hcops hcOgap hc0gap hc2inv hbd2 hcl2_bud hBhi hDm_le hDm3
      hs1 hs2 hsrc hsrb hubb
    have hbpw := s5Lex_to_deg_pw hblex
    have hcpw := s5Lex_to_deg_pw hclex
    rcases s5_list_32_counts hbpw hbrng with ⟨hbtot, hbsum2, hb3g, hb2g⟩
    let a3 := (b.filter (fun z => decide (z.deg = 3))).length
    have ha3_eq : a3 = 1 + sr + c₁ := by
      have h1 := list_sum_sub2_items b (fun it hit => (hball it hit).1)
      dsimp only [a3]; clear * - h1 hbsum2 hs1 hbl; omega
    by_cases hdone : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, M, sr, Dm, B_hi, hM3, le_rfl, hbl, hcl, hDm1, hblex, hclex, hball, hcall,
        hbrng, hb0, hc0, hb1op, hcops, hcOgap, hc0gap, hc2inv, hbd2, hBhi,
        fun h3 => ⟨by dsimp only [a3] at ha3_eq; clear * - ha3_eq hc1; omega, hDm3 h3⟩,
        hDm_le, hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hubb, hdone⟩
    · push Not at hdone
      rcases hdone with ⟨hover, hMne3⟩
      have hM4 : 4 ≤ M := by clear * - hM3 hMne3; omega
      let r_c := (c.filter (fun z => decide (3 ≤ z.deg))).length
      have h1_le_rc : 1 ≤ r_c := List.length_pos_iff_exists_mem.mpr ⟨(c)[0]'(by clear * - hM4 hcl; omega),
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp; clear * - hc0; omega⟩⟩
      have hdcap_ge : min a3 r_c - 1 ≤ s5DcapAll b c := by
        dsimp only [s5DcapAll, s5DcapInt]
        have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
            ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
              (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
        rw [hzip]
        have hc3_take : ∀ i (hi : i < M), i < r_c → 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi hlt => by
          by_contra hlt3; have h2 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 2 := by clear * - hlt3; omega
          have hsp : c = c.take i ++ c.drop i := (List.take_append_drop i c).symm
          have hdrop : (c.drop i).filter (fun z => decide (3 ≤ z.deg)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz => by
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              simp only [List.getElem_drop, decide_eq_true_eq]
              cases j with
              | zero => simp; clear * - h2; omega
              | succ r => have := list_pairwise_ge_getElem hcpw (i := i) (j := i + (r + 1)) (by omega) (by simp [hcl] at hj; clear * - hj hcl; omega); clear * - this h2; omega)
          have hle : r_c ≤ i := by
            dsimp only [r_c]; conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
            have := List.length_filter_le (fun z : S5Item => decide (3 ≤ z.deg)) (c.take i)
            rw [List.length_take] at this; clear * - this; omega
          clear * - hle hlt; omega
        have h1_le : 1 ≤ min a3 r_c := by clear * - ha3_eq hc1 h1_le_rc; omega
        have hle_M : min a3 r_c ≤ M := by
          have : a3 ≤ M := by dsimp only [a3]; have := List.length_filter_le (fun z : S5Item => decide (z.deg = 3)) b; clear * - this hbl; omega
          clear * - this; omega
        have hge : ∑ i : Fin (M - 1), (if i.val + 1 < min a3 r_c then 1 else 0) ≤
            ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
              (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) :=
          Finset.sum_le_sum (fun i _ => by
            by_cases hlt : i.val + 1 < min a3 r_c
            · simp only [hlt, ↓reduceIte]
              have hbi := hb3g (i.val + 1) (by clear * - i hbl; omega) (by clear * - hlt; omega)
              have hci := hc3_take (i.val + 1) (by clear * - i; omega) (by clear * - hlt; omega)
              clear * - hbi hci; omega
            · simp [hlt])
        have hcard : ∑ i : Fin (M - 1), (if i.val + 1 < min a3 r_c then 1 else 0) = min a3 r_c - 1 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < min a3 r_c)).card = (Finset.range (min a3 r_c - 1)).card :=
            Finset.card_bij (fun i _ => i.val) (fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi h1_le; omega))
              (fun _ _ _ _ h => Fin.ext h) (fun n hn => by
                have hn' := Finset.mem_range.mp hn
                exact ⟨⟨n, by clear * - hn' hle_M; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hn' h1_le; omega, rfl⟩)
          rw [hbij, Finset.card_range]
        clear * - hge hcard; omega
      have hrc_le_sr : r_c ≤ sr := by clear * - ha3_eq hdcap_ge hover hc1; omega
      have hsr_pos : 1 ≤ sr := by clear * - h1_le_rc hrc_le_sr; omega
      have hc0_ge4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := hc0
      have hcl2_pos : 0 < (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
        dsimp only [r_c] at hrc_le_sr; clear * - hcl2_bud hrc_le_sr; omega
      let jb := a3 - 1
      have hjbM : jb < M := by dsimp only [jb, a3]; have := List.length_filter_le (fun z : S5Item => decide (z.deg = 3)) b; clear * - this hbl ha3_eq hc1; omega
      have hjb_ge2 : 2 ≤ jb := by dsimp only [jb]; clear * - ha3_eq hsr_pos hc1; omega
      have hjb_deg : (b[jb]'(by clear * - hjbM hbl; omega)).deg = 3 := hb3g jb (by clear * - hjbM hbl; omega) (by dsimp only [jb, a3]; clear * - ha3_eq hc1; omega)
      let bj := b[jb]'(by clear * - hjbM hbl; omega)
      have hbj_u1_eq : bj.dF = bj.u1 :=
        (s5Item_u1_only_O0 bj (hb1op _ (List.getElem_mem _))).2.symm
      have hbj_le3 : ∀ i (hi : i < M), i < jb → bj.u1 ≤ (b[i]'(by clear * - hi hbl; omega)).u1 := fun i hi hilt => by
        have hdi : (b[i]'(by clear * - hi hbl; omega)).deg = 3 := hb3g i (by clear * - hi hbl; omega) (by dsimp only [jb, a3] at hilt ⊢; omega)
        have hrel := List.pairwise_iff_getElem.mp hblex i jb (by clear * - hi hbl; omega) (by clear * - hjbM hbl; omega) hilt
        have hui : (b[i]'(by clear * - hi hbl; omega)).dF = (b[i]'(by clear * - hi hbl; omega)).u1 :=
          (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
        dsimp only [s5LexItems] at hrel; change bj.deg = 3 at hjb_deg
        change bj.dF = bj.u1 at hbj_u1_eq
        have hbj_df_le : bj.dF ≤ (b[i]'(by clear * - hi hbl; omega)).dF := by
          change (b[jb]'(by clear * - hjbM hbl; omega)).deg = 3 at hjb_deg
          change (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ (b[i]'(by clear * - hi hbl; omega)).dF
          clear * - hrel hdi hjb_deg; omega
        clear * - hbj_df_le hui hbj_u1_eq; omega
      let D := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
      let sD := Finset.univ.filter (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg = D)
      have hsD_ne : sD.Nonempty := ⟨⟨0, by clear * - hM4; omega⟩, by simp [sD, D]⟩
      let hc_fin := sD.max' hsD_ne
      let hc := hc_fin.val
      have hhcM : hc < M := hc_fin.isLt
      have hhc_deg : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = D := (Finset.mem_filter.mp (Finset.max'_mem sD hsD_ne)).2
      rcases List.length_pos_iff_exists_mem.mp hcl2_pos with ⟨z_cl, hz_cl⟩
      have hz_p := List.mem_filter.mp hz_cl; simp only [decide_eq_true_eq] at hz_p
      rcases List.getElem_of_mem hz_p.1 with ⟨jc, hjc, rfl⟩
      have hjcM : jc < M := by clear * - hjc hcl; omega
      have hjc_deg : ((c)[jc]'hjc).deg = 2 := hz_p.2.1
      have hjc_nil : ((c)[jc]'hjc).ops = [] := hz_p.2.2
      have hjc_ne : jc ≠ hc := fun h => by subst h; clear * - hjc_deg hhc_deg hc0_ge4; omega
      rcases s5_pk_step_pairC_host b c hM4 hbl hcl hball hcall hjbM hhcM hjcM hjc_ne
          ⟨0, by clear * - hM4; omega, by clear * - hjb_ge2; omega, by clear * - hb0; omega⟩
          (Or.inl (by clear * - hjb_deg hjc_deg hhc_deg hc0_ge4; omega))
          (by clear * - hjb_deg hjc_deg; omega) (by clear * - hjb_deg hjc_deg hhc_deg hc0_ge4; omega)
          (by clear * - hjb_deg hsr_pos; omega) hs1 hs2 hsrc hsrb with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
         hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
      let cj := (c)[jc]'hjc
      let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
      have hbj_deg : bj.deg = 3 := hjb_deg
      have hcj_deg : cj.deg = 2 := hjc_deg
      have hc0_deg : c0.deg = D := hhc_deg
      let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
      let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
      have hcj_dF0 : cj.dF = 0 := by simp [cj, S5Item.dF, hjc_nil, s5OpsDF]
      have hop_df : s5OpDF op = 2 + bj.u1 := by
        simp only [op, s5OpDF]; change 2 + bj.dF + cj.dF = 2 + bj.u1; rw [hbj_u1_eq, hcj_dF0]; clear * -; omega
      have hc0'_deg : c0'.deg = D - 1 := by dsimp only [c0']; clear * - hc0_deg hbj_deg hcj_deg; omega
      have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
        have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
      have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
        have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hc_in
        · exact Or.inl rfl
        · exact Or.inr (Multiset.mem_coe.mp hc_in)
      have hbn_rng : ∀ it ∈ bn, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => hbrng it (hbn_sub it hit)
      have hbn0_3 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 3 := by
        have := hbn_rng _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)); clear * - this hbn0; omega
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
                congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
              rw [h1]
              have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega) = b[0]'(by clear * - hM4 hbl; omega)) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases hi with rfl | rfl; exact rfl; exact he.symm
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hjb_ge2; omega)] at hcard; exact hcard
            exact List.count_pos_iff.mp (by rw [if_pos he] at hcnt; clear * - hcnt hge2; omega)
          · have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
            rw [if_neg he] at hcnt; exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
        rcases List.getElem_of_mem hmem0 with ⟨k0, hk0, hk0_eq⟩
        have hle1 : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
          cases k0 with | zero => rw [hk0_eq] | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hbnlex 0 (j + 1) (by clear * - hM4 hbnl; omega) hk0 (by omega)
            rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hbn0_3 hb0; omega
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k1, hk1, hk1_eq⟩
        have hle2 : (bn[0]'(by clear * - hM4 hbnl; omega)).dF ≤ (b[0]'(by clear * - hM4 hbl; omega)).dF := by
          cases k1 with | zero => rw [hk1_eq] | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hblex 0 (j + 1) (by clear * - hM4 hbl; omega) hk1 (by omega)
            rw [hk1_eq] at hrel; dsimp only [s5LexItems] at hrel; clear * - hrel hbn0_3 hb0; omega
        clear * - hle1 hle2; omega
      have hcn0_le : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ D := by
        rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
        · rw [h, hc0'_deg]; omega
        · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
          rw [← heq]; cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
      have hcn0_dF_ge : ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := by
        by_cases hhc0 : hc = 0
        · have hD_uniq : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg = D → i = 0 := fun i hi hdi => by
            have hle : (⟨i, hi⟩ : Fin M) ≤ hc_fin := Finset.le_max' sD ⟨i, hi⟩ (by simp [sD, hdi])
            change i ≤ hc at hle; clear * - hle hhc0; omega
          have hcn0_deg_le : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ D - 1 := by
            rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
            · rw [h, hc0'_deg]
            · have hne0 : cn[0]'(by clear * - hM4 hcnl; omega) ≠ (c)[0]'(by clear * - hM4 hcl; omega) := by
                intro heq
                have hcnt := congrArg (fun ms : Multiset S5Item => ms.count ((c)[0]'(by clear * - hM4 hcl; omega))) hcn_eq
                change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) =
                  (c0' ::ₘ (c : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) at hcnt
                have hne_cj : (c)[0]'(by clear * - hM4 hcl; omega) ≠ cj := fun h => by
                  have := congrArg S5Item.deg h; clear * - this hc0_ge4 hcj_deg; omega
                have hne_c0' : (c)[0]'(by clear * - hM4 hcl; omega) ≠ c0' := fun h => by
                  have := congrArg S5Item.deg h; dsimp only [D] at hc0'_deg; clear * - this hc0'_deg hc0_ge4; omega
                have hc0_eq : c0 = (c)[0]'(by clear * - hM4 hcl; omega) := by dsimp only [c0]; congr 1
                have hcnt1 : c.count ((c)[0]'(by clear * - hM4 hcl; omega)) = 1 := by
                  have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
                    apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
                  generalize hx : (c)[0]'(by clear * - hM4 hcl; omega) = x
                  conv_lhs => rw [hmap]
                  rw [List.count_eq_length_filter, List.filter_map, List.length_map,
                    ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                  have heq_s : (List.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) == x) (List.finRange M)).toFinset =
                      {⟨0, by clear * - hM4; omega⟩} := by
                    ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, Finset.mem_singleton, Fin.ext_iff]
                    constructor
                    · intro h; exact hD_uniq i.val i.isLt (by rw [h, ← hx])
                    · intro h; subst hx; simp [h]
                  have heq_s' : (List.filter ((fun y => y == x) ∘ (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega))) (List.finRange M)).toFinset =
                      {⟨0, by clear * - hM4; omega⟩} := heq_s
                  rw [heq_s']; simp
                simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
                rw [if_neg hne_cj, if_pos hc0_eq.symm, if_neg hne_c0', hcnt1] at hcnt
                have hpos : 0 < cn.count ((c)[0]'(by clear * - hM4 hcl; omega)) := List.count_pos_iff.mpr (by rw [← heq]; exact List.getElem_mem _)
                clear * - hcnt hpos; omega
              rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
              have hi_ne0 : i ≠ 0 := fun h => hne0 (by rw [← heq]; simp [h])
              have hneD : ((c)[i]'hi).deg ≠ D := fun h => hi_ne0 (hD_uniq i (by clear * - hi hcl; omega) h)
              have hleD : ((c)[i]'hi).deg ≤ D := list_pairwise_ge_getElem hcpw (i := 0) (j := i) (by clear * - hi_ne0; omega) hi
              rw [← heq]; clear * - hneD hleD; omega
          have hc0'_dF : ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ c0'.dF := by
            have hc0_eq : c0 = (c)[0]'(by clear * - hM4 hcl; omega) := by dsimp only [c0]; congr 1
            simp only [c0', S5Item.dF, s5OpsDF, hc0_eq]; clear * -; omega
          rcases List.getElem_of_mem hc0'_in with ⟨k0, hk0, hk0_eq⟩
          cases k0 with | zero => rw [hk0_eq]; exact hc0'_dF | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hk0 (by omega)
            rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel
            change (cn[0]'(by clear * - hM4 hcnl; omega)).deg > c0'.deg ∨
              ((cn[0]'(by clear * - hM4 hcnl; omega)).deg = c0'.deg ∧ (cn[0]'(by clear * - hM4 hcnl; omega)).dF ≥ c0'.dF) at hrel
            clear * - hrel hcn0_deg_le hc0'_deg hc0'_dF; omega
        · have hmem0 : (c)[0]'(by clear * - hM4 hcl; omega) ∈ cn := by
            have hcnt := congrArg (fun ms : Multiset S5Item => ms.count ((c)[0]'(by clear * - hM4 hcl; omega))) hcn_eq
            change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) =
              (c0' ::ₘ (c : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) at hcnt
            have hne_cj : (c)[0]'(by clear * - hM4 hcl; omega) ≠ cj := fun h => by
              have := congrArg S5Item.deg h; clear * - this hc0_ge4 hcj_deg; omega
            have hne_c0' : (c)[0]'(by clear * - hM4 hcl; omega) ≠ c0' := fun h => by
              have := congrArg S5Item.deg h; dsimp only [D] at hc0'_deg; clear * - this hc0'_deg hc0_ge4; omega
            simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
            rw [if_neg hne_cj, if_neg hne_c0'] at hcnt
            by_cases he : (c)[0]'(by clear * - hM4 hcl; omega) = c0
            · have hge2 : 2 ≤ c.count ((c)[0]'(by clear * - hM4 hcl; omega)) := by
                have h1 : c.count ((c)[0]'(by clear * - hM4 hcl; omega)) =
                    (Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega))).card := by
                  have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
                    apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
                  generalize hx : (c)[0]'(by clear * - hM4 hcl; omega) = x
                  conv_lhs => rw [hmap]
                  rw [List.count_eq_length_filter, List.filter_map, List.length_map,
                    ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                  congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
                rw [h1]
                have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨hc, hhcM⟩} : Finset (Fin M)) ⊆
                    Finset.univ.filter (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega)) := by
                  intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hi with rfl | rfl; exact rfl; exact he.symm
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_pair (by intro h; exact hhc0 (congrArg Fin.val h).symm)] at hcard; exact hcard
              exact List.count_pos_iff.mp (by rw [if_pos he] at hcnt; clear * - hcnt hge2; omega)
            · have hpos : 0 < c.count ((c)[0]'(by clear * - hM4 hcl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
              rw [if_neg he] at hcnt; exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
          rcases List.getElem_of_mem hmem0 with ⟨k0, hk0, hk0_eq⟩
          cases k0 with | zero => rw [hk0_eq] | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hk0 (by omega)
            rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel; dsimp only [D] at hcn0_le; clear * - hrel hcn0_le; omega
      have hbn_last_ge : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := M - 1 - 1) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
        rw [← heq]; by_cases he : i = M - 1; subst he; exact le_rfl
        exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbl; omega) (by clear * - hM4 hbl; omega)
      have hcl2_bud' : (sr - (bj.deg - 2)) + 2 ≤ (cn.filter (fun z => decide (3 ≤ z.deg))).length +
          (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => 3 ≤ z.deg)).card) hcn_eq
        have h2 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = 2 ∧ z.ops = [])).card) hcn_eq
        change (Multiset.filter (fun z : S5Item => 3 ≤ z.deg) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => 3 ≤ z.deg) (c0' ::ₘ (c : Multiset S5Item))).card at h1
        change (Multiset.filter (fun z : S5Item => z.deg = 2 ∧ z.ops = []) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => z.deg = 2 ∧ z.ops = []) (c0' ::ₘ (c : Multiset S5Item))).card at h2
        have hcj_n3 : ¬ (3 ≤ cj.deg) := by clear * - hcj_deg; omega
        have hc0_3 : 3 ≤ c0.deg := by dsimp only [D] at hc0_deg; clear * - hc0_deg hc0_ge4; omega
        have hc0'_3 : 3 ≤ c0'.deg := by dsimp only [D] at hc0'_deg; clear * - hc0'_deg hc0_ge4; omega
        have hcj_cl : cj.deg = 2 ∧ cj.ops = [] := ⟨hcj_deg, hjc_nil⟩
        have hc0_ncl : ¬ (c0.deg = 2 ∧ c0.ops = []) := fun h => by clear * - h hc0_3; omega
        have hc0'_ncl : ¬ (c0'.deg = 2 ∧ c0'.ops = []) := fun h => by clear * - h hc0'_3; omega
        simp only [Multiset.filter_cons, hcj_n3, hc0_3, hc0'_3, ↓reduceIte,
          Multiset.card_add, Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h1
        simp only [Multiset.filter_cons, hcj_cl, hc0_ncl, hc0'_ncl, and_self, ↓reduceIte,
          Multiset.card_add, Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h2
        clear * - h1 h2 hcl2_bud hbj_deg hsr_pos; omega
      have hbd2' : ∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1 := fun z hz hzd2 => by
        rcases hbd2 z (hbn_sub z hz) hzd2 with h0 | ⟨w, hwer, hzw⟩
        · exact Or.inl h0
        · by_cases hwbj : w = bj
          · right; subst hwbj
            have hne : bn[0]'(by clear * - hM4 hbnl; omega) ≠ z := fun h => by rw [h] at hbn0_3; clear * - hbn0_3 hzd2; omega
            have hbj_le0 := hbj_le3 0 (by clear * - hM4; omega) (by clear * - hjb_ge2; omega)
            have hb0_u1 : (b[0]'(by clear * - hM4 hbl; omega)).dF = (b[0]'(by clear * - hM4 hbl; omega)).u1 :=
              (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
            exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), (List.mem_erase_of_ne hne).mpr (List.getElem_mem _),
              by rw [hbn_0_eq, hb0_u1]; clear * - hzw hbj_le0 hbj_u1_eq; omega⟩
          · right; refine ⟨w, ?_, hzw⟩
            have hne_bz : bj ≠ z := fun h => by rw [← h] at hzd2; clear * - hzd2 hbj_deg; omega
            have hms : (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) = ((b.erase z : List S5Item) : Multiset S5Item) := by
              have h1 := congrArg (fun ms : Multiset S5Item => ms.erase z) hbn_eq
              rw [Multiset.erase_cons_tail _ hne_bz, Multiset.coe_erase, Multiset.coe_erase] at h1; exact h1
            have hwm : w ∈ (bj ::ₘ ((bn.erase z : List S5Item) : Multiset S5Item)) := by rw [hms]; exact Multiset.mem_coe.mpr hwer
            rcases Multiset.mem_cons.mp hwm with rfl | hw'; exact absurd rfl hwbj; exact Multiset.mem_coe.mp hw'
      let Dm1 := max Dm (2 + bj.u1)
      let B_hi1 := max B_hi bj.u1
      have hhubb' : 3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ := by
        have hbn_eq' : (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) := hbn_eq
        have hdf_b := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hbn_eq'
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdf_b
        dsimp only [s5ItemsDF] at hubb ⊢; clear * - hubb hdf_b hbj_deg hsr_pos; omega
      have hBhi1 : ∀ it ∈ bn, it.deg = 3 → B_hi1 ≤ it.u1 := fun it hit hd3 => by
        dsimp only [B_hi1]; apply max_le (hBhi it (hbn_sub it hit) hd3)
        by_cases he : it = bj; subst he; exact le_rfl
        rcases List.getElem_of_mem (hbn_sub it hit) with ⟨idx, hidx, rfl⟩
        by_cases hlt : idx < jb
        · exact hbj_le3 idx (by clear * - hidx hbl; omega) hlt
        · have hidx_lt : idx < a3 := by
            by_contra hge; have := hb2g idx hidx (by clear * - hge; omega); clear * - hd3 this; omega
          have hkeq : idx = jb := by dsimp only [jb] at hlt ⊢; clear * - hlt hidx_lt; omega
          exact absurd (by subst hkeq; rfl) he
      have hc0'_O_eq : s5ItemO c0' = 2 + bj.u1 + s5ItemO c0 := by
        have hge2 : 2 ≤ s5OpDF op := by clear * - hop_df; omega
        have h1 := s5ItemO_cons_of_ge2 (c0.deg - (bj.deg - cj.deg)) op c0.ops hge2
        change s5ItemO ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩ = 2 + bj.u1 + s5ItemO c0
        rw [h1, hop_df]; rfl
      have hDm3' : 3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y := fun h3 => by
        dsimp only [Dm1] at h3 ⊢
        by_cases hle : Dm ≤ 2 + bj.u1
        · exact ⟨c0', hc0'_in, by rw [hc0'_O_eq, max_eq_right hle]; omega⟩
        · have hmax : max Dm (2 + bj.u1) = Dm := max_eq_left (by clear * - hle; omega)
          rcases hDm3 (by clear * - h3 hmax; omega) with ⟨y, hy_in, hy_O⟩
          by_cases hyc0 : y = c0
          · subst hyc0; exact ⟨c0', hc0'_in, by rw [hc0'_O_eq, hmax]; clear * - hy_O; omega⟩
          · have hne_cj : y ≠ cj := fun h => by
              rw [h] at hy_O; have : s5ItemO cj = 0 := by simp [cj, s5ItemO, hjc_nil]
              clear * - this hy_O h3 hmax; omega
            have hy_cn : y ∈ cn := by
              have hcnt := congrArg (fun ms : Multiset S5Item => ms.count y) hcn_eq
              change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count y =
                (c0' ::ₘ (c : Multiset S5Item)).count y at hcnt
              simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
              rw [if_neg hne_cj, if_neg hyc0] at hcnt
              have hpos : 0 < c.count y := List.count_pos_iff.mpr hy_in
              exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
            exact ⟨y, hy_cn, by rw [hmax]; exact hy_O⟩
      have hcn0_ge4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        by_contra hlt4
        have hcn_pw := s5Lex_to_deg_pw hcnlex
        have hle3 : ∀ it ∈ cn, it.deg ≤ 3 := fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          cases i with
          | zero => clear * - hlt4; omega
          | succ j => have := list_pairwise_ge_getElem hcn_pw (i := 0) (j := j + 1) (by omega) hi; clear * - this hlt4; omega
        have hrc_eq : (cn.filter (fun z => decide (3 ≤ z.deg))).length = r_c := by
          have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => 3 ≤ z.deg)).card) hcn_eq
          change (Multiset.filter (fun z : S5Item => 3 ≤ z.deg) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
            (Multiset.filter (fun z : S5Item => 3 ≤ z.deg) (c0' ::ₘ (c : Multiset S5Item))).card at h1
          have hcj_n3 : ¬ (3 ≤ cj.deg) := by clear * - hcj_deg; omega
          have hc0_3 : 3 ≤ c0.deg := by dsimp only [D] at hc0_deg; clear * - hc0_deg hc0_ge4; omega
          have hc0'_3 : 3 ≤ c0'.deg := by dsimp only [D] at hc0'_deg; clear * - hc0'_deg hc0_ge4; omega
          simp only [Multiset.filter_cons, hcj_n3, hc0_3, hc0'_3, ↓reduceIte,
            Multiset.card_add, Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h1
          dsimp only [r_c]; clear * - h1; omega
        have hcsum_le : (cn.map (fun z => z.deg - 2)).sum ≤ r_c := by
          rw [← hrc_eq]; clear * - hle3; induction cn with
          | nil => simp
          | cons a tl ih =>
            have ha := hle3 a (by simp); have htl := ih (fun z hz => hle3 z (by simp [hz]))
            by_cases h3 : 3 ≤ a.deg <;> (simp [h3]; clear * - ha htl h3; omega)
        have hcs2 := list_sum_sub2_items cn (fun it hit => (hcn_all it hit).1)
        clear * - hcsum_le hcs2 hs1' hs2' hcnl hrc_le_sr hjb_deg hb1 hsr_pos; omega
      rcases ih (M := M - 1) (sr := sr - (bj.deg - 2)) (Dm := Dm1) (B_hi := B_hi1) bn cn
          (by clear * - hMle; omega) (by clear * - hM4; omega) hb1 hc1 (le_trans hDm1 (le_max_left _ _))
          hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn_rng hbn0_3 hcn0_ge4
          (fun it hit => hb1op it (hbn_sub it hit))
          (fun it hit q hq => by
            rcases hcn_mem it hit with rfl | hin
            · rcases List.mem_cons.mp hq with rfl | hrest
              · exact ⟨by clear * - hop_df; omega, le_trans (by clear * - hop_df; omega) (le_max_right _ _)⟩
              · have := hcops c0 (List.getElem_mem _) q hrest; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩
            · have := hcops it hin q hq; exact ⟨this.1, le_trans this.2 (le_max_left _ _)⟩)
          (fun it hit hOpos => by
            rcases hcn_mem it hit with rfl | hin
            · exact ⟨by clear * - hc0'_deg hc0_ge4; omega, by clear * - hcn0_le hc0'_deg; omega⟩
            · have h := hcOgap it hin hOpos; exact ⟨h.1, le_trans hcn0_le h.2⟩)
          (fun it hit hne hO0 h3 => by
            rcases hcn_mem it hit with rfl | hin
            · exfalso; clear * - hc0'_O_eq hO0; omega
            · exact le_trans hcn0_le (le_trans (hc0gap it hin hne hO0 h3) (by clear * - hbn_last_ge; omega)))
          (fun z hz hd2 => by
            rcases hcn_mem z hz with rfl | hin
            · exfalso; clear * - hd2 hc0'_deg hc0_ge4; omega
            · have h := hc2inv z hin hd2; exact ⟨h.1, le_trans h.2 (by clear * - hcn0_dF_ge; omega)⟩)
          hbd2' hcl2_bud' hBhi1 (by dsimp only [Dm1, B_hi1]; clear * - hDm_le; omega) hDm3'
          hs1' hs2' hsrc' hsrb' hhubb' with
        ⟨bf, cf, M', srf, Dm', B_hi', hM3', hM'le, hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
         hbfrng', hbf0', hcf0', hbf1', hcfops', hcfOgap', hcf0gap', hcf2inv', hbfd2', hBhi', hDm3'',
         hDm_le', hs1'', hs2'', hwm'', hcm'', hds'', hdf'', hsrc'', hsrb'', hubb'', hdone'⟩
      have hM'le' : M' ≤ M := by clear * - hM'le; omega
      have hwm_f := hwm''.trans hwm'
      have hcm_f := hcm''.trans hcm'
      have hds_f := hds''.trans hds'
      have hdf_f := hdf''.trans hdf'
      exact ⟨bf, cf, M', srf, Dm', B_hi', hM3', hM'le', hbfl', hcfl', hDm1', hbflex', hcflex',
        hbfall', hcfall', hbfrng', hbf0', hcf0', hbf1', hcfops', hcfOgap', hcf0gap', hcf2inv', hbfd2', hBhi',
        hDm3'', hDm_le', hs1'', hs2'', hwm_f, hcm_f, hds_f, hdf_f, hsrc'', hsrb'', hubb'', hdone'⟩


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


private lemma s5_F3A_b4_c5_xb4_flip_loop :
    ∀ (k_steps : ℕ) {M b₁ c₁ sr Dm B_max C_max : ℕ} (B C : List S5Item),
      M ≤ k_steps → (hM3 : 3 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 1 ≤ Dm →
      (hBl : B.length = M) → (hCl : C.length = M) →
      List.Pairwise s5LexItems B → List.Pairwise s5LexItems C →
      (∀ it ∈ B, it.valid true) → (∀ it ∈ C, it.valid false) →
      (∀ it ∈ B, 2 ≤ it.deg ∧ it.deg ≤ 5) →
      (∀ it ∈ C, it.deg = 4 ∧ s5ItemO it = 0 ∨ it.deg = 3 ∧ 0 < s5ItemO it) →
      (B[0]'(by clear * - hM3 hBl; omega)).deg = 5 →
      (∀ it ∈ B, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ C, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ z ∈ B, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ B.erase z, z.dF ≤ w.dF + 1) →
      (∀ it ∈ B, it.deg = 5 → B_max ≤ it.u1) →
      B_max + 1 ≤ b₁ →
      (∀ it ∈ C, C_max ≤ it.u1) →
      (∀ y ∈ C, y.deg = 4 → ∀ z ∈ C, 0 < s5ItemO z → y.u1 ≤ z.u1) →
      (Dm ≤ 2 ∨ Dm ≤ 2 + B_max + C_max) →
      (3 ≤ Dm → ∃ y ∈ C, Dm ≤ s5ItemO y) →
      (B.filter (fun z => decide (3 ≤ z.deg))).length +
        ((B.filter (fun z => decide (z.deg = 5))).length - c₁) + 2 ≤
        (C.filter (fun z => decide (z.deg = 4))).length →
      (B.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (B.map S5Item.deg).sum + b₁ = (C.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF B ≤ M + b₁ →
      ∃ (Bf Cf : List S5Item) (Mf srf Dmf B_maxf C_maxf : ℕ)
        (hMf3 : 3 ≤ Mf) (_ : Mf ≤ M) (hBfl : Bf.length = Mf) (hCfl : Cf.length = Mf), 1 ≤ Dmf ∧
        List.Pairwise s5LexItems Bf ∧ List.Pairwise s5LexItems Cf ∧
        (∀ it ∈ Bf, it.valid true) ∧ (∀ it ∈ Cf, it.valid false) ∧
        (∀ it ∈ Bf, 2 ≤ it.deg ∧ it.deg ≤ 5) ∧
        (∀ it ∈ Cf, it.deg = 4 ∧ s5ItemO it = 0 ∨ it.deg = 3 ∧ 0 < s5ItemO it) ∧
        (Bf[0]'(by clear * - hMf3 hBfl; omega)).deg = 5 ∧ 3 ≤ (Cf[0]'(by clear * - hMf3 hCfl; omega)).deg ∧
        (∀ it ∈ Bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ Cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ z ∈ Bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ Bf.erase z, z.dF ≤ w.dF + 1) ∧
        (∀ it ∈ Bf, it.deg = 5 → B_maxf ≤ it.u1) ∧
        B_maxf + 1 ≤ b₁ ∧
        (∀ it ∈ Cf, C_maxf ≤ it.u1) ∧
        (Dmf ≤ 2 ∨ Dmf ≤ 2 + B_maxf + C_maxf) ∧
        (3 ≤ Dmf → ∃ y ∈ Cf, Dmf ≤ s5ItemO y) ∧
        (Bf.map S5Item.deg).sum = (2 * Mf + 1) + srf + c₁ ∧
        (Bf.map S5Item.deg).sum + b₁ = (Cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs Bf + s5ItemsBExt Bf + s5ItemsBExt Cf =
          s5ItemsWMs B + s5ItemsBExt B + s5ItemsBExt C ∧
        s5ItemsCMs Cf + s5ItemsCExt Bf + s5ItemsCExt Cf =
          s5ItemsCMs C + s5ItemsCExt B + s5ItemsCExt C ∧
        srf + s5ItemsDS Bf + s5ItemsDS Cf = sr + s5ItemsDS B + s5ItemsDS C ∧
        (2 * Mf + 1) + s5ItemsDF Bf + s5ItemsDF Cf = (2 * M + 1) + s5ItemsDF B + s5ItemsDF C ∧
        srf + 3 ≤ Mf + c₁ ∧ srf + 3 ≤ Mf + b₁ ∧
        3 + srf + s5ItemsDF Bf ≤ Mf + b₁ ∧
        (srf ≤ s5DcapAll Bf Cf ∨ Mf = 3) := by
  intro k_steps
  induction k_steps with
  | zero => intro M _ _ _ _ _ _ _ _ hM0 hM3; exfalso; clear * - hM0 hM3; omega
  | succ k ih =>
    intro M b₁ c₁ sr Dm B_max C_max B C hMk hM3 hb1 hc1 hDm1 hBl hCl hBlex hClex hBall hCall
      hBrng hCrng hB0 hB1 hCops hBd2 hBmax hBmax_b1 hCmax hC4_le_O hDm_le hDm3_ex ha4_bud hs1 hs2 hsrc hsrb hubB
    by_cases hdone : sr ≤ s5DcapAll B C ∨ M = 3
    · refine ⟨B, C, M, sr, Dm, B_max, C_max, hM3, le_rfl, hBl, hCl, hDm1, hBlex, hClex, hBall, hCall,
        hBrng, hCrng, hB0, ?_, hB1, hCops, hBd2, hBmax, hBmax_b1, hCmax, hDm_le, hDm3_ex,
        hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hubB, hdone⟩
      rcases hCrng _ (List.getElem_mem (l := C) (n := 0) (by clear * - hM3 hCl; omega)) with ⟨h4, _⟩ | ⟨h3, _⟩ <;> omega
    · push Not at hdone; rcases hdone with ⟨hover, hMne3⟩
      have hM4 : 4 ≤ M := by clear * - hM3 hMne3; omega
      have hBpw := s5Lex_to_deg_pw hBlex
      have hCpw := s5Lex_to_deg_pw hClex
      let k5 := (B.filter (fun z => decide (z.deg = 5))).length
      let kge3 := (B.filter (fun z => decide (3 ≤ z.deg))).length
      let a4 := (C.filter (fun z => decide (z.deg = 4))).length
      have hB5_take := s5_list_deg_count_take (D := 5) hBpw (fun x hx => (hBrng x hx).2)
      have hC4_take := s5_list_deg_count_take (D := 4) hCpw (fun x hx => by rcases hCrng x hx with ⟨h4, _⟩ | ⟨h3, _⟩ <;> omega)
      have hge3_take : B.filter (fun z => decide (3 ≤ z.deg)) = B.take kge3 := by
        have h1 : ∀ (L : List S5Item), List.Pairwise (fun a b : S5Item => b.deg ≤ a.deg) L →
            L.filter (fun z => decide (3 ≤ z.deg)) = L.take (L.filter (fun z => decide (3 ≤ z.deg))).length := by
          intro L; induction L with
          | nil => intro _; simp
          | cons a tl ihL =>
            intro hpw
            rcases List.pairwise_cons.mp hpw with ⟨ha_ge, htl_pw⟩
            by_cases ha3 : 3 ≤ a.deg
            · simp only [List.filter_cons, decide_eq_true_eq, ha3, ↓reduceIte, List.length_cons, List.take_succ_cons]
              congr 1; exact ihL htl_pw
            · have hnil : tl.filter (fun z => decide (3 ≤ z.deg)) = [] :=
                List.filter_eq_nil_iff.mpr (fun x hx => by simp only [decide_eq_true_eq]; have := ha_ge x hx; clear * - ha3 this; omega)
              simp [ha3, hnil]
        exact h1 B hBpw
      have hk5_le_ge3 : k5 ≤ kge3 := by
        dsimp only [k5, kge3]
        have hsub : B.filter (fun z => decide (z.deg = 5)) = (B.filter (fun z => decide (3 ≤ z.deg))).filter (fun z => decide (z.deg = 5)) := by
          rw [List.filter_filter]; exact List.filter_congr (fun x _ => by by_cases h5 : x.deg = 5 <;> simp [h5])
        rw [hsub]; exact List.length_filter_le _ _
      have ha4_leM : a4 ≤ M := by rw [← hCl]; exact List.length_filter_le _ _
      have hk5_gt_c1 : c₁ < k5 := by
        by_contra hle
        have hdcap_eq : s5DcapAll B C + k5 = (B.map S5Item.deg).sum - (2 * M + 1) := by
          have hC4_i : ∀ i (hi : i < a4), (C[i]'(by clear * - hi ha4_leM hCl; omega)).deg = 4 := fun i hi => by
            have hm : C[i]'(by clear * - hi ha4_leM hCl; omega) ∈ C.take a4 :=
              List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; exact ⟨hi, by clear * - hi ha4_leM hCl; omega⟩, by simp⟩
            rw [← hC4_take] at hm; simpa using (List.mem_filter.mp hm).2
          have hB_ge3_i : ∀ i (hi : i < M), i < kge3 → 3 ≤ (B[i]'(by clear * - hi hBl; omega)).deg := fun i hi hik => by
            have hm : B[i]'(by clear * - hi hBl; omega) ∈ B.take kge3 :=
              List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; exact ⟨hik, by clear * - hi hBl; omega⟩, by simp⟩
            rw [← hge3_take] at hm; simpa using (List.mem_filter.mp hm).2
          have hB_eq2_i : ∀ i (hi : i < M), kge3 ≤ i → (B[i]'(by clear * - hi hBl; omega)).deg = 2 := fun i hi hge => by
            by_contra hne2
            have h3 : 3 ≤ (B[i]'(by clear * - hi hBl; omega)).deg := by have := (hBrng _ (List.getElem_mem (l := B) (n := i) (by clear * - hi hBl; omega))).1; clear * - this hne2; omega
            have h1 : B[i]'(by clear * - hi hBl; omega) ∈ B.filter (fun z => decide (3 ≤ z.deg)) :=
              List.mem_filter.mpr ⟨List.getElem_mem _, by simp [h3]⟩
            rw [hge3_take] at h1
            have hlen : (B.take kge3).length = kge3 := by rw [List.length_take, min_eq_left (List.length_filter_le _ _)]
            have h0lt : ∀ j (hj : j < B.length), 3 ≤ (B[j]'hj).deg → j < kge3 := by
              intro j hj hj3
              by_contra hgej
              have hcnt : j + 1 ≤ kge3 := by
                have htake_all : ∀ r (hr : r < j + 1), 3 ≤ (B[r]'(by clear * - hr hj; omega)).deg := fun r hr => by
                  by_cases hre : r = j; subst hre; exact hj3
                  exact le_trans hj3 (list_pairwise_ge_getElem hBpw (i := r) (j := j) (by clear * - hr hre; omega) hj)
                have hsub : (B.take (j + 1)).filter (fun z => decide (3 ≤ z.deg)) = B.take (j + 1) :=
                  List.filter_eq_self.mpr (fun x hx => by
                    rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
                    simp only [List.length_take] at hr
                    simp only [List.getElem_take, decide_eq_true_eq]
                    exact htake_all r (by clear * - hr; omega))
                have hlen_tk : (B.take (j + 1)).length = j + 1 := by rw [List.length_take, min_eq_left (by clear * - hj; omega)]
                have hle_f : ((B.take (j + 1)).filter (fun z => decide (3 ≤ z.deg))).length ≤ kge3 := by
                  dsimp only [kge3]; conv_rhs => rw [← List.take_append_drop (j + 1) B]
                  rw [List.filter_append, List.length_append]; omega
                rw [hsub, hlen_tk] at hle_f; exact hle_f
              clear * - hgej hcnt; omega
            exact absurd (h0lt i (by clear * - hi hBl; omega) h3) (by clear * - hge; omega)
          have hB5_i : ∀ i (hi : i < M), (B[i]'(by clear * - hi hBl; omega)).deg = 5 ↔ i < k5 := fun i hi => by
            constructor
            · intro h5; by_contra hge
              have hcnt : i + 1 ≤ k5 := by
                have hsub : (B.take (i + 1)).filter (fun z => decide (z.deg = 5)) = B.take (i + 1) :=
                  List.filter_eq_self.mpr (fun x hx => by
                    rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
                    simp only [List.length_take] at hr
                    simp only [List.getElem_take, decide_eq_true_eq]
                    have hle5 := (hBrng _ (List.getElem_mem (l := B) (n := r) (by clear * - hr hi hBl; omega))).2
                    by_cases hre : r = i; subst hre; exact h5
                    have hge5 := list_pairwise_ge_getElem hBpw (i := r) (j := i) (by clear * - hr hre; omega) (by clear * - hi hBl; omega)
                    clear * - hle5 hge5 h5; omega)
                have hlen_tk : (B.take (i + 1)).length = i + 1 := by rw [List.length_take, min_eq_left (by clear * - hi hBl; omega)]
                have hle_f : ((B.take (i + 1)).filter (fun z => decide (z.deg = 5))).length ≤ k5 := by
                  dsimp only [k5]; conv_rhs => rw [← List.take_append_drop (i + 1) B]
                  rw [List.filter_append, List.length_append]; omega
                rw [hsub, hlen_tk] at hle_f; exact hle_f
              clear * - hge hcnt; omega
            · intro hik
              have hm : B[i]'(by clear * - hi hBl; omega) ∈ B.take k5 :=
                List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; exact ⟨hik, by clear * - hi hBl; omega⟩, by simp⟩
              rw [← hB5_take] at hm; simpa using (List.mem_filter.mp hm).2
          have hsum_eq : (B.map S5Item.deg).sum = ∑ i : Fin M, (B[i.val]'(by clear * - i hBl; omega)).deg := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBl]); intro i hi _; simp
          have hdcap_sum : s5DcapAll B C =
              min ((B[0]'(by clear * - hM4 hBl; omega)).deg - 3) ((C[0]'(by clear * - hM4 hCl; omega)).deg - 3) +
              ∑ u : Fin (M - 1), min ((B[u.val + 1]'(by clear * - u hBl; omega)).deg - 2)
                ((C[u.val + 1]'(by clear * - u hCl; omega)).deg - 2) := by
            dsimp only [s5DcapAll, s5DcapInt]
            rw [s5g2_headD_eq_getElem0 B (by clear * - hM4; omega) hBl, s5g2_headD_eq_getElem0 C (by clear * - hM4; omega) hCl]
            congr 1; rw [← List.sum_ofFn]; congr 1
            apply List.ext_getElem (by clear * - hBl hCl; simp [hBl, hCl])
            intro i hi _; simp
          have hpt_sum : ∀ u : Fin (M - 1),
              min ((B[u.val + 1]'(by clear * - u hBl; omega)).deg - 2)
                ((C[u.val + 1]'(by clear * - u hCl; omega)).deg - 2) +
              (if u.val + 1 < k5 then 1 else 0) =
              (B[u.val + 1]'(by clear * - u hBl; omega)).deg - 2 := fun u => by
            by_cases h5 : u.val + 1 < k5
            · have hb5 := (hB5_i (u.val + 1) (by clear * - u; omega)).mpr h5
              have hc4 := hC4_i (u.val + 1) (by clear * - h5 hk5_le_ge3 ha4_bud; omega)
              rw [if_pos h5, hb5, hc4]; rfl
            · rw [if_neg h5, add_zero]
              have hle4 : (B[u.val + 1]'(by clear * - u hBl; omega)).deg ≤ 4 := by
                have h1 := (hBrng _ (List.getElem_mem (l := B) (n := u.val + 1) (by clear * - u hBl; omega))).2
                have hne5 : (B[u.val + 1]'(by clear * - u hBl; omega)).deg ≠ 5 := fun h => h5 ((hB5_i (u.val + 1) (by clear * - u; omega)).mp h)
                clear * - h1 hne5; omega
              by_cases hge3 : u.val + 1 < kge3
              · have hc4 := hC4_i (u.val + 1) (by clear * - hge3 ha4_bud; omega)
                rw [hc4]; clear * - hle4; omega
              · have hb2 := hB_eq2_i (u.val + 1) (by clear * - u; omega) (by clear * - hge3; omega)
                rw [hb2]; simp
          have hC0_4 : (C[0]'(by clear * - hM4 hCl; omega)).deg = 4 := hC4_i 0 (by clear * - ha4_bud; omega)
          have htail_eq : (∑ u : Fin (M - 1), min ((B[u.val + 1]'(by clear * - u hBl; omega)).deg - 2)
              ((C[u.val + 1]'(by clear * - u hCl; omega)).deg - 2)) + (k5 - 1) =
              ∑ u : Fin (M - 1), ((B[u.val + 1]'(by clear * - u hBl; omega)).deg - 2) := by
            have hk5_pos : 1 ≤ k5 := by
              have := (hB5_i 0 (by clear * - hM4; omega)).mp hB0; clear * - this; omega
            have hcnt : ∑ u : Fin (M - 1), (if u.val + 1 < k5 then 1 else 0) = k5 - 1 := by
              have h1 : (Finset.univ.filter (fun u : Fin (M - 1) => u.val + 1 < k5)).card = k5 - 1 := by
                have hk5_leM : k5 ≤ M := by rw [← hBl]; exact List.length_filter_le _ _
                have hbij : (Finset.univ.filter (fun u : Fin (M - 1) => u.val + 1 < k5)).map
                    ⟨Fin.val, Fin.val_injective⟩ = Finset.range (k5 - 1) := by
                  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                    Function.Embedding.coeFn_mk, Finset.mem_range]
                  constructor
                  · rintro ⟨u, hu, rfl⟩; clear * - hu; omega
                  · intro hx; exact ⟨⟨x, by clear * - hx hk5_leM; omega⟩, by dsimp only; clear * - hx hk5_pos; omega, rfl⟩
                rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbij, Finset.card_range]
              rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one, h1]
            rw [← hcnt, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun u _ => hpt_sum u)
          have hBsum_sp : (B.map S5Item.deg).sum = (B[0]'(by clear * - hM4 hBl; omega)).deg +
              ∑ u : Fin (M - 1), (B[u.val + 1]'(by clear * - u hBl; omega)).deg := by
            have heq : B = (B[0]'(by clear * - hM4 hBl; omega)) :: List.ofFn (fun u : Fin (M - 1) => B[u.val + 1]'(by clear * - u hBl; omega)) := by
              apply List.ext_getElem (by clear * - hBl hM4; simp [hBl]; omega)
              intro i hi _; cases i with | zero => simp | succ j => simp
            conv_lhs => rw [heq]
            simp only [List.map_cons, List.sum_cons, List.map_ofFn, Function.comp, List.sum_ofFn]
          have hsub_sum : (∑ u : Fin (M - 1), ((B[u.val + 1]'(by clear * - u hBl; omega)).deg - 2)) + 2 * (M - 1) =
              ∑ u : Fin (M - 1), (B[u.val + 1]'(by clear * - u hBl; omega)).deg := by
            have h2m : 2 * (M - 1) = ∑ _u : Fin (M - 1), 2 := by simp [mul_comm]
            rw [h2m, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            have := (hBrng _ (List.getElem_mem (l := B) (n := u.val + 1) (by clear * - u hBl; omega))).1; clear * - this; omega
          have hk5_pos : 1 ≤ k5 := by have := (hB5_i 0 (by clear * - hM4; omega)).mp hB0; clear * - this; omega
          rw [hdcap_sum, hB0, hC0_4]; clear * - htail_eq hBsum_sp hsub_sum hB0 hk5_pos hM4; omega
        clear * - hdcap_eq hs1 hle hover; omega
      have hk5_ge2 : 2 ≤ k5 := by clear * - hk5_gt_c1 hc1; omega
      have ha4_ge4 : 4 ≤ a4 := by clear * - hk5_ge2 hk5_le_ge3 ha4_bud; omega
      have hk5_leM : k5 ≤ M := by rw [← hBl]; exact List.length_filter_le _ _
      let jb := k5 - 1
      let jc := a4 - 1
      let hc := 0
      have hjbM : jb < M := by clear * - hk5_ge2 hk5_leM; omega
      have hjcM : jc < M := by clear * - ha4_ge4 ha4_leM; omega
      have hhcM : hc < M := by clear * - hM4; omega
      have hjc_ne : jc ≠ hc := by clear * - ha4_ge4; omega
      have hbj5 : (B[jb]'(by clear * - hjbM hBl; omega)).deg = 5 := by
        have hm : B[jb]'(by clear * - hjbM hBl; omega) ∈ B.take k5 :=
          List.mem_iff_getElem.mpr ⟨jb, by simp [List.length_take]; exact ⟨by clear * - hk5_ge2; omega, by clear * - hjbM hBl; omega⟩, by simp⟩
        rw [← hB5_take] at hm; simpa using (List.mem_filter.mp hm).2
      have hcj4 : (C[jc]'(by clear * - hjcM hCl; omega)).deg = 4 := by
        have hm : C[jc]'(by clear * - hjcM hCl; omega) ∈ C.take a4 :=
          List.mem_iff_getElem.mpr ⟨jc, by simp [List.length_take]; exact ⟨by clear * - ha4_ge4; omega, by clear * - hjcM hCl; omega⟩, by simp⟩
        rw [← hC4_take] at hm; simpa using (List.mem_filter.mp hm).2
      have hch4 : (C[hc]'(by clear * - hhcM hCl; omega)).deg = 4 := by
        have hm : C[hc]'(by clear * - hhcM hCl; omega) ∈ C.take a4 :=
          List.mem_iff_getElem.mpr ⟨hc, by simp [List.length_take]; exact ⟨by clear * - ha4_ge4; omega, by clear * - hhcM hCl; omega⟩, by simp⟩
        rw [← hC4_take] at hm; simpa using (List.mem_filter.mp hm).2
      have hsr_ge3 : 3 ≤ sr := by
        have hdcap_ge2 : 2 ≤ s5DcapAll B C := by
          have hB1_5 : (B[1]'(by clear * - hM4 hBl; omega)).deg = 5 := by
            have hm : B[1]'(by clear * - hM4 hBl; omega) ∈ B.take k5 :=
              List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - hk5_ge2; omega, by clear * - hM4 hBl; omega⟩, by simp⟩
            rw [← hB5_take] at hm; simpa using (List.mem_filter.mp hm).2
          have hC1_4 : (C[1]'(by clear * - hM4 hCl; omega)).deg = 4 := by
            have hm : C[1]'(by clear * - hM4 hCl; omega) ∈ C.take a4 :=
              List.mem_iff_getElem.mpr ⟨1, by simp [List.length_take]; exact ⟨by clear * - ha4_ge4; omega, by clear * - hM4 hCl; omega⟩, by simp⟩
            rw [← hC4_take] at hm; simpa using (List.mem_filter.mp hm).2
          dsimp only [s5DcapAll, s5DcapInt]
          rw [s5g2_headD_eq_getElem0 B (by clear * - hM4; omega) hBl, s5g2_headD_eq_getElem0 C (by clear * - hM4; omega) hCl]
          have hmem_zip : min ((B[1]'(by clear * - hM4 hBl; omega)).deg - 2) ((C[1]'(by clear * - hM4 hCl; omega)).deg - 2) ≤
              ((B.tail.zip C.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum := by
            have hle := List.le_sum_of_mem (List.getElem_mem (l := (B.tail.zip C.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))) (n := 0) (by clear * - hBl hCl hM4; simp [hBl, hCl]; omega))
            simp only [List.getElem_map, List.getElem_zip, List.getElem_tail] at hle; exact hle
          clear * - hB0 hch4 hB1_5 hC1_4 hmem_zip; omega
        clear * - hdcap_ge2 hover; omega
      let bj := B[jb]'(by clear * - hjbM hBl; omega)
      let cj := C[jc]'(by clear * - hjcM hCl; omega)
      let c0 := C[hc]'(by clear * - hhcM hCl; omega)
      let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
      let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
      rcases s5_pk_step_pairC_host B C hM4 hBl hCl hBall hCall hjbM hhcM hjcM hjc_ne
          ⟨0, by clear * - hM4; omega, by clear * - hk5_ge2; omega, by clear * - hB0; omega⟩
          (Or.inl (by clear * - hbj5 hcj4 hch4; omega))
          (by clear * - hbj5 hcj4; omega) (by clear * - hbj5 hcj4 hch4; omega)
          (by clear * - hbj5 hsr_ge3; omega) hs1 hs2 hsrc hsrb with
        ⟨Bn, Cn, hBnl, hCnl, hBnlex, hBnall, hBn0_3, hCnlex, hCnall, hCn0_3, hc0'_in, hBneq, hCneq,
         hs1n, hs2n, hwmn, hcmn, hdsn, hdf_n, hsrcn, hsrbn⟩
      have hB0_in_Bn : B[0]'(by clear * - hM4 hBl; omega) ∈ Bn := by
        by_cases heq : B[0]'(by clear * - hM4 hBl; omega) = bj
        · have hcnt2 : 2 ≤ (B : Multiset S5Item).count bj := by
            rw [Multiset.coe_count, List.count_eq_length_filter]
            have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => B[i.val]'(by clear * - i hBl; omega) = bj) := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hx with rfl | rfl; exact heq; rfl
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hk5_ge2; omega)] at hcard
            have hlen : (B.filter (· == bj)).length = (Finset.univ.filter (fun i : Fin M => B[i.val]'(by clear * - i hBl; omega) = bj)).card := by
              have hof : B = List.ofFn (fun i : Fin M => B[i.val]'(by clear * - i hBl; omega)) := by
                apply List.ext_getElem (by simp [hBl]); intro i hi _; simp
              conv_lhs => rw [hof]
              rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
              congr 1; ext i; simp [Function.comp]
            clear * - hcard hlen; omega
          have h1 := congrArg (Multiset.count bj) hBneq; rw [Multiset.count_cons_self] at h1
          rw [heq]; exact Multiset.mem_coe.mp (Multiset.count_pos.mp (by clear * - h1 hcnt2; omega))
        · have hm : B[0]'(by clear * - hM4 hBl; omega) ∈ (B : Multiset S5Item) := Multiset.mem_coe.mpr (List.getElem_mem _)
          rw [← hBneq] at hm; exact Multiset.mem_coe.mp ((Multiset.mem_cons.mp hm).resolve_left heq)
      have hB0_ge_bj : bj.dF ≤ (B[0]'(by clear * - hM4 hBl; omega)).dF := by
        have hrel := List.pairwise_iff_getElem.mp hBlex 0 jb (by clear * - hM4 hBl; omega) (by clear * - hjbM hBl; omega) (by clear * - hk5_ge2; omega)
        dsimp only [s5LexItems] at hrel; dsimp only [bj]; clear * - hrel hB0 hbj5; omega
      have hcj_op1 : ∀ q ∈ cj.ops, s5OpDF q = 1 := fun q hq => by
        have hO0 : s5ItemO cj = 0 := by
          rcases hCrng cj (List.getElem_mem (l := C) (n := jc) (by clear * - hjcM hCl; omega)) with ⟨_, h0⟩ | ⟨h3, _⟩
          · exact h0
          · exfalso; dsimp only [cj] at h3; clear * - h3 hcj4; omega
        have h1 := (hCops cj (List.getElem_mem (l := C) (n := jc) (by clear * - hjcM hCl; omega)) q hq).1
        by_contra hne1
        have h2 : 2 ≤ s5OpDF q := by clear * - h1 hne1; omega
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) ((List.mem_filter (p := fun q => decide (2 ≤ s5OpDF q))).mpr ⟨hq, decide_eq_true h2⟩))
        dsimp only [s5ItemO] at hO0; clear * - hle hO0 h2; omega
      rcases s5_F3A_pairC_step_inv B C Bn Cn hM4 hBl hCl hBnl hCnl hBlex hClex hBnlex hCnlex
          hjbM hhcM hjcM (by clear * - hbj5; omega) (by clear * - hbj5 hsr_ge3; omega) hDm1
          hB1 hCops hcj_op1 hBd2 ⟨B[0]'(by clear * - hM4 hBl; omega), hB0_in_Bn, by clear * - hB0; omega, hB0_ge_bj⟩
          hubB hDm3_ex hBneq hCneq hc0'_in with
        ⟨hBn_sub, hCn_sub, hop_df, hc0'_O, hc0'_u1, hBn1, hCnops, hBnd2, hubBn, _, _, hDm1_ex⟩
      change ∀ it ∈ Cn, it = c0' ∨ it ∈ C at hCn_sub
      change s5OpDF op = 2 + bj.u1 + cj.u1 at hop_df
      change s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 at hc0'_O
      change c0'.u1 = c0.u1 at hc0'_u1
      change ∀ it ∈ Cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ max Dm (2 + bj.u1 + cj.u1) at hCnops
      change 3 + (sr - (bj.deg - 2)) + s5ItemsDF Bn ≤ M - 1 + b₁ at hubBn
      change 3 ≤ max Dm (2 + bj.u1 + cj.u1) → ∃ y ∈ Cn, max Dm (2 + bj.u1 + cj.u1) ≤ s5ItemO y at hDm1_ex
      change (bj ::ₘ (Bn : Multiset S5Item)) = (B : Multiset S5Item) at hBneq
      change (cj ::ₘ c0 ::ₘ (Cn : Multiset S5Item)) = (c0' ::ₘ (C : Multiset S5Item)) at hCneq
      change (Bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ at hs1n
      change (sr - (bj.deg - 2)) + s5ItemsDS Bn + s5ItemsDS Cn = sr + s5ItemsDS B + s5ItemsDS C at hdsn
      change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ at hsrcn
      change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ at hsrbn
      have hbj5' : bj.deg = 5 := hbj5
      have hcj4' : cj.deg = 4 := hcj4
      have hch4' : c0.deg = 4 := hch4
      have hBn_rng : ∀ it ∈ Bn, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => hBrng it (hBn_sub it hit)
      have hBn0_5 : (Bn[0]'(by clear * - hM4 hBnl; omega)).deg = 5 := by
        have hle := (hBn_rng _ (List.getElem_mem (l := Bn) (n := 0) (by clear * - hM4 hBnl; omega))).2
        rcases List.getElem_of_mem hB0_in_Bn with ⟨i, hi, hi_eq⟩
        have hge : 5 ≤ (Bn[0]'(by clear * - hM4 hBnl; omega)).deg := by
          cases i with
          | zero => rw [hi_eq]; clear * - hB0; omega
          | succ j =>
            have hrel := List.pairwise_iff_getElem.mp hBnlex 0 (j + 1) (by clear * - hM4 hBnl; omega) hi (by omega)
            dsimp only [s5LexItems] at hrel; rw [hi_eq] at hrel; clear * - hrel hB0; omega
        clear * - hle hge; omega
      have hCn_rng : ∀ it ∈ Cn, it.deg = 4 ∧ s5ItemO it = 0 ∨ it.deg = 3 ∧ 0 < s5ItemO it := fun it hit => by
        rcases hCn_sub it hit with rfl | hmem
        · right; refine ⟨by dsimp only [c0']; clear * - hch4' hbj5' hcj4'; omega, by rw [hc0'_O]; omega⟩
        · exact hCrng it hmem
      have hbj_le_5 : ∀ it ∈ Bn, it.deg = 5 → bj.u1 ≤ it.u1 := fun it hit h5 => by
        rcases List.getElem_of_mem (hBn_sub it hit) with ⟨i, hi, rfl⟩
        have hi_le : i ≤ jb := by
          by_contra hgt
          have hcnt : i + 1 ≤ k5 := by
            have hsub : (B.take (i + 1)).filter (fun z => decide (z.deg = 5)) = B.take (i + 1) :=
              List.filter_eq_self.mpr (fun x hx => by
                rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
                simp only [List.length_take] at hr; simp only [List.getElem_take, decide_eq_true_eq]
                have hle5 := (hBrng _ (List.getElem_mem (l := B) (n := r) (by clear * - hr hi; omega))).2
                by_cases hre : r = i; subst hre; exact h5
                have hge5 := list_pairwise_ge_getElem hBpw (i := r) (j := i) (by clear * - hr hre; omega) hi
                clear * - hle5 hge5 h5; omega)
            have hlen_tk : (B.take (i + 1)).length = i + 1 := by rw [List.length_take, min_eq_left (by clear * - hi; omega)]
            have hle_f : ((B.take (i + 1)).filter (fun z => decide (z.deg = 5))).length ≤ k5 := by
              dsimp only [k5]; conv_rhs => rw [← List.take_append_drop (i + 1) B]
              rw [List.filter_append, List.length_append]; omega
            rw [hsub, hlen_tk] at hle_f; exact hle_f
          clear * - hgt hcnt hk5_ge2; omega
        by_cases hie : i = jb
        · subst hie; exact le_rfl
        · have hrel := List.pairwise_iff_getElem.mp hBlex i jb hi (by clear * - hjbM hBl; omega) (by clear * - hi_le hie; omega)
          have hsp1 := s5Item_dF_eq_u1_add_O (B[i]'hi) (fun q hq => by rw [hB1 _ (List.getElem_mem _) q hq])
          have hO1 := (s5Item_u1_only_O0 (B[i]'hi) (hB1 _ (List.getElem_mem _))).1
          have hsp2 := s5Item_dF_eq_u1_add_O bj (fun q hq => by rw [hB1 _ (List.getElem_mem _) q hq])
          have hO2 := (s5Item_u1_only_O0 bj (hB1 _ (List.getElem_mem _))).1
          dsimp only [s5LexItems] at hrel; dsimp only [bj] at hbj5' hsp2 hO2 ⊢; clear * - hrel h5 hbj5' hsp1 hO1 hsp2 hO2; omega
      have hcj_le_C : ∀ it ∈ Cn, cj.u1 ≤ it.u1 := fun it hit => by
        have hcj_le_4 : ∀ w ∈ C, w.deg = 4 → cj.u1 ≤ w.u1 := fun w hw hw4 => by
          rcases List.getElem_of_mem hw with ⟨i, hi, rfl⟩
          have hi_le : i ≤ jc := by
            by_contra hgt
            have hcnt : i + 1 ≤ a4 := by
              have hsub : (C.take (i + 1)).filter (fun z => decide (z.deg = 4)) = C.take (i + 1) :=
                List.filter_eq_self.mpr (fun x hx => by
                  rcases List.mem_iff_getElem.mp hx with ⟨r, hr, rfl⟩
                  simp only [List.length_take] at hr; simp only [List.getElem_take, decide_eq_true_eq]
                  have hle4 : (C[r]'(by clear * - hr hi; omega)).deg ≤ 4 := by
                    rcases hCrng _ (List.getElem_mem (l := C) (n := r) (by clear * - hr hi; omega)) with ⟨h4, _⟩ | ⟨h3, _⟩
                    · clear * - h4; omega
                    · clear * - h3; omega
                  by_cases hre : r = i; subst hre; exact hw4
                  have hge4 := list_pairwise_ge_getElem hCpw (i := r) (j := i) (by clear * - hr hre; omega) hi
                  clear * - hle4 hge4 hw4; omega)
              have hlen_tk : (C.take (i + 1)).length = i + 1 := by rw [List.length_take, min_eq_left (by clear * - hi; omega)]
              have hle_f : ((C.take (i + 1)).filter (fun z => decide (z.deg = 4))).length ≤ a4 := by
                dsimp only [a4]; conv_rhs => rw [← List.take_append_drop (i + 1) C]
                rw [List.filter_append, List.length_append]; omega
              rw [hsub, hlen_tk] at hle_f; exact hle_f
            clear * - hgt hcnt ha4_ge4; omega
          by_cases hie : i = jc
          · subst hie; exact le_rfl
          · have hrel := List.pairwise_iff_getElem.mp hClex i jc hi (by clear * - hjcM hCl; omega) (by clear * - hi_le hie; omega)
            have hO1 : s5ItemO (C[i]'hi) = 0 := by
              rcases hCrng _ (List.getElem_mem _) with ⟨_, h0⟩ | ⟨h3, _⟩; exact h0; exfalso; clear * - h3 hw4; omega
            have hO2 : s5ItemO cj = 0 := by
              rcases hCrng cj (List.getElem_mem _) with ⟨_, h0⟩ | ⟨h3, _⟩
              · exact h0
              · exfalso; clear * - h3 hcj4'; omega
            have hsp1 := s5Item_dF_eq_u1_add_O (C[i]'hi) (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
            have hsp2 := s5Item_dF_eq_u1_add_O cj (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
            dsimp only [s5LexItems] at hrel; dsimp only [cj] at hcj4' hO2 hsp2 ⊢; clear * - hrel hw4 hcj4' hO1 hO2 hsp1 hsp2; omega
        rcases hCn_sub it hit with rfl | hmem
        · rw [hc0'_u1]; exact hcj_le_4 c0 (List.getElem_mem _) hch4
        · rcases hCrng it hmem with ⟨h4, _⟩ | ⟨_, hO⟩
          · exact hcj_le_4 it hmem h4
          · exact hC4_le_O cj (List.getElem_mem _) hcj4 it hmem hO
      have hc0_ge_4 : ∀ y ∈ C, y.deg = 4 → y.u1 ≤ c0.u1 := fun y hy hy4 => by
        rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
        cases i with
        | zero => exact le_rfl
        | succ j =>
          have hrel := List.pairwise_iff_getElem.mp hClex 0 (j + 1) (by clear * - hM4 hCl; omega) hi (by omega)
          have hO0 : s5ItemO c0 = 0 := by
            rcases hCrng c0 (List.getElem_mem _) with ⟨_, h0⟩ | ⟨h3, _⟩
            · exact h0
            · exfalso; clear * - h3 hch4'; omega
          have hOi : s5ItemO (C[j + 1]'hi) = 0 := by
            rcases hCrng _ (List.getElem_mem _) with ⟨_, h0⟩ | ⟨h3, _⟩
            · exact h0
            · exfalso; clear * - h3 hy4; omega
          have hsp0 := s5Item_dF_eq_u1_add_O c0 (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
          have hspi := s5Item_dF_eq_u1_add_O (C[j + 1]'hi) (fun q hq => (hCops _ (List.getElem_mem _) q hq).1)
          dsimp only [s5LexItems] at hrel; dsimp only [c0, hc] at hch4' hO0 hsp0 ⊢; clear * - hrel hch4' hy4 hO0 hOi hsp0 hspi; omega
      have hC4_le_On : ∀ y ∈ Cn, y.deg = 4 → ∀ z ∈ Cn, 0 < s5ItemO z → y.u1 ≤ z.u1 := fun y hy hy4 z hz hzO => by
        have hyC : y ∈ C := by
          rcases hCn_sub y hy with rfl | hm
          · exfalso; dsimp only [c0'] at hy4; clear * - hy4 hch4' hbj5' hcj4'; omega
          · exact hm
        rcases hCn_sub z hz with rfl | hm
        · rw [hc0'_u1]; exact hc0_ge_4 y hyC hy4
        · exact hC4_le_O y hyC hy4 z hm hzO
      have hcnt_B5 : (Bn.filter (fun z => decide (z.deg = 5))).length = k5 - 1 := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 5)).card) hBneq
        simp only [Multiset.filter_cons, hbj5', ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
          Multiset.filter_coe, Multiset.coe_card] at h1
        dsimp only [k5]; clear * - h1; omega
      have hcnt_Bge3 : (Bn.filter (fun z => decide (3 ≤ z.deg))).length = kge3 - 1 := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => 3 ≤ z.deg)).card) hBneq
        have hbj3 : 3 ≤ bj.deg := by clear * - hbj5'; omega
        simp only [Multiset.filter_cons, hbj3, ↓reduceIte, Multiset.card_add, Multiset.card_singleton,
          Multiset.filter_coe, Multiset.coe_card] at h1
        dsimp only [kge3]; clear * - h1; omega
      have hcnt_C4 : (Cn.filter (fun z => decide (z.deg = 4))).length = a4 - 2 := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 4)).card) hCneq
        have hc0'_ne4 : ¬ (c0'.deg = 4) := by dsimp only [c0']; clear * - hch4' hbj5' hcj4'; omega
        simp only [Multiset.filter_cons, hcj4', hch4', hc0'_ne4, ↓reduceIte, Multiset.card_add,
          Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h1
        dsimp only [a4]; clear * - h1; omega
      have hB_inv_step : ∀ it ∈ Bn, it.deg = 5 → max B_max bj.u1 ≤ it.u1 := fun it hit h5 =>
        max_le (hBmax it (hBn_sub it hit) h5) (hbj_le_5 it hit h5)
      have hbj_le_b1 : bj.u1 + 1 ≤ b₁ := by
        have hC_ge3 : 3 * M ≤ (C.map S5Item.deg).sum := by
          have h1 := list_length_mul_le_sum (L := C.map S5Item.deg) (a := 3) (fun x hx => by
            rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
            rcases hCrng z hz with ⟨h4, _⟩ | ⟨h3, _⟩ <;> omega)
          simp only [List.length_map, hCl] at h1; clear * - h1; omega
        have h2bj : 2 * bj.u1 ≤ s5ItemsDF B := by
          have hsum2 : (B[0]'(by clear * - hM4 hBl; omega)).dF + bj.dF ≤ s5ItemsDF B := by
            have h1 : (B.map S5Item.dF).sum = ∑ i : Fin M, (B[i.val]'(by clear * - i hBl; omega)).dF := by
              rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBl]); intro i hi _; simp
            dsimp only [s5ItemsDF]; rw [h1]
            have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin M => (B[i.val]'(by clear * - i hBl; omega)).dF)
              (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨jb, hjbM⟩} : Finset (Fin M)))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hk5_ge2; omega)] at hle
            exact hle
          have hsp := s5Item_dF_eq_u1_add_O bj (fun q hq => by rw [hB1 _ (List.getElem_mem _) q hq])
          clear * - hsum2 hB0_ge_bj hsp; omega
        clear * - hC_ge3 hs1 hs2 hubB h2bj; omega
      have hBmax_b1_n : max B_max bj.u1 + 1 ≤ b₁ := by clear * - hBmax_b1 hbj_le_b1; omega
      have hC_inv_step : ∀ it ∈ Cn, max C_max cj.u1 ≤ it.u1 := fun it hit =>
        max_le (by
          rcases hCn_sub it hit with rfl | hm
          · rw [hc0'_u1]; exact hCmax c0 (List.getElem_mem _)
          · exact hCmax it hm) (hcj_le_C it hit)
      have hDm1_le : max Dm (2 + bj.u1 + cj.u1) ≤ 2 ∨ max Dm (2 + bj.u1 + cj.u1) ≤ 2 + max B_max bj.u1 + max C_max cj.u1 := by
        by_cases hle2 : max Dm (2 + bj.u1 + cj.u1) ≤ 2
        · exact Or.inl hle2
        · right; rcases hDm_le with hD2 | hDBC
          · clear * - hD2; omega
          · clear * - hDBC; omega
      have ha4_bud_n : (Bn.filter (fun z => decide (3 ≤ z.deg))).length +
          ((Bn.filter (fun z => decide (z.deg = 5))).length - c₁) + 2 ≤
          (Cn.filter (fun z => decide (z.deg = 4))).length := by
        rw [hcnt_Bge3, hcnt_B5, hcnt_C4]; clear * - ha4_bud hk5_gt_c1 hk5_le_ge3; omega
      rcases ih Bn Cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 (by clear * - hDm1; omega)
          hBnl hCnl hBnlex hCnlex hBnall hCnall hBn_rng hCn_rng hBn0_5 hBn1 hCnops hBnd2
          hB_inv_step hBmax_b1_n hC_inv_step hC4_le_On hDm1_le hDm1_ex ha4_bud_n
          (by simpa [hbj5'] using hs1n) (by simpa [hbj5'] using hs2n)
          (by simpa [hbj5'] using hsrcn) (by simpa [hbj5'] using hsrbn)
          (by simpa [hbj5'] using hubBn) with
        ⟨Bf, Cf, Mf, srf, Dmf, B_maxf, C_maxf, hMf3, hMfle, hBfl, hCfl, hDmf1, hBflex, hCflex,
         hBfall, hCfall, hBfrng, hCfrng, hBf0, hCf0, hBf1, hCfops, hBfd2, hBfmax, hBmaxf_b1, hCfmax,
         hDmf_le, hDmf3, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hubBf, hdonef⟩
      exact ⟨Bf, Cf, Mf, srf, Dmf, B_maxf, C_maxf, hMf3, by clear * - hMfle hM4; omega, hBfl, hCfl, hDmf1,
        hBflex, hCflex, hBfall, hCfall, hBfrng, hCfrng, hBf0, hCf0, hBf1, hCfops, hBfd2, hBfmax, hBmaxf_b1, hCfmax,
        hDmf_le, hDmf3, hs1f, hs2f, hwmf.trans hwmn, hcmf.trans hcmn,
        by clear * - hdsf hdsn hbj5'; omega, by clear * - hdff hdf_n hM4; omega,
        hsrcf, hsrbf, hubBf, hdonef⟩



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

/-- Universal F3-A low-regime Dm >= 3 (on_c / bswap) theta-certificate producer. -/
def H3 : Prop :=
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

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma list_perm_pullback_tags {α β : Type*} [DecidableEq β]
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

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma list_zip_ones_sum {β : Type*} [DecidableEq β] (xs : List ℕ) (tg : List β)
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

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma list_fin3_rep_count (q : Fin 3 → ℕ) (k : Fin 3) :
    (List.replicate (q 0) (0 : Fin 3) ++ List.replicate (q 1) 1 ++ List.replicate (q 2) 2).count k = q k := by
  fin_cases k <;> simp [List.count_append, List.count_replicate]

omit [Fact H1] [Fact H2] [Fact H3] [Fact H4] in
private lemma list_fin3_tag_sum (T : Fin 3 → List ℕ) (k : Fin 3) :
    (((T 0).map (·, (0 : Fin 3)) ++ (T 1).map (·, 1) ++ (T 2).map (·, 2)).map
      (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum = (T k).sum := by
  have aux : ∀ (a : Fin 3) (L : List ℕ),
      ((L.map (·, a)).map (fun z : ℕ × Fin 3 => if z.2 = k then z.1 else 0)).sum = if a = k then L.sum else 0 := by
    intro a L; induction L with
    | nil => simp
    | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs <;> simp
  simp only [List.map_append, List.sum_append, aux]
  fin_cases k <;> simp

omit [Fact H2] in
private lemma s5_dmge3_bridge_common {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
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
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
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
  · have hH3 : H3 := Fact.out
    dsimp only [H3] at hH3
    set n := M - 3
    have hn3 : n + 3 = M := by clear * - hM3; omega
    have hn2 : n + 2 = M - 1 := by clear * - hM3; omega
    let bi (i : Fin (n + 3)) : S5Item := bf[i.val]'(by clear * - hbfl hn3 i; omega)
    let ci (i : Fin (n + 3)) : S5Item := cf[i.val]'(by clear * - hcfl hn3 i; omega)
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
      have aux : ∀ ops : List S5Op, ((ops.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum =
          ((ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := fun ops => by
        rw [List.filter_map]; rfl
      exact aux (ci i).ops
    have hA_eq : (∑ i : Fin (n + 3), a i) = s5ItemsDF bf := by
      rw [s5ItemsDF, list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
    have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = s5ItemsDF cf := by
      simp_rw [hO_sum]; rw [s5ItemsDF, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
    have hU1_eq : (∑ i : Fin (n + 3), (O i).count 1) = s5ItemsU1 cf := by
      simp_rw [hO_u1]; rw [s5ItemsU1, list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
    have hSB_eq : (∑ i : Fin (n + 3), B i) = (bf.map S5Item.deg).sum := by
      rw [list_sum_map_eq_fin_sum bf (hbfl.trans hn3.symm)]
    have hSC_eq : (∑ i : Fin (n + 3), C i) = (cf.map S5Item.deg).sum := by
      rw [list_sum_map_eq_fin_sum cf (hcfl.trans hn3.symm)]
    have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = s5DcapAll bf cf := by
      have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
      have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp [hbfl, hcfl, hn3]); intro i hi _
        simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
      rw [h2] at h1; clear * - h1; omega
    have hbf_len_eq : ∀ i, (bi i).ops.length = a i := fun i => by
      have h1 := hbf_op1 (bi i) (List.getElem_mem _)
      have aux : ∀ ops, (∀ op ∈ ops, s5OpDF op = 1) → ops.length = s5OpsDF ops := fun ops h => by
        induction ops with | nil => rfl | cons op tl ih =>
          simp only [List.length_cons, s5OpsDF, h op (by simp), ih (fun q hq => h q (by simp [hq]))]; exact Nat.add_comm _ 1
      exact aux (bi i).ops h1
    have hbf_d2' : ∀ i, B i = 2 → a i = 0 ∨ ∃ j ≠ i, a i ≤ a j + 1 := fun i h2 => by
      rcases hbf_d2 (bi i) (List.getElem_mem _) h2 with h0 | ⟨w, hw, hle⟩
      · exact Or.inl h0
      · have hmem_e : w ∈ bf.erase (bi i) := hw
        have hmem_b : w ∈ bf := List.mem_of_mem_erase hmem_e
        by_cases hweq : w = bi i
        · subst hweq
          have hcnt2 : 2 ≤ bf.count (bi i) := by
            have h1 := List.count_pos_iff.mpr hmem_e
            rw [List.count_erase_self] at h1; clear * - h1; omega
          have h2idx : ∃ j : Fin (n + 3), j ≠ i ∧ bi j = bi i := by
            by_contra hall; push Not at hall
            have hlen : bf.length = n + 3 := hbfl.trans hn3.symm
            have hcf : bf.count (bi i) = (univ.filter (fun j : Fin (n + 3) => bi j = bi i)).card := by
              have haux : ∀ {m : ℕ} (L : List S5Item) (hL : L.length = m) (x : S5Item),
                  L.count x = (univ.filter (fun j : Fin m => L[j.val]'(hL.symm ▸ j.isLt) = x)).card := by
                intro m L hL x; induction L generalizing m with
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
                    rw [htl, ← ih hL]; by_cases hax : a = x <;> simp [hax, Nat.add_comm]
              exact haux bf hlen (bi i)
            have hsub : (univ.filter (fun j : Fin (n + 3) => bi j = bi i)) ⊆ {i} := fun j hj => by
              rw [Finset.mem_singleton]; by_contra hji; exact hall j hji (Finset.mem_filter.mp hj).2
            have hcnt1 : bf.count (bi i) ≤ 1 := hcf.symm ▸ (Finset.card_le_card hsub).trans (by simp)
            clear * - hcnt1 hcnt2; omega
          rcases h2idx with ⟨j, hji, hjeq⟩
          exact Or.inr ⟨j, hji, by dsimp only [a]; rw [hjeq]; clear * -; omega⟩
        · rcases List.getElem_of_mem hmem_b with ⟨j, hj, rfl⟩
          exact Or.inr ⟨⟨j, by clear * - hj hbfl hn3; omega⟩, fun h => hweq (by cases h; rfl), hle⟩
    specialize hH3 n p q t sr b₁ c₁ Dm B C a O
    simp only [hn3] at hH3
    rcases hH3 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hDm3
        (fun i => ⟨(hbf_all _ (List.getElem_mem _)).1, (hcf_all _ (List.getElem_mem _)).1, fun x hx => by
          rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩
          exact hcf_ops _ (List.getElem_mem _) op hop⟩)
        (fun i j hij => ⟨List.pairwise_iff_getElem.mp hbflex i.val j.val (by clear * - hbfl hn3 i; omega) (by clear * - hbfl hn3 j; omega) hij,
          by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hcflex i.val j.val (by clear * - hcfl hn3 i; omega) (by clear * - hcfl hn3 j; omega) hij⟩)
        hbf0 hcf0 hbf_d2'
        (fun i h3 hlt => by
          have h := hbf_gap (bi i) (List.getElem_mem _) h3 hlt
          simpa [B, C, bi, ci, Fin.last, hn2] using h)
        (fun i h3 hor => by
          simp_rw [hO_sum] at hor
          have h := hcf_gap (ci i) (List.getElem_mem _) h3 hor
          simpa [B, C, bi, ci, Fin.last, hn2] using h)
        hhub_all
        (by rw [hA_eq, hU1_eq]; exact hCap0.1)
        (fun i j => by dsimp only [a]; rw [hA_eq, hU1_eq, hO_u1 j]; have := hCap0.2 (bi i) (List.getElem_mem _) (ci j) (List.getElem_mem _); clear * - this; omega)
        (by rw [hA_eq, hF_eq]; exact hCap_df)
        (by rw [hF_eq]; exact hDm_ex)
        (fun i h2 => by
          rw [hO_sum i, hO_sum 0, hO_o2 i, hF_eq]
          rcases hcf_d2_top (ci i) (List.getElem_mem _) h2 with h1 | ⟨w, hw, hw3, hwle⟩ | h3
          · exact Or.inl h1
          · rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
            exact Or.inr (Or.inl ⟨⟨j, by clear * - hj hcfl hn3; omega⟩, hw3, by rw [hO_sum]; exact hwle⟩)
          · exact Or.inr (Or.inr h3))
        (by rw [hSB_eq]; exact hs1) (by rw [hSB_eq, hSC_eq]; exact hs2)
        (by rw [hA_eq, hF_eq]; exact hsum_f) hsrc (by rw [hA_eq]; exact hub_b)
        (fun ⟨hsr', hb1', hc1', hall⟩ => hna3 ⟨fun it hit => by
            rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, by clear * - hi hbfl hn3; omega⟩).1,
          fun it hit => by
            rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact (hall ⟨i, by clear * - hi hcfl hn3; omega⟩).2,
          hsr', hb1', hc1'⟩)
        (by rw [hdc_eq]; exact hsr) with
      ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T,
       hQT, hd0, hj, hsr_eq, hkb, hkc, hB0, hC0, hI, hm, hK0, hK1, hK2, hW⟩
    have htg_c : ∀ i : Fin (n + 3), ∃ tg : List (Fin 3),
        tg.length = (ci (σ i)).ops.length ∧
        (((ci (σ i)).ops.map s5OpDF).zip tg).Perm
          ((T i 0).map (·, (0 : Fin 3)) ++ (T i 1).map (·, 1) ++ (T i 2).map (·, 2)) := fun i => by
      refine list_perm_pullback_tags (ci (σ i)).ops s5OpDF _ ?_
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
      rw [list_zip_ones_sum _ _ (by simp [htgb_len i]) (fun x hx => by
        rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hbf_op1 _ (List.getElem_mem _) op hop) k]
      exact list_fin3_rep_count (Q i) k
    have htgc_sum : ∀ i (k : Fin 3),
        ((((Cp i).ops.map s5OpDF).zip (tgc i)).map (fun z => if z.2 = k then z.1 else 0)).sum = (T i k).sum := fun i k => by
      rw [((htgc_perm i).map (fun z => if z.2 = k then z.1 else 0)).sum_eq]
      exact list_fin3_tag_sum (T i) k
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
          rw [list_fin3_rep_count (Q u.succ), (hI u).2.2.1] at hpos; clear * - hpos; omega)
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
  · refine s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 ?_ hs1 hs2 hsum_f hsrc hsrb hsr hd
    intro h0 _; clear * - h0 hDm_ex hDm3; omega

omit [Fact H2] in
private lemma s5_F3A_terminal_Dmge3_on_c {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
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
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hn3 : (M - 3) + 3 = M := by clear * - hM3; omega
  have hO_o2 : ∀ it : S5Item, ((it.ops.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum = s5ItemO it := fun it => by
    rw [List.filter_map]; rfl
  have hO_u1 : ∀ it : S5Item, (it.ops.map s5OpDF).count 1 = it.u1 := fun it => by
    have aux : ∀ ops : List S5Op, (ops.map s5OpDF).count 1 = (ops.filter (fun op => decide (s5OpDF op = 1))).length := fun ops => by
      induction ops with | nil => rfl | cons x r ih =>
        simp only [List.map_cons, List.count_cons, List.filter_cons]
        by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
    exact aux it.ops
  refine s5_dmge3_bridge_common hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex
    hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap ?_
    hCap0 hCap_df hDm_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
  rcases hDm_hub with h0 | ⟨⟨y, hy, hyDm⟩, hall⟩
  · exact Or.inl (Or.inl h0)
  · rcases List.getElem_of_mem hy with ⟨j, hj, rfl⟩
    refine Or.inr (Or.inr ⟨⟨⟨j, by clear * - hj hcfl hn3; omega⟩, ?_⟩, fun i hpos => ?_, Or.inl fun i hpos => ?_⟩)
    · dsimp only; simpa only [hO_o2] using hyDm
    · dsimp only at hpos; rw [hO_o2] at hpos; exact (hall _ (List.getElem_mem _) hpos).1
    · dsimp only at hpos ⊢; rw [hO_o2] at hpos; rw [hO_u1]; exact (hall _ (List.getElem_mem _) hpos).2

omit [Fact H2] in
private lemma s5_F3A_terminal_Dmge3_bswap {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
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
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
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
  refine s5_dmge3_bridge_common hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex
    hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap ?_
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


private lemma s5_F3A_b4_cge4_yc3_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4)
    (hcf0 : 4 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
    (hcf_last : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 3)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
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
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨(hbf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hbf0; omega
    | succ j => have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  have hc_ge3 : ∀ it ∈ cf, 3 ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; clear * - hcf_last; omega
    have := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
    clear * - this hcf_last; omega
  rcases s5_list_432_counts hbpw hbrng with ⟨hbtot, hbsum2, hb4g, hb3g, hb2g⟩
  let k := (bf.filter (fun z => decide (z.deg = 4))).length
  let m := (bf.filter (fun z => decide (z.deg = 3))).length
  let c4 := (cf.filter (fun z => decide (4 ≤ z.deg))).length
  have hbs2_eq : 2 * k + m = 1 + sr + c₁ := by
    have h1 := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
    dsimp only [k, m]; clear * - h1 hbsum2 hs1 hbfl; omega
  have hc_sub2_sum : (cf.map (fun z => z.deg - 2)).sum = 1 + sr + b₁ := by
    have h1 := list_sum_sub2_items cf (fun it hit => (hcf_all it hit).1)
    clear * - h1 hs1 hs2 hcfl; omega
  have hc_M_c4 : M + c4 ≤ 1 + sr + b₁ := by
    have h1 : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg) →
        L.length + (L.filter (fun z => decide (4 ≤ z.deg))).length ≤ (L.map (fun z => z.deg - 2)).sum := fun L => by
      induction L with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hge3; have ha := hge3 a (by simp); have htl := ih (fun z hz => hge3 z (by simp [hz]))
        by_cases h4 : 4 ≤ a.deg <;> (simp [h4]; clear * - ha htl h4; omega)
    have h2 := h1 cf hc_ge3; rw [hcfl] at h2; dsimp only [c4]; clear * - h2 hc_sub2_sum; omega
  have hc4_le_bud : c4 ≤ b₁ + c₁ - 2 := by clear * - hc_M_c4 hsrc; omega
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
    clear * - h2b1 hub_b hc_M_c4; omega
  have hc4_take : ∀ i (hi : i < M), i < c4 → 4 ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg := fun i hi hlt => by
    by_contra hlt4
    have h3 : (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 3 := by clear * - hlt4; omega
    have hsp : cf = cf.take i ++ cf.drop i := (List.take_append_drop i cf).symm
    have hdrop : (cf.drop i).filter (fun z => decide (4 ≤ z.deg)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq]
        cases j with
        | zero => simp; clear * - h3; omega
        | succ r =>
          have := list_pairwise_ge_getElem hcpw (i := i) (j := i + (r + 1)) (by omega)
            (by simp [hcfl] at hj; clear * - hj hcfl; omega)
          clear * - this h3; omega)
    have hle : c4 ≤ i := by
      dsimp only [c4]; conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
      have := List.length_filter_le (fun z : S5Item => decide (4 ≤ z.deg)) (cf.take i)
      rw [List.length_take] at this; clear * - this; omega
    clear * - hle hlt; omega
  have hdcap_ge : min k c4 + k + m - 1 ≤ s5DcapAll bf cf := by
    have hkm_le_M : k + m ≤ M := by dsimp only [k, m]; clear * - hbtot hbfl; omega
    have h1_le_k : 1 ≤ k := by
      have : bf[0]'(by clear * - hM4 hbfl; omega) ∈ bf.filter (fun z => decide (z.deg = 4)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hbf0]⟩
      exact List.length_pos_iff_exists_mem.mpr ⟨_, this⟩
    have h1_le_c4 : 1 ≤ c4 := by
      have : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cf.filter (fun z => decide (4 ≤ z.deg)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcf0]⟩
      exact List.length_pos_iff_exists_mem.mpr ⟨_, this⟩
    dsimp only [s5DcapAll, s5DcapInt]
    have hhead : 1 ≤ min ((bf.headD ⟨3, []⟩).deg - 3) ((cf.headD ⟨3, []⟩).deg - 3) := by
      cases hb : bf with | nil => simp [hb] at hbfl; omega | cons _ _ =>
      cases hc : cf with | nil => simp [hc] at hcfl; omega | cons _ _ =>
        simp [hb] at hbf0; simp [hc] at hcf0; simp [hbf0]; clear * - hcf0; omega
    have hzip : ((bf.tail.zip cf.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M - 1), min ((bf[i.val + 1]'(by clear * - i hbfl; omega)).deg - 2)
          ((cf[i.val + 1]'(by clear * - i hcfl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
    rw [hzip]
    have hge : ∑ i : Fin (M - 1), ((if i.val + 1 < min k c4 then 1 else 0) + (if i.val + 1 < k + m then 1 else 0)) ≤
        ∑ i : Fin (M - 1), min ((bf[i.val + 1]'(by clear * - i hbfl; omega)).deg - 2)
          ((cf[i.val + 1]'(by clear * - i hcfl; omega)).deg - 2) :=
      Finset.sum_le_sum (fun i _ => by
        have hci3 := hc_ge3 _ (List.getElem_mem (l := cf) (n := i.val + 1) (by clear * - i hcfl; omega))
        by_cases h1 : i.val + 1 < min k c4
        · have h2 : i.val + 1 < k + m := by clear * - h1; omega
          simp only [h1, h2, ↓reduceIte]
          have hbi4 := hb4g (i.val + 1) (by clear * - i hbfl; omega) (by clear * - h1; omega)
          have hci4 := hc4_take (i.val + 1) (by clear * - i; omega) (by clear * - h1; omega)
          clear * - hbi4 hci4; omega
        · by_cases h2 : i.val + 1 < k + m
          · simp only [h1, h2, ↓reduceIte]
            have hbi3 : 3 ≤ (bf[i.val + 1]'(by clear * - i hbfl; omega)).deg := by
              by_cases h4 : i.val + 1 < k
              · rw [hb4g (i.val + 1) (by clear * - i hbfl; omega) h4]; omega
              · rw [hb3g (i.val + 1) (by clear * - i hbfl; omega) (by clear * - h4; omega) h2]
            clear * - hbi3 hci3; omega
          · simp [h1, h2])
    rw [Finset.sum_add_distrib] at hge
    have hcard_f : ∀ n, 1 ≤ n → n ≤ M → ∑ i : Fin (M - 1), (if i.val + 1 < n then 1 else 0) = n - 1 := fun n hn1 hnM => by
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < n)).card = (Finset.range (n - 1)).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi hn1; omega))
          (fun _ _ _ _ h => Fin.ext h) (fun r hr => by
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r, by clear * - hr' hnM; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hr' hn1; omega, rfl⟩)
      rw [hbij, Finset.card_range]
    have hc1m := hcard_f (min k c4) (by clear * - h1_le_k h1_le_c4; omega) (by clear * - hkm_le_M; omega)
    have hc2m := hcard_f (k + m) (by clear * - h1_le_k; omega) hkm_le_M
    clear * - hhead hge hc1m hc2m h1_le_k h1_le_c4; omega
  have hkc4_gap : c4 + c₁ < k := by clear * - hbs2_eq hdcap_ge hover; omega
  have hcl3_init : (k - c₁) + 3 ≤ (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length := by
    have hsplit : (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops = []))).length +
        (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops ≠ []))).length + c4 = M := by
      rw [← hcfl]; dsimp only [c4]; clear * - hc_ge3
      induction cf with
      | nil => simp
      | cons a tl ih =>
        have ha := hc_ge3 a (by simp); have htl := ih (fun z hz => hc_ge3 z (by simp [hz]))
        by_cases h4 : 4 ≤ a.deg
        · have hne3 : a.deg ≠ 3 := by clear * - h4; omega
          have hnf1 : ¬ (a.deg = 3 ∧ a.ops = []) := fun h => hne3 h.1
          have hnf2 : ¬ (a.deg = 3 ∧ a.ops ≠ []) := fun h => hne3 h.1
          simp only [List.filter_cons, decide_eq_true h4, decide_eq_false hnf1, decide_eq_false hnf2,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]
          clear * - htl; omega
        · have h3 : a.deg = 3 := by clear * - ha h4; omega
          by_cases hnil : a.ops = []
          · have ht1 : a.deg = 3 ∧ a.ops = [] := ⟨h3, hnil⟩
            have hf2 : ¬ (a.deg = 3 ∧ a.ops ≠ []) := fun h => h.2 hnil
            simp only [List.filter_cons, decide_eq_false h4, decide_eq_true ht1, decide_eq_false hf2,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            clear * - htl; omega
          · have hf1 : ¬ (a.deg = 3 ∧ a.ops = []) := fun h => hnil h.2
            have ht2 : a.deg = 3 ∧ a.ops ≠ [] := ⟨h3, hnil⟩
            simp only [List.filter_cons, decide_eq_false h4, decide_eq_false hf1, decide_eq_true ht2,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            clear * - htl; omega
    have hdirty_le : (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops ≠ []))).length ≤ s5ItemsU1 cf := by
      dsimp only [s5ItemsU1]
      have hsub := list_filter_sum_le (L := cf) (f := s5ItemU1) (p := fun z => decide (z.deg = 3 ∧ z.ops ≠ []))
      have hlb := list_length_mul_le_sum (L := (cf.filter (fun z => decide (z.deg = 3 ∧ z.ops ≠ []))).map s5ItemU1) (a := 1)
        (fun x hx => by
          rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
          have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
          cases hop : z.ops with
          | nil => exact absurd hop hm.2.2
          | cons op rest =>
            have h1 := hcf_op1 z hm.1 op (by simp [hop])
            simp [s5ItemU1, hop, h1])
      simp only [List.length_map, mul_one] at hlb; clear * - hsub hlb; omega
    clear * - hsplit hdirty_le hub_c hbs2_eq hkc4_gap; omega
  have hO0_init : (cf.filter (fun z => decide (z.deg = 3 ∧ 0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro z hz; have h0 := (s5Item_u1_only_O0 z (hcf_op1 z hz)).1; simp [h0]
  rcases s5_F3A_b4_cge4_yc3_loop M (Dm := 1) (B_hi := 0) bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbrng hbf0 (by clear * - hcf0; omega) hbf_op1
      (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega)
      (fun it hit hOpos => by have := (s5Item_u1_only_O0 it (hcf_op1 it hit)).1; clear * - this hOpos; omega)
      (fun it hit hne _ _ => hcf_gap it hit hne)
      (fun it hit hd2 => by have := hc_ge3 it hit; clear * - this hd2; omega)
      (fun _ => hc_ge3) hbf_d2 hbig_init (by rw [hO0_init]; clear * - hc4_le_bud; omega)
      (by clear * - hcl3_init; omega) (fun _ => hcl3_init)
      (fun _ _ _ => Nat.zero_le _) (by omega) (fun h => by omega) hs1 hs2 hsrc hsrb hub_b with
    ⟨bf', cf', M', srf, Dm', B_hi', hM3', hM'_le, hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
     hbfrng', hbf0', hcf0', hbf1', hcfops', hcfOgap', hcf0gap', hcf2inv', hbfd2', hBhi', hDm3',
     hDm_le', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hubb', hdone'⟩
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by
    clear * - hsum_f hdf'; omega
  have hd' : d = p + q + t + srf + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hd hds'; omega
  have hsol : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS bf' + s5ItemsDS cf') 1 ∧
      fullCycleType y = s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hDm2 : Dm' ≤ 2
    · exact s5_F3A_terminal_Dm2_gen hM3' hp2 hpq hq3 hqt hb1 hc1 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' (by clear * - hbf0'; omega) hcfall' hcf0'
        (fun it hit op hop => by rw [hbf1' it hit op hop]; omega)
        (fun it hit op hop => le_trans (hcfops' it hit op hop).2 hDm2)
        hs1' hs2' hsum_f' hsrc' hsrb'
        (fun i hi hd2 => by
          rcases hbfd2' _ (List.getElem_mem _) hd2 with h0 | ⟨w, hwer, hzw⟩
          · omega
          · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf') (n := i) (by clear * - hi hbfl'; omega)))
            have hsum := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hms
            rw [Multiset.coe_erase] at hsum
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwer)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega)
        (fun i hi hd2 => by
          have hi0 : 0 < i := by
            by_contra hz; have h0 : i = 0 := by clear * - hz; omega
            subst h0; clear * - hd2 hcf0'; omega
          have hpair : (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF + (cf'[i]'(by clear * - hi hcfl'; omega)).dF ≤ s5ItemsDF cf' := by
            rcases List.exists_cons_of_ne_nil (l := cf') (by intro h; subst h; simp at hcfl'; omega) with ⟨a, tl, rfl⟩
            simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
            have hi_tl : i - 1 < tl.length := by simp at hcfl'; clear * - hi hi0 hcfl'; omega
            have heq_i : (a :: tl)[i]'(by clear * - hi hcfl'; omega) = tl[i - 1]'hi_tl := by
              cases i with | zero => omega | succ j => rfl
            rw [heq_i]
            have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i - 1) hi_tl))
            omega
          have h2inv := hcf2inv' _ (List.getElem_mem (l := cf') (n := i) (by clear * - hi hcfl'; omega)) hd2
          have hsp := s5Item_dF_eq_u1_add_O (cf'[i]'(by clear * - hi hcfl'; omega))
            (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
          clear * - hpair h2inv hsp hDm2; omega)
        (Or.inr (Or.inr (Or.inl (by clear * - hbf0'; omega))))
        (fun _ ⟨h3, _⟩ => by clear * - h3 hbf0'; omega)
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega)); clear * - this hbf0'; omega)
        hdone' hd'
    · have hDm3 : 3 ≤ Dm' := by clear * - hDm2; omega
      rcases hDm3' hDm3 with ⟨hBhi_b1, y_dm, hy_dm_in, hy_dm_O⟩
      have hbf0_u1 : (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF = (bf'[0]'(by clear * - hM3' hbfl'; omega)).u1 :=
        (s5Item_u1_only_O0 _ (hbf1' _ (List.getElem_mem _))).2.symm
      have hBhi_le0 : B_hi' ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF := by
        rw [hbf0_u1]; exact hBhi' _ (List.getElem_mem _) hbf0'
      have hBhi_leDb : B_hi' ≤ s5ItemsDF bf' := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega)))
        dsimp only [s5ItemsDF]; clear * - this hBhi_le0; omega
      have hCap0 : 2 * (Dm' - 1) ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' := by
        clear * - hDm_le' hBhi_b1 hBhi_leDb hc1; omega
      have hDc_ge : s5ItemsU1 cf' + Dm' ≤ s5ItemsDF cf' := by
        have hsum_O : s5ItemsDF cf' = s5ItemsU1 cf' + (cf'.map s5ItemO).sum := by
          dsimp only [s5ItemsDF, s5ItemsU1]
          have h1 : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
              (L.map S5Item.dF).sum = (L.map S5Item.u1).sum + (L.map s5ItemO).sum := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro hall; have ha := s5Item_dF_eq_u1_add_O a (hall a (by simp))
              have htl := ih (fun it hit => hall it (by simp [hit]))
              simp only [List.map_cons, List.sum_cons]; clear * - ha htl; omega
          exact h1 cf' (fun it hit op hop => (hcfops' it hit op hop).1)
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemO) hy_dm_in)
        clear * - hsum_O hle hy_dm_O; omega
      exact s5_F3A_terminal_Dmge3_on_c hM3' hp2 hpq hq3 hqt hb1 hc1 hDm3 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' hcfall' (by clear * - hbf0'; omega) hcf0' hbf1' hcfops' hbfd2'
        (fun it _ h3 _ => by have := (hcfall' _ (List.getElem_mem (l := cf') (n := M' - 1) (by clear * - hM3' hcfl'; omega))).1; clear * - this h3 hbf0'; omega)
        (fun it hit h3 hgt => by
          by_cases hO : 0 < s5ItemO it
          · have h1 := hcfOgap' it hit hO h3
            have h2 := (hbfall' _ (List.getElem_mem (l := bf') (n := M' - 1) (by clear * - hM3' hbfl'; omega))).1
            clear * - h1 h2; omega
          · have hO0 : s5ItemO it = 0 := by clear * - hO; omega
            have hne : it.ops ≠ [] := by
              intro hnil; have hd0 : it.dF = 0 := by simp [S5Item.dF, hnil, s5OpsDF]
              rcases hgt with h1 | ⟨_, h2⟩
              · clear * - h1 hd0; omega
              · clear * - h2 hd0; omega
            exact hcf0gap' it hit hne hO0 h3)
        (Or.inl (by clear * - hDm_le' hBhi_le0; omega))
        ⟨hCap0, fun it_b hit_b it_c hit_c => by
          have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit_b)
          have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hit_c)
          dsimp only [s5ItemsDF, s5ItemsU1, S5Item.u1] at hb hc ⊢; clear * - hDm_le' hBhi_b1 hc1 hb hc; omega⟩
        (by clear * - hCap0 hDc_ge hDm3; omega) (by clear * - hDc_ge; omega)
        (fun it hit => by
          by_cases h3 : 3 ≤ it.deg
          · exact Or.inl ⟨it, hit, h3, by omega⟩
          · have hd2 : it.deg = 2 := by have := (hcfall' it hit).1; clear * - this h3; omega
            have h2 := hcf2inv' it hit hd2
            have hsp := s5Item_dF_eq_u1_add_O it (fun op hop => (hcfops' it hit op hop).1)
            exact Or.inl ⟨cf'[0]'(by clear * - hM3' hcfl'; omega), List.getElem_mem _, hcf0', by clear * - h2 hsp; omega⟩)
        (fun z hz hd2 => Or.inl (by
          have h2 := hcf2inv' z hz hd2
          have hsp := s5Item_dF_eq_u1_add_O z (fun op hop => (hcfops' z hz op hop).1)
          clear * - h2 hsp; omega))
        hs1' hs2' hsum_f' hsrc' hsrb' hubb'
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := bf') (n := 0) (by clear * - hM3' hbfl'; omega)); clear * - this hbf0'; omega)
        hdone' hd'
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩



private lemma s5_F3A_b3_cge5_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 3)
    (hcf0 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hcf_d2t : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 2 + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg →
      z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1)
    (h5_d2c : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg →
      3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)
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
  have _ := hover
  have hbpw := s5Lex_to_deg_pw hbflex
  have hbrng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 3 := fun it hit => by
    refine ⟨(hbf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hbf0; omega
    | succ j => have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hbf0; omega
  rcases s5_list_32_counts hbpw hbrng with ⟨hbtot, hbsum2, _, _⟩
  have hsr_c1_leM : 1 + sr + c₁ ≤ M := by
    have h1 := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
    have hle := List.length_filter_le (fun z : S5Item => decide (z.deg = 3)) bf
    clear * - h1 hbsum2 hs1 hle hbfl; omega
  have hcl2_bud : sr + 2 ≤ (cf.filter (fun z => decide (3 ≤ z.deg))).length +
      (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
    have hsp : (cf.filter (fun z => decide (3 ≤ z.deg))).length +
        (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length +
        (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length = M := by
      rw [← hcfl]; clear * - hcf_all; induction cf with
      | nil => simp
      | cons a tl ih =>
        have ha := (hcf_all a (by simp)).1; have htl := ih (fun z hz => hcf_all z (by simp [hz]))
        by_cases h3 : 3 ≤ a.deg
        · have hne2 : a.deg ≠ 2 := by clear * - h3; omega
          have hnf1 : ¬ (a.deg = 2 ∧ a.ops = []) := fun h => hne2 h.1
          have hnf2 : ¬ (a.deg = 2 ∧ a.ops ≠ []) := fun h => hne2 h.1
          simp only [List.filter_cons, decide_eq_true h3, decide_eq_false hnf1, decide_eq_false hnf2,
            Bool.false_eq_true, ↓reduceIte, List.length_cons]
          clear * - htl; omega
        · have h2 : a.deg = 2 := by clear * - ha h3; omega
          by_cases hnil : a.ops = []
          · have ht1 : a.deg = 2 ∧ a.ops = [] := ⟨h2, hnil⟩
            have hf2 : ¬ (a.deg = 2 ∧ a.ops ≠ []) := fun h => h.2 hnil
            simp only [List.filter_cons, decide_eq_false h3, decide_eq_true ht1, decide_eq_false hf2,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            clear * - htl; omega
          · have hf1 : ¬ (a.deg = 2 ∧ a.ops = []) := fun h => hnil h.2
            have ht2 : a.deg = 2 ∧ a.ops ≠ [] := ⟨h2, hnil⟩
            simp only [List.filter_cons, decide_eq_false h3, decide_eq_false hf1, decide_eq_true ht2,
              Bool.false_eq_true, ↓reduceIte, List.length_cons]
            clear * - htl; omega
    have h5 := h5_d2c hcf0
    clear * - hsp h5 hsr_c1_leM; omega
  have hc2inv_init : ∀ z ∈ cf, z.deg = 2 → s5ItemO z = 0 ∧ z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1 := fun z hz hd2 => by
    refine ⟨(s5Item_u1_only_O0 z (hcf_op1 z hz)).1, ?_⟩
    by_cases hnil : z.ops = []
    · simp [S5Item.dF, hnil, s5OpsDF]
    · have hgap := hcf_gap z hz hnil
      have hxb_le3 := (hbrng _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM4 hbfl; omega))).2
      have hcf0_eq5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 2 + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := by
        clear * - hgap hxb_le3 hcf0 hd2; omega
      exact hcf_d2t z hz hd2 hnil hcf0_eq5
  rcases s5_F3A_b3_cge5_loop M (Dm := 1) (B_hi := 0) bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbrng hbf0 (by clear * - hcf0; omega) hbf_op1
      (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega)
      (fun it hit hOpos => by have := (s5Item_u1_only_O0 it (hcf_op1 it hit)).1; clear * - this hOpos; omega)
      (fun it hit hne _ _ => hcf_gap it hit hne) hc2inv_init hbf_d2 hcl2_bud
      (fun _ _ _ => Nat.zero_le _) (by omega) (fun h => by omega) hs1 hs2 hsrc hsrb hub_b with
    ⟨bf', cf', M', srf, Dm', B_hi', hM3', hM'_le, hbfl', hcfl', hDm1', hbflex', hcflex', hbfall', hcfall',
     hbfrng', hbf0', hcf0', hbf1', hcfops', hcfOgap', hcf0gap', hcf2inv', hbfd2', hBhi', hDm3',
     hDm_le', hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb', hubb', hdone'⟩
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by clear * - hsum_f hdf'; omega
  have hd' : d = p + q + t + srf + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hd hds'; omega
  have hna3' : ¬ ((∀ it ∈ bf', it.deg = 3) ∧ (∀ it ∈ cf', it.deg = 3) ∧ srf = M' - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨_, hcf3, _⟩
    have := hcf3 _ (List.getElem_mem (l := cf') (n := 0) (by clear * - hM3' hcfl'; omega))
    clear * - this hcf0'; omega
  have hsol : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS bf' + s5ItemsDS cf') 1 ∧
      fullCycleType y = s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hDm2 : Dm' ≤ 2
    · exact s5_F3A_terminal_Dm2_gen hM3' hp2 hpq hq3 hqt hb1 hc1 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' (by clear * - hbf0'; omega) hcfall' (by clear * - hcf0'; omega)
        (fun it hit op hop => by rw [hbf1' it hit op hop]; omega)
        (fun it hit op hop => le_trans (hcfops' it hit op hop).2 hDm2)
        hs1' hs2' hsum_f' hsrc' hsrb'
        (fun i hi hd2 => by
          rcases hbfd2' _ (List.getElem_mem _) hd2 with h0 | ⟨w, hwer, hzw⟩
          · omega
          · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf') (n := i) (by clear * - hi hbfl'; omega)))
            have hsum := congrArg (fun ms : Multiset S5Item => (ms.map S5Item.dF).sum) hms
            rw [Multiset.coe_erase] at hsum
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwer)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega)
        (fun i hi hd2 => by
          have hi0 : 0 < i := by
            by_contra hz; have h0 : i = 0 := by clear * - hz; omega
            subst h0; clear * - hd2 hcf0'; omega
          have hpair : (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF + (cf'[i]'(by clear * - hi hcfl'; omega)).dF ≤ s5ItemsDF cf' := by
            rcases List.exists_cons_of_ne_nil (l := cf') (by intro h; subst h; simp at hcfl'; omega) with ⟨a, tl, rfl⟩
            simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
            have hi_tl : i - 1 < tl.length := by simp at hcfl'; clear * - hi hi0 hcfl'; omega
            have heq_i : (a :: tl)[i]'(by clear * - hi hcfl'; omega) = tl[i - 1]'hi_tl := by
              cases i with | zero => omega | succ j => rfl
            rw [heq_i]
            have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i - 1) hi_tl))
            omega
          have h2inv := hcf2inv' _ (List.getElem_mem (l := cf') (n := i) (by clear * - hi hcfl'; omega)) hd2
          clear * - hpair h2inv; omega)
        (Or.inr (Or.inr (Or.inl (by clear * - hbf0'; omega))))
        (fun _ ⟨_, h3⟩ => by clear * - h3 hcf0'; omega) hna3' hdone' hd'
    · have hDm3 : 3 ≤ Dm' := by clear * - hDm2; omega
      rcases hDm3' hDm3 with ⟨ha3_ge2, y_dm, hy_dm_in, hy_dm_O⟩
      have hbpw' := s5Lex_to_deg_pw hbflex'
      rcases s5_list_32_counts hbpw' hbfrng' with ⟨_, _, hb3g', _⟩
      have hbf1_3 : (bf'[1]'(by clear * - hM3' hbfl'; omega)).deg = 3 :=
        hb3g' 1 (by clear * - hM3' hbfl'; omega) (by clear * - ha3_ge2; omega)
      have hbf_u1_eq : ∀ it ∈ bf', it.dF = it.u1 := fun it hit =>
        (s5Item_u1_only_O0 it (hbf1' it hit)).2.symm
      have hBhi_le0 : B_hi' ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF := by
        rw [hbf_u1_eq _ (List.getElem_mem _)]; exact hBhi' _ (List.getElem_mem _) hbf0'
      have hBhi_le1 : B_hi' ≤ (bf'[1]'(by clear * - hM3' hbfl'; omega)).dF := by
        rw [hbf_u1_eq _ (List.getElem_mem _)]; exact hBhi' _ (List.getElem_mem _) hbf1_3
      have h2Bhi_leDb : 2 * B_hi' ≤ s5ItemsDF bf' := by
        have hpair : (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF + (bf'[1]'(by clear * - hM3' hbfl'; omega)).dF ≤ s5ItemsDF bf' := by
          rcases List.exists_cons_of_ne_nil (l := bf') (by intro h; subst h; simp at hbfl'; omega) with ⟨a, tl, rfl⟩
          rcases List.exists_cons_of_ne_nil (l := tl) (by intro h; subst h; simp at hbfl'; clear * - hbfl' hM3'; omega) with ⟨b, rest, rfl⟩
          simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]; omega
        clear * - hpair hBhi_le0 hBhi_le1; omega
      have hCap0 : 2 * (Dm' - 1) ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' := by
        clear * - hDm_le' h2Bhi_leDb hb1 hc1; omega
      have hDc_ge : s5ItemsU1 cf' + Dm' ≤ s5ItemsDF cf' := by
        have hsum_O : s5ItemsDF cf' = s5ItemsU1 cf' + (cf'.map s5ItemO).sum := by
          dsimp only [s5ItemsDF, s5ItemsU1]
          have h1 : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, 1 ≤ s5OpDF op) →
              (L.map S5Item.dF).sum = (L.map S5Item.u1).sum + (L.map s5ItemO).sum := fun L => by
            induction L with
            | nil => intro _; simp
            | cons a tl ih =>
              intro hall; have ha := s5Item_dF_eq_u1_add_O a (hall a (by simp))
              have htl := ih (fun it hit => hall it (by simp [hit]))
              simp only [List.map_cons, List.sum_cons]; clear * - ha htl; omega
          exact h1 cf' (fun it hit op hop => (hcfops' it hit op hop).1)
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemO) hy_dm_in)
        clear * - hsum_O hle hy_dm_O; omega
      exact s5_F3A_terminal_Dmge3_on_c hM3' hp2 hpq hq3 hqt hb1 hc1 hDm3 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' hcfall' (by clear * - hbf0'; omega) (by clear * - hcf0'; omega) hbf1' hcfops' hbfd2'
        (fun it _ h3 _ => by have := (hcfall' _ (List.getElem_mem (l := cf') (n := M' - 1) (by clear * - hM3' hcfl'; omega))).1; clear * - this h3 hbf0'; omega)
        (fun it hit h3 hgt => by
          by_cases hO : 0 < s5ItemO it
          · have h1 := (hcfOgap' it hit hO).2
            have h2 := (hbfall' _ (List.getElem_mem (l := bf') (n := M' - 1) (by clear * - hM3' hbfl'; omega))).1
            clear * - h1 h2; omega
          · have hO0 : s5ItemO it = 0 := by clear * - hO; omega
            have hne : it.ops ≠ [] := by
              intro hnil; have hd0 : it.dF = 0 := by simp [S5Item.dF, hnil, s5OpsDF]
              rcases hgt with h1 | ⟨_, h2⟩
              · clear * - h1 hd0; omega
              · clear * - h2 hd0; omega
            exact hcf0gap' it hit hne hO0 h3)
        (Or.inl (by clear * - hDm_le' hBhi_le0; omega))
        ⟨hCap0, fun it_b hit_b it_c hit_c => by
          rcases List.getElem_of_mem hit_b with ⟨ib, hib, rfl⟩
          have hsum_b : (bf'[ib]'hib).dF + B_hi' ≤ s5ItemsDF bf' := by
            have hof : s5ItemsDF bf' = ∑ k : Fin M', (bf'[k.val]'(by clear * - k hbfl'; omega)).dF := by
              dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl']); intro k hk _; simp
            rw [hof]
            by_cases hib0 : ib = 0
            · subst hib0
              have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M' => (bf'[k.val]'(by clear * - k hbfl'; omega)).dF)
                (Finset.subset_univ ({⟨0, by clear * - hM3'; omega⟩, ⟨1, by clear * - hM3'; omega⟩} : Finset (Fin M')))
              rw [Finset.sum_pair (by intro h; simp at h)] at hle; dsimp only at hle; clear * - hle hBhi_le1; omega
            · have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M' => (bf'[k.val]'(by clear * - k hbfl'; omega)).dF)
                (Finset.subset_univ ({⟨0, by clear * - hM3'; omega⟩, ⟨ib, by clear * - hib hbfl'; omega⟩} : Finset (Fin M')))
              rw [Finset.sum_pair (by intro h; exact hib0 (congrArg Fin.val h).symm)] at hle; dsimp only at hle; clear * - hle hBhi_le0; omega
          have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hit_c)
          dsimp only [s5ItemsU1, S5Item.u1] at hc ⊢; clear * - hDm_le' hb1 hc1 hsum_b hc; omega⟩
        (by clear * - hCap0 hDc_ge hDm3; omega) (by clear * - hDc_ge; omega)
        (fun it hit => by
          by_cases h3 : 3 ≤ it.deg
          · exact Or.inl ⟨it, hit, h3, by omega⟩
          · have hd2 : it.deg = 2 := by have := (hcfall' it hit).1; clear * - this h3; omega
            have h2 := hcf2inv' it hit hd2
            exact Or.inl ⟨cf'[0]'(by clear * - hM3' hcfl'; omega), List.getElem_mem _, by clear * - hcf0'; omega, by clear * - h2 hDm3; omega⟩)
        (fun z hz hd2 => Or.inl (by have h2 := hcf2inv' z hz hd2; clear * - h2 hDm3; omega))
        hs1' hs2' hsum_f' hsrc' hsrb' hubb' hna3' hdone' hd'
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩




private lemma s5_F3A_b4_c5_xb4_flip_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_sym : ∀ it ∈ bf, s5OpsSym it.ops) (hcf_sym : ∀ it ∈ cf, s5OpsSym it.ops)
    (hbf_eq4 : ∀ it ∈ bf, it.deg = 4) (hcf0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsDF cf ≤ M + c₁)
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
  let B0 := cf.map s5ItemFlip
  let C0 := bf.map s5ItemFlip
  rcases s5ItemsFlip_agg cf hcf_sym with ⟨hB0l, hB0dg, hB0df, hB0ds, _, _, _, _, _⟩
  rcases s5ItemsFlip_agg bf hbf_sym with ⟨hC0l, hC0dg, hC0df, hC0ds, _, _, _, _, _⟩
  change B0.length = cf.length at hB0l; rw [hcfl] at hB0l
  change C0.length = bf.length at hC0l; rw [hbfl] at hC0l
  change B0.map S5Item.deg = cf.map S5Item.deg at hB0dg
  change C0.map S5Item.deg = bf.map S5Item.deg at hC0dg
  change s5ItemsDF B0 = s5ItemsDF cf at hB0df
  change s5ItemsDF C0 = s5ItemsDF bf at hC0df
  change s5ItemsDS B0 = s5ItemsDS cf at hB0ds
  change s5ItemsDS C0 = s5ItemsDS bf at hC0ds
  have hB0lex : List.Pairwise s5LexItems B0 := s5_flip_lex_pw cf hcflex hcf_sym
  have hC0lex : List.Pairwise s5LexItems C0 := s5_flip_lex_pw bf hbflex hbf_sym
  have hB0all : ∀ it ∈ B0, it.valid true := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    exact s5ItemFlip_valid a false (hcf_all a ha) (hcf_sym a ha)
  have hC0all : ∀ it ∈ C0, it.valid false := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    exact s5ItemFlip_valid a true (hbf_all a ha) (hbf_sym a ha)
  have hB0_op1 : ∀ it ∈ B0, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    rcases (s5ItemFlip_props a (hcf_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hqeq⟩
    rw [hqeq]; exact hcf_op1 a ha q hq
  have hC0_op1 : ∀ it ∈ C0, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    rcases (s5ItemFlip_props a (hbf_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hqeq⟩
    rw [hqeq]; exact hbf_op1 a ha q hq
  have hB0_rng : ∀ it ∈ B0, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    have hcpw := s5Lex_to_deg_pw hcflex
    refine ⟨(hcf_all a ha).1, ?_⟩
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    cases i with
    | zero => simp [s5ItemFlip]; exact le_of_eq hcf0
    | succ j =>
      have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
      simp only [s5ItemFlip]; clear * - this hcf0; omega
  have hC0_rng : ∀ it ∈ C0, it.deg = 4 ∧ s5ItemO it = 0 ∨ it.deg = 3 ∧ 0 < s5ItemO it := fun it hit => by
    left; rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    exact ⟨hbf_eq4 a ha, (s5Item_u1_only_O0 _ (hC0_op1 _ (List.mem_map_of_mem ha))).1⟩
  have hC0_a4 : (C0.filter (fun z => decide (z.deg = 4))).length = M := by
    rw [List.filter_eq_self.mpr (fun x hx => by simp only [decide_eq_true_eq]; rcases hC0_rng x hx with ⟨h4, _⟩ | ⟨_, hO⟩; exact h4; exfalso; have := (s5Item_u1_only_O0 x (hC0_op1 x hx)).1; clear * - this hO; omega), hC0l]
  have ha4_bud0 : (B0.filter (fun z => decide (3 ≤ z.deg))).length +
      ((B0.filter (fun z => decide (z.deg = 5))).length - b₁) + 2 ≤
      (C0.filter (fun z => decide (z.deg = 4))).length := by
    rw [hC0_a4]
    have hB0_sum : (B0.map S5Item.deg).sum = (2 * M + 1) + sr + b₁ := by
      rw [hB0dg]; clear * - hs1 hs2; omega
    have hb1_lt_k5 : b₁ < (B0.filter (fun z => decide (z.deg = 5))).length := by
      have hk5_eq : (B0.filter (fun z => decide (z.deg = 5))).length = (cf.filter (fun z => decide (z.deg = 5))).length := by
        dsimp only [B0]; rw [List.filter_map, List.length_map]; rfl
      have hdcap_eq := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl
        (by have := hbf_eq4 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM4 hbfl; omega)); clear * - this; omega)
        (by clear * - hcf0; omega)
      have hzip_sum : (((bf.map (fun it : S5Item => it.deg - 2)).zip (cf.map (fun it : S5Item => it.deg - 2))).map
          (fun p => min p.1 p.2)).sum + (cf.filter (fun z => decide (z.deg = 5))).length =
          (cf.map (fun it : S5Item => it.deg - 2)).sum := by
        have h1 : (((bf.map (fun it : S5Item => it.deg - 2)).zip (cf.map (fun it : S5Item => it.deg - 2))).map
            (fun p => min p.1 p.2)).sum =
            ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hbfl hcfl; simp [hbfl, hcfl]); intro i hi _; simp
        have h2 : (cf.filter (fun z => decide (z.deg = 5))).length =
            ∑ i : Fin M, if (cf[i.val]'(by clear * - i hcfl; omega)).deg = 5 then 1 else 0 := by
          have hcf_of : cf = List.ofFn (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
            apply List.ext_getElem (by clear * - hcfl; simp [hcfl]); intro i hi _; simp
          conv_lhs => rw [hcf_of, List.ofFn_eq_map, List.filter_map, List.length_map,
            ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
          rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext i; simp [Function.comp]
        have h3 : (cf.map (fun it : S5Item => it.deg - 2)).sum =
            ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hcfl; simp [hcfl]); intro i hi _; simp
        rw [h1, h2, h3, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hb4 := hbf_eq4 _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
        have hcf_r := hB0_rng _ (List.mem_map_of_mem (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega)))
        simp only [s5ItemFlip] at hcf_r
        split_ifs with h5 <;> (clear * - hb4 hcf_r h5; omega)
      have hsub2 := list_sum_sub2_items cf (fun it hit => (hcf_all it hit).1)
      rw [hcfl] at hsub2
      rw [hk5_eq]; clear * - hdcap_eq hzip_sum hsub2 hs1 hs2 hover; omega
    have hsum_lb : 2 * M + (B0.filter (fun z => decide (3 ≤ z.deg))).length +
        2 * (B0.filter (fun z => decide (z.deg = 5))).length ≤ (B0.map S5Item.deg).sum := by
      have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) →
          2 * L.length + (L.filter (fun z => decide (3 ≤ z.deg))).length +
          2 * (L.filter (fun z => decide (z.deg = 5))).length ≤ (L.map S5Item.deg).sum := by
        intro L; induction L with
        | nil => intro _; simp
        | cons a tl ihL =>
          intro h2; have ha := h2 a (by simp); have ihr := ihL (fun x hx => h2 x (List.mem_cons_of_mem a hx))
          simp only [List.length_cons, List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
          by_cases h5 : a.deg = 5
          · simp [h5]; clear * - ihr; omega
          · by_cases h3 : 3 ≤ a.deg
            · simp [h5, h3]; clear * - ihr h3; omega
            · simp [h5, h3]; clear * - ihr ha; omega
      have := h1 B0 (fun x hx => (hB0_rng x hx).1); rw [hB0l] at this; exact this
    clear * - hsum_lb hB0_sum hsrb hb1_lt_k5; omega
  apply s5_F3A_flip_sol bf cf hbf_sym hcf_sym
  rcases s5_F3A_b4_c5_xb4_flip_loop M B0 C0 le_rfl (by clear * - hM4; omega) hc1 hb1 le_rfl
      hB0l hC0l hB0lex hC0lex hB0all hC0all hB0_rng hC0_rng (by simp only [B0, List.getElem_map, s5ItemFlip]; exact hcf0)
      hB0_op1 (fun it hit op hop => by rw [hC0_op1 it hit op hop]; clear * -; omega)
      (s5_flip_d2_inv cf hcf_sym hcf_d2) (fun _ _ _ => Nat.zero_le _) (by clear * - hc1; omega) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ z hz hO => by exfalso; have := (s5Item_u1_only_O0 z (hC0_op1 z hz)).1; clear * - this hO; omega)
      (Or.inl (by clear * -; omega)) (fun h => by clear * - h; omega) ha4_bud0
      (by rw [hB0dg]; clear * - hs1 hs2; omega) (by rw [hB0dg, hC0dg]; clear * - hs2; omega)
      hsrb hsrc (by rw [hB0df]; exact hub_c) with
    ⟨Bf, Cf, Mf, srf, Dmf, B_maxf, C_maxf, hMf3, hMfle, hBfl, hCfl, hDmf1, hBflex, hCflex,
     hBfall, hCfall, hBfrng, hCfrng, hBf0, hCf0, hBf1, hCfops, hBfd2, hBfmax, hBmaxf_c1, hCfmax,
     hDmf_le, hDmf3, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hubBf, hdonef⟩
  have hsum_f' : p + q + t = (2 * Mf + 1) + s5ItemsDF Bf + s5ItemsDF Cf + c₁ + b₁ := by
    clear * - hsum_f hdff hB0df hC0df; omega
  have hd' : d = p + q + t + srf + s5ItemsDS Bf + s5ItemsDS Cf := by
    clear * - hd hdsf hB0ds hC0ds; omega
  have hna3' : ¬ ((∀ it ∈ Bf, it.deg = 3) ∧ (∀ it ∈ Cf, it.deg = 3) ∧ srf = Mf - 2 ∧ c₁ = 1 ∧ b₁ = 1) := by
    rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := Bf) (n := 0) (by clear * - hMf3 hBfl; omega)); clear * - this hBf0; omega
  have hsol : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS Bf + s5ItemsDS Cf) 1 ∧
      fullCycleType y = s5ItemsWMs Bf + s5ItemsBExt Bf + s5ItemsBExt Cf + Multiset.replicate c₁ 1 ∧
      fullCycleType z = s5ItemsCMs Cf + s5ItemsCExt Bf + s5ItemsCExt Cf + Multiset.replicate b₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hDm2 : Dmf ≤ 2
    · exact s5_F3A_terminal_Dm2_gen hMf3 hp2 hpq hq3 hqt hc1 hb1 Bf Cf hBfl hCfl
        hBflex hCflex hBfall (by clear * - hBf0; omega) hCfall hCf0
        (fun it hit op hop => by rw [hBf1 it hit op hop]; omega)
        (fun it hit op hop => le_trans (hCfops it hit op hop).2 hDm2)
        hs1f hs2f hsum_f' hsrcf hsrbf
        (fun i hi h2 => by
          rcases hBfd2 _ (List.getElem_mem (l := Bf) (n := i) (by clear * - hi hBfl; omega)) h2 with h0 | ⟨w, hw_er, hzw⟩
          · omega
          · have hperm := (List.perm_cons_erase (List.getElem_mem (l := Bf) (n := i) (by clear * - hi hBfl; omega))).map S5Item.dF
            have hsum := hperm.sum_eq
            simp only [List.map_cons, List.sum_cons] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega)
        (fun i hi h2 => by
          exfalso; rcases hCfrng _ (List.getElem_mem (l := Cf) (n := i) (by clear * - hi hCfl; omega)) with ⟨h4, _⟩ | ⟨h3, _⟩
          · clear * - h2 h4; omega
          · clear * - h2 h3; omega)
        (Or.inr (Or.inl (fun it hit h2 => by
          exfalso; rcases hCfrng it hit with ⟨h4, _⟩ | ⟨h3, _⟩
          · clear * - h2 h4; omega
          · clear * - h2 h3; omega)))
        (fun _ ⟨h3, _⟩ => by clear * - h3 hBf0; omega) hna3' hdonef hd'
    · have hDm3 : 3 ≤ Dmf := by clear * - hDm2; omega
      have hDm_BC : Dmf ≤ 2 + B_maxf + C_maxf := hDmf_le.resolve_left hDm2
      rcases hDmf3 hDm3 with ⟨y_dm, hy_dm_in, hy_dm_O⟩
      have hBf0_u1 : (Bf[0]'(by clear * - hMf3 hBfl; omega)).dF = (Bf[0]'(by clear * - hMf3 hBfl; omega)).u1 :=
        (s5Item_u1_only_O0 (Bf[0]'(by clear * - hMf3 hBfl; omega)) (hBf1 _ (List.getElem_mem _))).2.symm
      have hBmax_le0 : B_maxf ≤ (Bf[0]'(by clear * - hMf3 hBfl; omega)).dF := by
        rw [hBf0_u1]; exact hBfmax _ (List.getElem_mem _) hBf0
      have hBmax_leDb : B_maxf ≤ s5ItemsDF Bf := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := Bf) (n := 0) (by clear * - hMf3 hBfl; omega)))
        dsimp only [s5ItemsDF]; clear * - this hBmax_le0; omega
      have h3C_le : 3 * C_maxf ≤ s5ItemsU1 Cf := by
        have h1 := list_length_mul_le_sum (L := Cf.map s5ItemU1) (a := C_maxf)
          (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; exact hCfmax z hz)
        simp only [List.length_map, hCfl] at h1
        have h2 := Nat.mul_le_mul_right C_maxf hMf3
        dsimp only [s5ItemsU1]; clear * - h1 h2; omega
      have hCap0 : 2 * (Dmf - 1) ≤ c₁ + b₁ + s5ItemsDF Bf + s5ItemsU1 Cf := by
        have hB_le : 2 + 2 * B_maxf ≤ c₁ + b₁ + s5ItemsDF Bf := by clear * - hBmax_leDb hBmaxf_c1 hb1; omega
        clear * - hDm_BC hB_le h3C_le hb1 hc1; omega
      have hDc_ge : s5ItemsU1 Cf + Dmf ≤ s5ItemsDF Cf :=
        s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hCfops it hit op hop).1) ⟨y_dm, hy_dm_in, hy_dm_O⟩
      have hBf_gap : ∀ it ∈ Bf, 3 ≤ it.deg → (Bf[0]'(by clear * - hMf3 hBfl; omega)).dF < it.dF →
          (Bf[0]'(by clear * - hMf3 hBfl; omega)).deg ≤ it.deg + (Cf[Mf - 1]'(by clear * - hMf3 hCfl; omega)).deg :=
        fun it hit h3 _ => by
          have hc3 : 3 ≤ (Cf[Mf - 1]'(by clear * - hMf3 hCfl; omega)).deg := by
            rcases hCfrng _ (List.getElem_mem (l := Cf) (n := Mf - 1) (by clear * - hMf3 hCfl; omega)) with ⟨h4, _⟩ | ⟨h3', _⟩
            · clear * - h4; omega
            · clear * - h3'; omega
          clear * - hBf0 h3 hc3; omega
      have hCf_gap : ∀ it ∈ Cf, 3 ≤ it.deg → ((Cf[0]'(by clear * - hMf3 hCfl; omega)).dF + Dmf < it.dF ∨
          (¬ (Dmf - 2 ≤ (Bf[0]'(by clear * - hMf3 hBfl; omega)).dF) ∧ (Cf[0]'(by clear * - hMf3 hCfl; omega)).dF < it.dF)) →
          (Cf[0]'(by clear * - hMf3 hCfl; omega)).deg ≤ it.deg + (Bf[Mf - 1]'(by clear * - hMf3 hBfl; omega)).deg :=
        fun it hit h3 _ => by
          have hc0_le4 : (Cf[0]'(by clear * - hMf3 hCfl; omega)).deg ≤ 4 := by
            rcases hCfrng _ (List.getElem_mem (l := Cf) (n := 0) (by clear * - hMf3 hCfl; omega)) with ⟨h4, _⟩ | ⟨h3', _⟩
            · clear * - h4; omega
            · clear * - h3'; omega
          have hb_ge2 := (hBfrng _ (List.getElem_mem (l := Bf) (n := Mf - 1) (by clear * - hMf3 hBfl; omega))).1
          clear * - hc0_le4 h3 hb_ge2; omega
      have hDm_hub : (Dmf - 2 ≤ (Bf[0]'(by clear * - hMf3 hBfl; omega)).dF) ∨
          ((∃ y ∈ Cf, Dmf ≤ s5ItemO y) ∧ (∀ y ∈ Cf, 0 < s5ItemO y → 3 ≤ y.deg ∧
            Dmf - 2 ≤ (Bf[0]'(by clear * - hMf3 hBfl; omega)).dF + y.u1)) :=
        Or.inr ⟨⟨y_dm, hy_dm_in, hy_dm_O⟩, fun y hy _ =>
          ⟨by rcases hCfrng y hy with ⟨h4, _⟩ | ⟨h3, _⟩
              · clear * - h4; omega
              · clear * - h3; omega,
           by have hC := hCfmax y hy; clear * - hDm_BC hBmax_le0 hC; omega⟩⟩
      exact s5_F3A_terminal_Dmge3_on_c hMf3 hp2 hpq hq3 hqt hc1 hb1 hDm3 Bf Cf hBfl hCfl
        hBflex hCflex hBfall hCfall (by clear * - hBf0; omega) hCf0 hBf1 hCfops hBfd2 hBf_gap hCf_gap hDm_hub
        ⟨hCap0, fun it_b hit_b it_c hit_c => by
          have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit_b)
          rcases List.getElem_of_mem hit_c with ⟨ic, hic, rfl⟩
          have hsum_c : (Cf[ic]'hic).u1 + C_maxf ≤ s5ItemsU1 Cf := by
            have hof : s5ItemsU1 Cf = ∑ k : Fin Mf, (Cf[k.val]'(by clear * - k hCfl; omega)).u1 := by
              dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCfl]); intro k hk _; simp [S5Item.u1]
            rw [hof]
            let j : Fin Mf := if ic = 0 then ⟨1, by clear * - hMf3; omega⟩ else ⟨0, by clear * - hMf3; omega⟩
            have hne : j ≠ ⟨ic, by clear * - hic hCfl; omega⟩ := by
              dsimp only [j]; split_ifs with h0
              · intro h; have := congrArg Fin.val h; simp [h0] at this
              · intro h; exact h0 (congrArg Fin.val h).symm
            have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin Mf => (Cf[k.val]'(by clear * - k hCfl; omega)).u1)
              (Finset.subset_univ ({j, ⟨ic, by clear * - hic hCfl; omega⟩} : Finset (Fin Mf)))
            rw [Finset.sum_pair hne] at hle
            have hjC := hCfmax _ (List.getElem_mem (l := Cf) (n := j.val) (by clear * - j hCfl; omega))
            dsimp only at hle; clear * - hle hjC; omega
          dsimp only [s5ItemsDF]; clear * - hDm_BC hBmaxf_c1 hb1 hb hsum_c; omega⟩
        (by clear * - hCap0 hDc_ge hDm3; omega) (by clear * - hDc_ge; omega)
        (fun it hit => Or.inl ⟨it, hit, by
          rcases hCfrng it hit with ⟨h4, _⟩ | ⟨h3, _⟩
          · clear * - h4; omega
          · clear * - h3; omega, by clear * -; omega⟩)
        (fun z hz hd2 => by
          exfalso; rcases hCfrng z hz with ⟨h4, _⟩ | ⟨h3, _⟩
          · clear * - hd2 h4; omega
          · clear * - hd2 h3; omega)
        hs1f hs2f hsum_f' hsrcf hsrbf hubBf hna3' hdonef hd'
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩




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


theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    _ _ hone2 hbd2t hcd2t h5c _ _ hcase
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
  have hBpw := s5Lex_to_deg_pw hbflex
  have hCpw := s5Lex_to_deg_pw hcflex
  have h5_d2c : 5 ≤ (cf[0]'(by clear * - hcfl hM4; omega)).deg →
      3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁ := fun h5 => by
    rw [f3a_countP_flat_eq false cF]; exact h5c (by rw [hcH_eq]; simpa [cf, f3aFlatToItem] using h5)
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hcase with ⟨hb3_f, hc5_f⟩ | ⟨hb4_f, hc5_f, hcL3_f⟩ | ⟨hb4_f, hc5_f, _, _, hbL4_f⟩
    · have hB3 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 3 := by rw [hbH_eq] at hb3_f; simpa [bf, f3aFlatToItem] using hb3_f
      have hC5 : 5 ≤ (cf[0]'(by clear * - hcfl hM4; omega)).deg := by rw [hcH_eq] at hc5_f; simpa [cf, f3aFlatToItem] using hc5_f
      exact s5_F3A_b3_cge5_finish hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
        hbf_all hcf_all hB3 hC5 hBp.2.1 hCp.2.1 hcf_gap hbf_d2 hcf_d2t h5_d2c
        hs1' hs2' hsumf' hsrc' hsrb' (by rw [← hBp.2.2.2.2]; exact hub_b') hover' rfl
    · have hB4 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 4 := by rw [hbH_eq] at hb4_f; simpa [bf, f3aFlatToItem] using hb4_f
      have hC4 : 4 ≤ (cf[0]'(by clear * - hcfl hM4; omega)).deg := by
        rw [hcH_eq] at hc5_f
        have h5 : 5 ≤ (cf[0]'(by clear * - hcfl hM4; omega)).deg := by simpa [cf, f3aFlatToItem] using hc5_f
        omega
      have hcL_ge3 : 3 ≤ (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg := by rw [hcL_eq] at hcL3_f; simpa [cf, f3aFlatToItem] using hcL3_f
      by_cases hcL3 : (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg = 3
      · exact s5_F3A_b4_cge4_yc3_finish hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex
          hbf_all hcf_all hB4 hC4 hcL3 hBp.2.1 hCp.2.1 hcf_gap hbf_d2
          hs1' hs2' hsumf' hsrc' hsrb' (by rw [← hBp.2.2.2.2]; exact hub_b') hub_c' hover' rfl
      · exfalso
        have hCy4 : 4 ≤ (cf[M - 1]'(by clear * - hcfl hM4; omega)).deg := by clear * - hcL_ge3 hcL3; omega
        have hcap := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
        have hle : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg := fun i hi => by
          have h1 : (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ 4 := by
            cases i with | zero => exact le_of_eq hB4 | succ j =>
              have := list_pairwise_ge_getElem hBpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hbfl; omega); clear * - this hB4; omega
          have h2 : 4 ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg := by
            by_cases he : i = M - 1
            · subst he; exact hCy4
            · have := list_pairwise_ge_getElem hCpw (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM4 hcfl; omega); clear * - this hCy4; omega
          clear * - h1 h2; omega
        have hzip : ((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) =
            bf.map (fun it => it.deg - 2) := by
          apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
          simp only [List.length_map, List.length_zip, hbfl, hcfl, min_self] at hi
          simp only [List.getElem_map, List.getElem_zip]
          exact Nat.min_eq_left (by have := hle i hi; omega)
        rw [hzip] at hcap
        have hs2b := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
        clear * - hcap hs2b hs1' hbfl hover' hc1; omega
    · have hB4 : (bf[0]'(by clear * - hbfl hM4; omega)).deg = 4 := by rw [hbH_eq] at hb4_f; simpa [bf, f3aFlatToItem] using hb4_f
      have hC5 : (cf[0]'(by clear * - hcfl hM4; omega)).deg = 5 := by rw [hcH_eq] at hc5_f; simpa [cf, f3aFlatToItem] using hc5_f
      have hxb4 : (bf[M - 1]'(by clear * - hbfl hM4; omega)).deg = 4 := by rw [hbL_eq] at hbL4_f; simpa [bf, f3aFlatToItem] using hbL4_f
      have hbf_eq4 : ∀ it ∈ bf, it.deg = 4 := fun it hit => by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        have hhi : (bf[i]'hi).deg ≤ 4 := by
          cases i with | zero => exact le_of_eq hB4 | succ j =>
            have := list_pairwise_ge_getElem hBpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hB4; omega
        have hlo : 4 ≤ (bf[i]'hi).deg := by
          by_cases he : i = M - 1
          · subst he; exact le_of_eq hxb4.symm
          · have := list_pairwise_ge_getElem hBpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega); clear * - this hxb4; omega
        clear * - hhi hlo; omega
      exact s5_F3A_b4_c5_xb4_flip_finish hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
        hbflex hcflex hbf_all hcf_all hBp.1 hCp.1 hbf_eq4 hC5 hBp.2.1 hCp.2.1
        hcf_d2 hs1' hs2' hsumf' hsrc' hsrb' (by rw [← hCp.2.2.2.2]; exact hub_c') hover' rfl
  rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
  exact hres


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
