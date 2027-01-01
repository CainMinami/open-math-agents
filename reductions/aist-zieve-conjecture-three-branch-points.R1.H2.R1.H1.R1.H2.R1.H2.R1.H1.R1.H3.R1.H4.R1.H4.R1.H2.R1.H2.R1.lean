import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1
-- Credit: @pokemonlover1234

/-!
# Lossless Reduction R1.H3.R1.H4.R1.H4.R1.H2.R1.H2.R1 for F3-A Both-Dirty and E1

Runs the both-dirty and E1 Phase-2/Phase-3 loops and discharges all terminal regimes via the four universal F3-A closers (H1 high-regime, H2 Dm<=2 certificate, H3 Dm>=3 box certificate, H4 theta realization).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1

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


private lemma s5g_lt0_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt1_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 1 < n := by omega

private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private lemma s5g_lt_pred_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : M - 1 < n := by omega

private lemma s5g_lt0_ge3 {n : ℕ} (h : 3 ≤ n) : 0 < n := by omega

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


private lemma s5_pk_step_pairW_host {M c₁ b₁ sr hb jb jc : ℕ}
    (b_cur c_in : List S5Item)
    (hM4 : 4 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hhbM : hb < M) (hjbM : jb < M) (hjb_ne : jb ≠ hb) (hjcM : jc < M)
    (hb_keep3 : 3 ≤ (b_cur[hb]'(hblen.symm ▸ hhbM)).deg -
        ((c_in[jc]'(hclen.symm ▸ hjcM)).deg - (b_cur[jb]'(hblen.symm ▸ hjbM)).deg) ∨
      ∃ kb, ∃ hkbM : kb < M, kb ≠ hb ∧ kb ≠ jb ∧ 3 ≤ (b_cur[kb]'(hblen.symm ▸ hkbM)).deg)
    (hc_keep3 : ∃ kc, ∃ hkcM : kc < M, kc ≠ jc ∧ 3 ≤ (c_in[kc]'(hclen.symm ▸ hkcM)).deg)
    (hlt : (b_cur[jb]'(hblen.symm ▸ hjbM)).deg < (c_in[jc]'(hclen.symm ▸ hjcM)).deg)
    (he : (c_in[jc]'(hclen.symm ▸ hjcM)).deg - (b_cur[jb]'(hblen.symm ▸ hjbM)).deg ≤
      (b_cur[hb]'(hblen.symm ▸ hhbM)).deg - 2)
    (hsr_ge : (c_in[jc]'(hclen.symm ▸ hjcM)).deg - 2 ≤ sr)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
    let b0 := b_cur[hb]'(hblen.symm ▸ hhbM)
    let bj := b_cur[jb]'(hblen.symm ▸ hjbM)
    let cj := c_in[jc]'(hclen.symm ▸ hjcM)
    let op : S5Op := S5Op.pairW bj.deg cj.deg bj.ops cj.ops
    let b0' : S5Item := ⟨b0.deg - (cj.deg - bj.deg), op :: b0.ops⟩
    ∃ (b_next c_next : List S5Item) (hbn : b_next.length = M - 1) (hcn : c_next.length = M - 1),
      List.Pairwise s5LexItems b_next ∧ (∀ it ∈ b_next, it.valid true) ∧
      (3 ≤ (b_next[0]'(s5g_lt0_sub1_ge4 hbn hM4)).deg) ∧
      List.Pairwise s5LexItems c_next ∧ (∀ it ∈ c_next, it.valid false) ∧
      (3 ≤ (c_next[0]'(s5g_lt0_sub1_ge4 hcn hM4)).deg) ∧
      b0' ∈ b_next ∧
      (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) = (b0' ::ₘ (b_cur : Multiset S5Item)) ∧
      (cj ::ₘ (c_next : Multiset S5Item)) = (c_in : Multiset S5Item) ∧
      (b_next.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (cj.deg - 2)) + c₁ ∧
      (b_next.map S5Item.deg).sum + b₁ = (c_next.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next =
        s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in ∧
      s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next =
        s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in ∧
      (sr - (cj.deg - 2)) + s5ItemsDS b_next + s5ItemsDS c_next =
        sr + s5ItemsDS b_cur + s5ItemsDS c_in ∧
      (2 * (M - 1) + 1) + s5ItemsDF b_next + s5ItemsDF c_next =
        (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in ∧
      (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧
      (sr - (cj.deg - 2)) + 3 ≤ (M - 1) + b₁ := by
  intro b0 bj cj op b0'
  have hx2 : 2 ≤ bj.deg := (hb_all bj (List.getElem_mem _)).1
  have hb0_2 : 2 ≤ b0.deg := (hb_all b0 (List.getElem_mem _)).1
  have hy3 : 3 ≤ cj.deg := by dsimp only [bj, cj] at hx2 ⊢; clear * - hx2 hlt; omega
  have hb0'_val : b0'.valid true :=
    ⟨by dsimp only [b0', b0, bj, cj] at hb0_2 ⊢; clear * - he hb0_2; omega, rfl,
      ⟨hx2, hlt, (hb_all bj (List.getElem_mem _)).2, (hc_all cj (List.getElem_mem _)).2⟩,
      (hb_all b0 (List.getElem_mem _)).2⟩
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
  rcases listPopAt_props c_in (j := jc) (by clear * - hjcM hclen; omega) with ⟨hcpl, hcpms⟩
  let c_next := s5SortItems (listPopAt c_in jc)
  rcases s5SortItems_props (listPopAt c_in jc) with ⟨hcnl, hcnms, hcnpw⟩
  have hcnlex := s5SortItems_pairwise_lex (listPopAt c_in jc)
  change c_next.length = _ at hcnl
  have hcn_len : c_next.length = M - 1 := by clear * - hcnl hcpl hclen; omega
  have hcn_eq : (cj ::ₘ (c_next : Multiset S5Item)) = (c_in : Multiset S5Item) := by
    rw [hcnms]; simpa [← Multiset.cons_coe] using hcpms
  have hbn_all : ∀ it ∈ b_next, it.valid true := fun it hit => by
    have hm : it ∈ (bj ::ₘ b0 ::ₘ (b_next : Multiset S5Item)) := by simp [hit]
    rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur; exact hb0'_val; exact hb_all it (Multiset.mem_coe.mp hcur)
  have hcn_all : ∀ it ∈ c_next, it.valid false := fun it hit => by
    have hm : it ∈ (cj ::ₘ (c_next : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; exact hc_all it (Multiset.mem_coe.mp hm)
  have hbn0 : 3 ≤ (b_next[0]'(by clear * - hbn_len hM4; omega)).deg := by
    have hne : b_next ≠ [] := by intro h; rw [h] at hbn_len; simp at hbn_len; clear * - hbn_len hM4; omega
    rw [← List.head_eq_getElem_zero hne]
    rcases hb_keep3 with h03 | ⟨kb, hkbM, hkb_hb, hkb_jb, hkb3⟩
    · rcases list_head_rel_of_pairwise hbnpw hne hb0'_in with heq | hrel
      · rw [← heq]; exact h03
      · exact le_trans h03 hrel
    · have hkb_in : b_cur[kb]'(by clear * - hkbM hblen; omega) ∈ b_next := Multiset.mem_coe.mp (hbnms ▸ Multiset.mem_coe.mpr
        (list_set_pop_mem_other b_cur (by clear * - hhbM hblen; omega) (by clear * - hjbM hblen; omega)
          (by clear * - hkbM hblen; omega) hkb_hb hkb_jb b0'))
      rcases list_head_rel_of_pairwise hbnpw hne hkb_in with heq | hrel
      · rw [← heq]; exact hkb3
      · exact le_trans hkb3 hrel
  have hcn0 : 3 ≤ (c_next[0]'(by clear * - hcn_len hM4; omega)).deg := by
    have hne : c_next ≠ [] := by intro h; rw [h] at hcn_len; simp at hcn_len; clear * - hcn_len hM4; omega
    rw [← List.head_eq_getElem_zero hne]; rcases hc_keep3 with ⟨kc, hkcM, hkc_ne, hkc3⟩
    have hck_in : c_in[kc]'(by clear * - hkcM hclen; omega) ∈ c_next := Multiset.mem_coe.mp (by
      rw [hcnms]; apply Multiset.mem_coe.mpr; dsimp only [listPopAt]
      by_cases hlt_k : kc < jc
      · apply List.mem_append_left; exact List.mem_iff_getElem.mpr ⟨kc, by simp [hclen]; clear * - hkcM hlt_k; omega, by simp⟩
      · apply List.mem_append_right; exact List.mem_iff_getElem.mpr ⟨kc - (jc + 1), by simp [hclen]; clear * - hkcM hlt_k hkc_ne; omega,
          by simp only [List.getElem_drop]; congr 1; clear * - hlt_k hkc_ne; omega⟩)
    rcases list_head_rel_of_pairwise hcnpw hne hck_in with heq | hrel
    · rw [← heq]; exact hkc3
    · exact le_trans hkc3 hrel
  have hb_dsum : (b_next.map S5Item.deg).sum + cj.deg = (b_cur.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hbn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, b0'] at h1
    dsimp only [b0, bj, cj] at h1 ⊢; clear * - h1 he hlt; omega
  have hc_dsum : (c_next.map S5Item.deg).sum + cj.deg = (c_in.map S5Item.deg).sum := by
    have h1 := congrArg (fun m => (m.map S5Item.deg).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [cj] at h1 ⊢; clear * - h1; omega
  have hdF_b := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
  have hdF_c := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hdF_b hdF_c
  have hb0'_dF : b0'.dF = 2 + bj.dF + cj.dF + b0.dF := by simp only [b0', op, S5Item.dF, s5OpsDF, s5OpDF]
  have hds_b := congrArg (fun m => (m.map S5Item.ds).sum) hbn_eq
  have hds_c := congrArg (fun m => (m.map S5Item.ds).sum) hcn_eq
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hds_b hds_c
  have hb0'_ds : b0'.ds = (cj.deg - 2) + bj.ds + cj.ds + b0.ds := by simp only [b0', op, S5Item.ds, s5OpsDS, s5OpDS]
  refine ⟨b_next, c_next, hbn_len, hcn_len, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0,
    hb0'_in, hbn_eq, hcn_eq,
    by dsimp only [cj] at hb_dsum hy3 ⊢; clear * - hb_dsum hsum1 hsr_ge hy3 hM4; omega,
    by clear * - hb_dsum hc_dsum hsum2; omega, ?_, ?_,
    by dsimp only [s5ItemsDS, cj] at hds_b hds_c hb0'_ds ⊢; clear * - hds_b hds_c hb0'_ds hsr_ge; omega,
    by dsimp only [s5ItemsDF]; clear * - hdF_b hdF_c hb0'_dF hM4; omega,
    by clear * - hsrc hy3 hM4; omega, by clear * - hsrb hy3 hM4; omega⟩
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbw)) hbn_eq
    have h2 := congrArg (fun m => (m.map S5Item.bExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.bExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have h0eq : b0'.deg + b0'.dbw = b0.deg + b0.dbw := by
      simp only [b0', op, S5Item.dbw, s5OpsDBW, s5OpDBW]; dsimp only [b0, bj, cj]; clear * - he hlt; omega
    rw [h0eq] at h1
    have h1' : s5ItemsWMs b_next + {bj.deg + bj.dbw} = s5ItemsWMs b_cur := by
      have h1s := h1; rw [Multiset.cons_swap] at h1s
      simpa [s5ItemsWMs, Multiset.singleton_add, add_comm] using (Multiset.cons_inj_right (b0.deg + b0.dbw)).mp h1s
    have hb'_eq : b0'.bExt = (bj.deg + bj.dbw) ::ₘ (bj.bExt + cj.bExt) + b0.bExt := by
      simp only [b0', op, S5Item.bExt, S5Item.dbw, s5OpsBExt, s5OpBExt]
    rw [hb'_eq, ← Multiset.singleton_add] at h2
    have h23' := add_left_cancel (show (bj.bExt + b0.bExt + cj.bExt) + (s5ItemsBExt b_next + s5ItemsBExt c_next) =
        (bj.bExt + b0.bExt + cj.bExt) + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {bj.deg + bj.dbw}) by
      dsimp only [s5ItemsBExt] at *; calc _ = (bj.bExt + (b0.bExt + (b_next.map S5Item.bExt).sum)) + (cj.bExt + (c_next.map S5Item.bExt).sum) := by abel
        _ = (({bj.deg + bj.dbw} + (bj.bExt + cj.bExt) + b0.bExt) + (b_cur.map S5Item.bExt).sum) + (c_in.map S5Item.bExt).sum := by rw [h2, h3]
        _ = _ := by abel)
    calc s5ItemsWMs b_next + s5ItemsBExt b_next + s5ItemsBExt c_next
        = s5ItemsWMs b_next + (s5ItemsBExt b_next + s5ItemsBExt c_next) := add_assoc _ _ _
      _ = s5ItemsWMs b_next + (s5ItemsBExt b_cur + s5ItemsBExt c_in + {bj.deg + bj.dbw}) := by rw [h23']
      _ = (s5ItemsWMs b_next + {bj.deg + bj.dbw}) + s5ItemsBExt b_cur + s5ItemsBExt c_in := by abel
      _ = s5ItemsWMs b_cur + s5ItemsBExt b_cur + s5ItemsBExt c_in := by rw [h1']
  · have h1 := congrArg (fun m => m.map (fun it => it.deg + it.dbc)) hcn_eq
    have h2 := congrArg (fun m => (m.map S5Item.cExt).sum) hbn_eq
    have h3 := congrArg (fun m => (m.map S5Item.cExt).sum) hcn_eq
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1 h2 h3
    have hc'_eq : b0'.cExt = (cj.deg + cj.dbc) ::ₘ (bj.cExt + cj.cExt) + b0.cExt := by
      simp only [b0', op, S5Item.cExt, S5Item.dbc, s5OpsCExt, s5OpCExt]
    rw [hc'_eq, ← Multiset.singleton_add] at h2
    have h23' := add_left_cancel (show (bj.cExt + b0.cExt + cj.cExt) + (s5ItemsCExt b_next + s5ItemsCExt c_next) =
        (bj.cExt + b0.cExt + cj.cExt) + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) by
      dsimp only [s5ItemsCExt] at *; calc _ = (bj.cExt + (b0.cExt + (b_next.map S5Item.cExt).sum)) + (cj.cExt + (c_next.map S5Item.cExt).sum) := by abel
        _ = (({cj.deg + cj.dbc} + (bj.cExt + cj.cExt) + b0.cExt) + (b_cur.map S5Item.cExt).sum) + (c_in.map S5Item.cExt).sum := by rw [h2, h3]
        _ = _ := by abel)
    have h1' : s5ItemsCMs c_next + {cj.deg + cj.dbc} = s5ItemsCMs c_in := by
      dsimp only [s5ItemsCMs]; rw [add_comm, Multiset.singleton_add]; exact h1
    calc s5ItemsCMs c_next + s5ItemsCExt b_next + s5ItemsCExt c_next
        = s5ItemsCMs c_next + (s5ItemsCExt b_next + s5ItemsCExt c_next) := add_assoc _ _ _
      _ = s5ItemsCMs c_next + (s5ItemsCExt b_cur + s5ItemsCExt c_in + {cj.deg + cj.dbc}) := by rw [h23']
      _ = (s5ItemsCMs c_next + {cj.deg + cj.dbc}) + s5ItemsCExt b_cur + s5ItemsCExt c_in := by abel
      _ = s5ItemsCMs c_in + s5ItemsCExt b_cur + s5ItemsCExt c_in := by rw [h1']


private def s5ItemO (it : S5Item) : ℕ :=
  ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum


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


private lemma s5OpFlip_sym :
    ∀ (n : ℕ), (∀ op, s5OpNodes op ≤ n → s5OpSym op → s5OpSym (s5OpFlip op)) ∧
      (∀ ops, s5OpsNodes ops ≤ n → s5OpsSym ops → s5OpsSym (s5OpsFlip ops)) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    have hop : ∀ op, s5OpNodes op ≤ n → s5OpSym op → s5OpSym (s5OpFlip op) := by
      intro op hle hsym; cases op with
      | pairW x y ws cs =>
        rcases hsym with ⟨hws, hcs⟩; simp only [s5OpNodes] at hle
        exact ⟨(ih _ (by omega)).2 cs le_rfl hcs, (ih _ (by omega)).2 ws le_rfl hws⟩
      | attachC x cs =>
        simp only [s5OpSym] at hsym; simp only [s5OpNodes] at hle
        exact (ih _ (by omega)).2 cs le_rfl hsym
      | pairC x y ws cs =>
        rcases hsym with ⟨hws, hcs⟩; simp only [s5OpNodes] at hle
        exact ⟨(ih _ (by omega)).2 cs le_rfl hcs, (ih _ (by omega)).2 ws le_rfl hws⟩
      | attachW x ws =>
        simp only [s5OpSym] at hsym; simp only [s5OpNodes] at hle
        exact (ih _ (by omega)).2 ws le_rfl hsym
    refine ⟨hop, fun ops hle hsym => ?_⟩
    induction ops with
    | nil => trivial
    | cons a r ihr =>
      rcases hsym with ⟨ha, hr⟩; simp only [s5OpsNodes] at hle
      have hap : 1 ≤ s5OpNodes a := by cases a <;> (simp only [s5OpNodes]; omega)
      exact ⟨hop a (by omega) ha, ihr (by omega) hr⟩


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


private lemma s5_flip_filter_d2_len (L : List S5Item) (hsym : ∀ it ∈ L, s5OpsSym it.ops) :
    ((L.map s5ItemFlip).filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
      (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
  induction L with
  | nil => simp
  | cons a r ih =>
    have hpa := s5ItemFlip_props a (hsym a (by simp))
    have hiff : (s5ItemFlip a).deg = 2 ∧ (s5ItemFlip a).ops ≠ [] ↔ a.deg = 2 ∧ a.ops ≠ [] := by
      rw [hpa.1, ne_eq, ne_eq, hpa.2.2.2.2.2.2.2.2.1]
    have hih := ih (fun z hz => hsym z (by simp [hz]))
    by_cases h : a.deg = 2 ∧ a.ops ≠ []
    · have h' : (s5ItemFlip a).deg = 2 ∧ (s5ItemFlip a).ops ≠ [] := hiff.mpr h
      rw [List.map_cons, List.filter_cons_of_pos (by simpa using h'), List.filter_cons_of_pos (by simpa using h),
        List.length_cons, List.length_cons, hih]
    · have h' : ¬ ((s5ItemFlip a).deg = 2 ∧ (s5ItemFlip a).ops ≠ []) := mt hiff.mp h
      rw [List.map_cons, List.filter_cons_of_neg (by simpa using h'), List.filter_cons_of_neg (by simpa using h), hih]


private lemma s5_tail_dirty_count {M : ℕ} (L : List S5Item) (hM3 : 3 ≤ M) (hL : L.length = M)
    (hlex : List.Pairwise s5LexItems L)
    (hop1 : ∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1)
    (htail_ne : (L[M - 1]'(s5g_lt_pred hL hM3)).ops ≠ []) :
    let x := (L[M - 1]'(s5g_lt_pred hL hM3)).deg
    let k := (L.filter (fun it => decide (x < it.deg))).length
    k ≤ M ∧
    (∀ i (hi : i < M), i < k ↔ x < (L[i]'(hL.symm ▸ hi)).deg) ∧
    (∀ i (hi : i < M), k ≤ i → (L[i]'(hL.symm ▸ hi)).deg = x ∧
      (L[i]'(hL.symm ▸ hi)).ops ≠ [] ∧
      1 ≤ (L[i]'(hL.symm ▸ hi)).dF) ∧
    M - k ≤ s5ItemsDF L ∧
    (x = 2 → M - k = (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length) := by
  intro x k
  have hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L := hlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hlb : ∀ i (hi : i < M), x ≤ (L[i]'(by clear * - hi hL; omega)).deg := fun i hi => by
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hpw (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM3 hL; omega)
  have htake_flt : L.filter (fun it => decide (x < it.deg)) = L.take k := by
    have haux : ∀ (K : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) K →
        K.filter (fun it => decide (x < it.deg)) = K.take (K.filter (fun it => decide (x < it.deg))).length := by
      intro K; induction K with
      | nil => intro _; simp
      | cons a r ih =>
        intro hp
        rcases List.pairwise_cons.mp hp with ⟨ha, hr⟩
        by_cases hgt : x < a.deg
        · rw [List.filter_cons_of_pos (by simpa using hgt), List.length_cons, List.take_succ_cons]
          congr 1; exact ih hr
        · have hall : ∀ z ∈ r, ¬ (x < z.deg) := fun z hz => by have := ha z hz; clear * - this hgt; omega
          have hflt : r.filter (fun it => decide (x < it.deg)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz => by simp [hall z hz])
          rw [List.filter_cons_of_neg (by simpa using hgt), hflt, List.length_nil, List.take_zero]
    exact haux L hpw
  have hkM : k ≤ M := by
    have := List.length_filter_le (p := fun it : S5Item => decide (x < it.deg)) L
    clear * - this hL; omega
  have hiff : ∀ i (hi : i < M), i < k ↔ x < (L[i]'(by clear * - hi hL; omega)).deg := by
    intro i hi
    constructor
    · intro hik
      have hmem : L[i]'(by clear * - hi hL; omega) ∈ L.take k :=
        List.mem_iff_getElem.mpr ⟨i, by simp [hL]; clear * - hik hkM; omega, by simp⟩
      rw [← htake_flt] at hmem
      simpa using (List.mem_filter.mp hmem).2
    · intro hgt
      by_contra hge
      have hge' : k ≤ i := by clear * - hge; omega
      have hflt_ge : k + 1 ≤ (L.filter (fun it => decide (x < it.deg))).length := by
        have hdrop : L = L.take (i + 1) ++ L.drop (i + 1) := (List.take_append_drop (i + 1) L).symm
        have hle_take : (L.take (i + 1)).filter (fun it => decide (x < it.deg)) = L.take (i + 1) :=
          List.filter_eq_self.mpr (fun z hz => by
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            simp only [List.getElem_take, decide_eq_true_eq]
            by_cases hje : j = i
            · subst hje; exact hgt
            · have := list_pairwise_ge_getElem hpw (i := j) (j := i) (by simp at hj; clear * - hj hje; omega) (by clear * - hi hL; omega)
              clear * - this hgt; omega)
        have h1 : (L.take (i + 1)).length ≤ (L.filter (fun it => decide (x < it.deg))).length := by
          conv_rhs => rw [hdrop, List.filter_append, hle_take]
          rw [List.length_append]; omega
        simp only [List.length_take, hL, Nat.min_eq_left (show i + 1 ≤ M by clear * - hi; omega)] at h1
        clear * - h1 hge'; omega
      dsimp only [k] at hflt_ge; clear * - hflt_ge; omega
  have htail_df1 : 1 ≤ (L[M - 1]'(by clear * - hM3 hL; omega)).dF := by
    cases h : (L[M - 1]'(by clear * - hM3 hL; omega)).ops with
    | nil => exact (htail_ne h).elim
    | cons a r =>
      have := hop1 _ (List.getElem_mem (l := L) (n := M - 1) (by clear * - hM3 hL; omega)) a (by rw [h]; simp)
      dsimp only [S5Item.dF]; rw [h]; simp [s5OpsDF, this]
  have hge_k : ∀ i (hi : i < M), k ≤ i → (L[i]'(by clear * - hi hL; omega)).deg = x ∧
      (L[i]'(by clear * - hi hL; omega)).ops ≠ [] ∧ 1 ≤ (L[i]'(by clear * - hi hL; omega)).dF := by
    intro i hi hki
    have hdeg_le : (L[i]'(by clear * - hi hL; omega)).deg ≤ x := by
      by_contra hgt; have := (hiff i hi).mpr (by clear * - hgt; omega); clear * - this hki; omega
    have hdeg_eq : (L[i]'(by clear * - hi hL; omega)).deg = x := by have := hlb i hi; clear * - this hdeg_le; omega
    have hdf_ge : 1 ≤ (L[i]'(by clear * - hi hL; omega)).dF := by
      by_cases he : i = M - 1
      · subst he; exact htail_df1
      · have hrel := List.pairwise_iff_getElem.mp hlex i (M - 1) (by clear * - hi hL; omega) (by clear * - hM3 hL; omega) (by clear * - hi he; omega)
        dsimp only [s5LexItems] at hrel; change (L[i]'(by clear * - hi hL; omega)).deg > x ∨ _ at hrel
        clear * - hrel hdeg_eq htail_df1; omega
    refine ⟨hdeg_eq, fun hnil => by
      dsimp only [S5Item.dF] at hdf_ge; rw [hnil] at hdf_ge; simp [s5OpsDF] at hdf_ge, hdf_ge⟩
  have hsum_lb : M - k ≤ s5ItemsDF L := by
    have hsp : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have hdrop_len : (L.drop k).length = M - k := by simp [hL]
    have hge1 : ∀ z ∈ (L.drop k).map S5Item.dF, 1 ≤ z := fun z hz => by
      rcases List.mem_map.mp hz with ⟨it, hit, rfl⟩
      rcases List.mem_iff_getElem.mp hit with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop]
      exact (hge_k (k + j) (by simp [hL] at hj; clear * - hj; omega) (by omega)).2.2
    have h1 := list_length_mul_le_sum (L := (L.drop k).map S5Item.dF) (a := 1) hge1
    simp only [List.length_map, hdrop_len, mul_one] at h1
    dsimp only [s5ItemsDF]; conv_rhs => rw [hsp, List.map_append, List.sum_append]
    clear * - h1; omega
  refine ⟨hkM, hiff, hge_k, hsum_lb, fun hx2 => ?_⟩
  have hsp : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
  have hflt1 : (L.take k).filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ [])) = [] :=
    List.filter_eq_nil_iff.mpr (fun z hz => by
      rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
      simp only [List.getElem_take, decide_eq_true_eq, not_and]
      have hgt := (hiff j (by simp [hL] at hj; clear * - hj hkM; omega)).mp (by simp [hL] at hj; clear * - hj hkM; omega)
      intro h2; clear * - hgt hx2 h2; omega)
  have hflt2 : (L.drop k).filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ [])) = L.drop k :=
    List.filter_eq_self.mpr (fun z hz => by
      rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop, decide_eq_true_eq]
      have h := hge_k (k + j) (by simp [hL] at hj; clear * - hj; omega) (by omega)
      exact ⟨by clear * - h hx2; omega, h.2.1⟩)
  conv_rhs => rw [hsp, List.filter_append, hflt1, hflt2, List.nil_append]
  simp [hL]


private lemma s5_both_dirty_contra_ge3 {M sr b₁ c₁ : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hb_tail_ne : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).ops ≠ [])
    (hc_tail_ne : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).ops ≠ [])
    (hxb3 : 3 ≤ (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg)
    (hxy : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg ≤ (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hb0_le : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤
      (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hc0_le : (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤
      (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsDF cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr) : False := by
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  let yc := (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  change 3 ≤ xb at hxb3; change xb ≤ yc at hxy
  change (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ xb + yc at hb0_le
  change (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ xb + yc at hc0_le
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb_bd : ∀ i (hi : i < M), xb ≤ (bf[i]'(by clear * - hi hbfl; omega)).deg ∧
      (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ xb + yc := fun i hi => by
    refine ⟨?_, le_trans ?_ hb0_le⟩
    · by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM4 hbfl; omega)
    · cases i with | zero => exact le_rfl | succ j =>
      exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hbfl; omega)
  have hc_bd : ∀ i (hi : i < M), yc ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg ∧
      (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ xb + yc := fun i hi => by
    refine ⟨?_, le_trans ?_ hc0_le⟩
    · by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM4 hcfl; omega)
    · cases i with | zero => exact le_rfl | succ j =>
      exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hcfl; omega)
  rcases s5_tail_dirty_count bf (by clear * - hM4; omega) hbfl hbflex hbf_op1 hb_tail_ne with ⟨hkM, hk_iff, hk_eq, hDFb_lb, _⟩
  rcases s5_tail_dirty_count cf (by clear * - hM4; omega) hcfl hcflex hcf_op1 hc_tail_ne with ⟨hrM, hr_iff, hr_eq, hDFc_lb, _⟩
  let k := (bf.filter (fun it => decide (xb < it.deg))).length
  let r := (cf.filter (fun it => decide (yc < it.deg))).length
  change k ≤ M at hkM; change M - k ≤ s5ItemsDF bf at hDFb_lb
  change ∀ i (hi : i < M), i < k ↔ xb < (bf[i]'(hbfl.symm ▸ hi)).deg at hk_iff
  change ∀ i (hi : i < M), k ≤ i → (bf[i]'(hbfl.symm ▸ hi)).deg = xb ∧ _ at hk_eq
  change r ≤ M at hrM; change M - r ≤ s5ItemsDF cf at hDFc_lb
  change ∀ i (hi : i < M), i < r ↔ yc < (cf[i]'(hcfl.symm ▸ hi)).deg at hr_iff
  change ∀ i (hi : i < M), r ≤ i → (cf[i]'(hcfl.symm ▸ hi)).deg = yc ∧ _ at hr_eq
  let bfn : Fin M → ℕ := fun i => (bf[i.val]'(by clear * - i hbfl; omega)).deg - 2
  let cfn : Fin M → ℕ := fun i => (cf[i.val]'(by clear * - i hcfl; omega)).deg - 2
  let mfn : Fin M → ℕ := fun i => min (bfn i) (cfn i)
  have hsb : ∑ i : Fin M, bfn i = 1 + sr + c₁ := by
    have h1 := list_sum_sub2_items bf hb2
    have h2 : ∑ i : Fin M, bfn i = (bf.map (fun it => it.deg - 2)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp [bfn]
    rw [h2]; clear * - h1 hs1 hbfl; omega
  have hsc : ∑ i : Fin M, cfn i = 1 + sr + b₁ := by
    have h1 := list_sum_sub2_items cf hc2
    have h2 : ∑ i : Fin M, cfn i = (cf.map (fun it => it.deg - 2)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp [cfn]
    rw [h2]; clear * - h1 hs1 hs2 hcfl; omega
  have hD : ∑ i : Fin M, mfn i = s5DcapAll bf cf + 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl
      (by have := (hb_bd 0 (by clear * - hM4; omega)).1; clear * - this hxb3; omega)
      (by have := (hc_bd 0 (by clear * - hM4; omega)).1; clear * - this hxb3 hxy; omega)
    have h2 : ∑ i : Fin M, mfn i = (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [mfn, bfn, cfn]
    rw [h2, h1]
  have hind : ∀ t ≤ M, ∑ i : Fin M, (if i.val < t then (1 : ℕ) else 0) = t := fun t ht => by
    have hcard : (Finset.univ.filter (fun i : Fin M => i.val < t)).card = t := by
      have hbi : Finset.univ.filter (fun i : Fin M => i.val < t) =
          (Finset.range t).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this ht; omega⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨v, hv, he⟩ => by rw [← he]; exact hv⟩
      rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have h2sr_b : 2 * sr + 4 ≤ (∑ i : Fin M, bfn i) + r := by
    clear * - hsb hub_c hDFc_lb hrM; omega
  have h2sr_c : 2 * sr + 4 ≤ (∑ i : Fin M, cfn i) + k := by
    clear * - hsc hub_b hDFb_lb hkM; omega
  have hcontra_b : (∀ i : Fin M, bfn i + (if i.val < r then 1 else 0) ≤ 2 * mfn i) → False := fun hpt => by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hind r hrM, hD] at hsum
    clear * - hsum h2sr_b hover; omega
  have hcontra_c : (∀ i : Fin M, cfn i + (if i.val < k then 1 else 0) ≤ 2 * mfn i) → False := fun hpt => by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hind k hkM, hD] at hsum
    clear * - hsum h2sr_c hover; omega
  by_cases hy2 : xb + 2 ≤ yc
  · exact hcontra_b (fun i => by
      have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
      by_cases hir : i.val < r
      · have hci := (hr_iff i.val i.isLt).mp hir
        dsimp only [bfn, cfn, mfn]; rw [if_pos hir]; clear * - hb hc hci hxb3 hy2; omega
      · dsimp only [bfn, cfn, mfn]; rw [if_neg hir]; clear * - hb hc hxb3 hy2; omega)
  · by_cases hy1 : yc = xb + 1
    · by_cases hkr : k ≤ r
      · exact hcontra_b (fun i => by
          have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
          by_cases hir : i.val < r
          · have hci := (hr_iff i.val i.isLt).mp hir
            dsimp only [bfn, cfn, mfn]; rw [if_pos hir]; clear * - hb hc hci hxb3 hy1; omega
          · have hbi := (hk_eq i.val i.isLt (by clear * - hir hkr; omega)).1
            dsimp only [bfn, cfn, mfn]; rw [if_neg hir]; clear * - hb hc hbi hxb3 hy1; omega)
      · have hrk : r < k := by clear * - hkr; omega
        by_cases hbr : (bf[r]'(by clear * - hrk hkM hbfl; omega)).deg ≤ 2 * xb
        · exact hcontra_b (fun i => by
            have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
            by_cases hir : i.val < r
            · have hci := (hr_iff i.val i.isLt).mp hir
              dsimp only [bfn, cfn, mfn]; rw [if_pos hir]; clear * - hb hc hci hxb3 hy1; omega
            · have hbi_le : (bf[i.val]'(by clear * - i hbfl; omega)).deg ≤ 2 * xb := by
                by_cases he : i.val = r
                · simp only [he]; exact hbr
                · exact le_trans (list_pairwise_ge_getElem hbpw (i := r) (j := i.val) (by clear * - hir he; omega) (by clear * - i hbfl; omega)) hbr
              dsimp only [bfn, cfn, mfn]; rw [if_neg hir]; clear * - hb hc hbi_le hxb3 hy1; omega)
        · exact hcontra_c (fun i => by
            have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
            by_cases hik : i.val < k
            · have hbi_gt := (hk_iff i.val i.isLt).mp hik
              by_cases hir : i.val < r
              · have hbi_ge : 2 * xb + 1 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg :=
                  le_trans (by omega) (list_pairwise_ge_getElem hbpw (i := i.val) (j := r) hir (by clear * - hrk hkM hbfl; omega))
                dsimp only [bfn, cfn, mfn]; rw [if_pos hik]; clear * - hb hc hbi_ge hxb3 hy1; omega
              · have hci_eq := (hr_eq i.val i.isLt (by clear * - hir; omega)).1
                dsimp only [bfn, cfn, mfn]; rw [if_pos hik]; clear * - hb hc hbi_gt hci_eq hxb3 hy1; omega
            · have hci_eq := (hr_eq i.val i.isLt (by clear * - hik hrk; omega)).1
              dsimp only [bfn, cfn, mfn]; rw [if_neg hik]; clear * - hb hc hci_eq hxb3 hy1; omega)
    · have hyeq : yc = xb := by clear * - hxy hy2 hy1; omega
      have hsame : ∀ (b1 c1 : List S5Item) (hb1l : b1.length = M) (hc1l : c1.length = M)
          (hb1lex : List.Pairwise s5LexItems b1) (hc1lex : List.Pairwise s5LexItems c1)
          (hb1_2 : ∀ it ∈ b1, 2 ≤ it.deg) (hc1_2 : ∀ it ∈ c1, 2 ≤ it.deg)
          (hb1_op1 : ∀ it ∈ b1, ∀ op ∈ it.ops, s5OpDF op = 1)
          (hc1_op1 : ∀ it ∈ c1, ∀ op ∈ it.ops, s5OpDF op = 1)
          (hb1_tn : (b1[M - 1]'(by clear * - hM4 hb1l; omega)).ops ≠ [])
          (hc1_tn : (c1[M - 1]'(by clear * - hM4 hc1l; omega)).ops ≠ [])
          (hxb_e : (b1[M - 1]'(by clear * - hM4 hb1l; omega)).deg = xb)
          (hyc_e : (c1[M - 1]'(by clear * - hM4 hc1l; omega)).deg = xb)
          (hb1_0 : (b1[0]'(by clear * - hM4 hb1l; omega)).deg ≤ 2 * xb)
          (hc1_0 : (c1[0]'(by clear * - hM4 hc1l; omega)).deg ≤ 2 * xb)
          (h2b : 2 * sr + 4 ≤ (b1.map (fun it => it.deg - 2)).sum + (c1.filter (fun it => decide (xb < it.deg))).length)
          (h2c : 2 * sr + 4 ≤ (c1.map (fun it => it.deg - 2)).sum + (b1.filter (fun it => decide (xb < it.deg))).length)
          (hD1 : s5DcapAll b1 c1 < sr)
          (hkr1 : (b1.filter (fun it => decide (xb < it.deg))).length ≤ (c1.filter (fun it => decide (xb < it.deg))).length), False := by
        intro b1 c1 hb1l hc1l hb1lex hc1lex hb1_2 hc1_2 hb1_op1 hc1_op1 hb1_tn hc1_tn hxb_e hyc_e hb1_0 hc1_0 h2b h2c hD1 hkr1
        have hbpw1 : List.Pairwise (fun a b => a.deg ≥ b.deg) b1 := hb1lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
        have hcpw1 : List.Pairwise (fun a b => a.deg ≥ b.deg) c1 := hc1lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
        rcases s5_tail_dirty_count b1 (by clear * - hM4; omega) hb1l hb1lex hb1_op1 hb1_tn with ⟨hk1M, hk1_iff, hk1_eq, _, _⟩
        rcases s5_tail_dirty_count c1 (by clear * - hM4; omega) hc1l hc1lex hc1_op1 hc1_tn with ⟨hr1M, hr1_iff, hr1_eq, _, _⟩
        rw [hxb_e] at hk1M hk1_iff hk1_eq; rw [hyc_e] at hr1M hr1_iff hr1_eq
        let k1 := (b1.filter (fun it => decide (xb < it.deg))).length
        let r1 := (c1.filter (fun it => decide (xb < it.deg))).length
        let bf1 : Fin M → ℕ := fun i => (b1[i.val]'(by clear * - i hb1l; omega)).deg - 2
        let cf1 : Fin M → ℕ := fun i => (c1[i.val]'(by clear * - i hc1l; omega)).deg - 2
        let mf1 : Fin M → ℕ := fun i => min (bf1 i) (cf1 i)
        have hb1_bd : ∀ i (hi : i < M), xb ≤ (b1[i]'(by clear * - hi hb1l; omega)).deg ∧ (b1[i]'(by clear * - hi hb1l; omega)).deg ≤ 2 * xb := fun i hi => by
          refine ⟨?_, le_trans ?_ hb1_0⟩
          · rw [← hxb_e]; by_cases he : i = M - 1; subst he; exact le_rfl
            exact list_pairwise_ge_getElem hbpw1 (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM4 hb1l; omega)
          · cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw1 (i := 0) (j := j + 1) (by omega) (by clear * - hi hb1l; omega)
        have hc1_bd : ∀ i (hi : i < M), xb ≤ (c1[i]'(by clear * - hi hc1l; omega)).deg ∧ (c1[i]'(by clear * - hi hc1l; omega)).deg ≤ 2 * xb := fun i hi => by
          refine ⟨?_, le_trans ?_ hc1_0⟩
          · rw [← hyc_e]; by_cases he : i = M - 1; subst he; exact le_rfl
            exact list_pairwise_ge_getElem hcpw1 (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM4 hc1l; omega)
          · cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw1 (i := 0) (j := j + 1) (by omega) (by clear * - hi hc1l; omega)
        have hsb1 : ∑ i : Fin M, bf1 i = (b1.map (fun it => it.deg - 2)).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb1l]); intro i hi _; simp [bf1]
        have hsc1 : ∑ i : Fin M, cf1 i = (c1.map (fun it => it.deg - 2)).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hc1l]); intro i hi _; simp [cf1]
        have hD1_eq : ∑ i : Fin M, mf1 i = s5DcapAll b1 c1 + 1 := by
          have h1 := s5DcapAll_add_one_eq b1 c1 (by clear * - hM4; omega) hb1l hc1l
            (by have := (hb1_bd 0 (by clear * - hM4; omega)).1; clear * - this hxb3; omega)
            (by have := (hc1_bd 0 (by clear * - hM4; omega)).1; clear * - this hxb3; omega)
          have h2 : ∑ i : Fin M, mf1 i = (((b1.map (fun it => it.deg - 2)).zip (c1.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hb1l, hc1l]); intro i hi _; simp [mf1, bf1, cf1]
          rw [h2, h1]
        by_cases hck : ∀ i (hi : i < k1), xb + 2 ≤ (c1[i]'(by clear * - hi hk1M hc1l; omega)).deg
        · have hpt : ∀ i : Fin M, bf1 i + (if i.val < r1 then 1 else 0) ≤ 2 * mf1 i := fun i => by
            have hb := hb1_bd i.val i.isLt; have hc := hc1_bd i.val i.isLt
            by_cases hik : i.val < k1
            · have hci := hck i.val hik
              dsimp only [bf1, cf1, mf1]; rw [if_pos (by clear * - hik hkr1; omega)]; clear * - hb hc hci hxb3; omega
            · have hbi := (hk1_eq i.val i.isLt (by clear * - hik; omega)).1
              by_cases hir : i.val < r1
              · dsimp only [bf1, cf1, mf1]; rw [if_pos hir]; clear * - hb hc hbi hxb3; omega
              · dsimp only [bf1, cf1, mf1]; rw [if_neg hir]; clear * - hb hc hbi hxb3; omega
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hind r1 hr1M, hsb1, hD1_eq] at hsum
          clear * - hsum h2b hD1; omega
        · push Not at hck; rcases hck with ⟨i0, hi0, hci0⟩
          have hpt : ∀ i : Fin M, bf1 i + (if i.val < r1 then 1 else 0) + (cf1 i + (if i.val < k1 then 1 else 0)) ≤ 4 * mf1 i := fun i => by
            have hb := hb1_bd i.val i.isLt; have hc := hc1_bd i.val i.isLt
            by_cases hik : i.val < k1
            · have hbi := (hk1_iff i.val i.isLt).mp hik
              have hci := (hr1_iff i.val i.isLt).mp (by clear * - hik hkr1; omega)
              dsimp only [bf1, cf1, mf1]; rw [if_pos (by clear * - hik hkr1; omega), if_pos hik]
              clear * - hb hc hbi hci hxb3; omega
            · have hbi := (hk1_eq i.val i.isLt (by clear * - hik; omega)).1
              have hci_le : (c1[i.val]'(by clear * - i hc1l; omega)).deg ≤ xb + 1 :=
                le_trans (list_pairwise_ge_getElem hcpw1 (i := i0) (j := i.val) (by clear * - hi0 hik; omega) (by clear * - i hc1l; omega)) (by clear * - hci0; omega)
              by_cases hir : i.val < r1
              · dsimp only [bf1, cf1, mf1]; rw [if_pos hir, if_neg hik]; clear * - hb hc hbi hci_le hxb3; omega
              · dsimp only [bf1, cf1, mf1]; rw [if_neg hir, if_neg hik]; clear * - hb hc hbi hci_le hxb3; omega
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hind r1 hr1M, hind k1 hk1M, hsb1, hsc1, hD1_eq] at hsum
          clear * - hsum h2b h2c hD1; omega
      have hsb_m : (bf.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, bfn i := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp [bfn]
      have hsc_m : (cf.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, cfn i := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp [cfn]
      by_cases hkr : k ≤ r
      · exact hsame bf cf hbfl hcfl hbflex hcflex hb2 hc2 hbf_op1 hcf_op1 hb_tail_ne hc_tail_ne rfl hyeq
          (by clear * - hb0_le hyeq; omega) (by clear * - hc0_le hyeq; omega)
          (by rw [hsb_m]; simpa [r, hyeq] using h2sr_b) (by rw [hsc_m]; exact h2sr_c) hover
          (by simpa [k, r, hyeq] using hkr)
      · exact hsame cf bf hcfl hbfl hcflex hbflex hc2 hb2 hcf_op1 hbf_op1 hc_tail_ne hb_tail_ne hyeq rfl
          (by clear * - hc0_le hyeq; omega) (by clear * - hb0_le hyeq; omega)
          (by rw [hsc_m]; exact h2sr_c) (by rw [hsb_m]; simpa [r, hyeq] using h2sr_b)
          (by rw [s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl
            (by have := (hc_bd 0 (by clear * - hM4; omega)).1; clear * - this hxb3 hxy; omega)
            (by have := (hb_bd 0 (by clear * - hM4; omega)).1; clear * - this hxb3; omega)]; exact hover)
          (by dsimp only [k, r] at hkr; rw [hyeq] at hkr; clear * - hkr; omega)


private lemma s5_both_dirty_xb2_structure {M sr b₁ c₁ : ℕ} (bf cf : List S5Item)
    (hM4 : 4 ≤ M) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hb_tail_ne : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).ops ≠ [])
    (hc_tail_ne : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).ops ≠ [])
    (hxb2 : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg = 2)
    (hyc3 : 3 ≤ (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hb0_le : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ 2 + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hc0_le : (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ 2 + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hbc_d2g : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg + 1 ∨
      (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (h5_d2b : 5 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg →
      3 + sr + 2 * (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + b₁)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hub_c : 3 + sr + s5ItemsDF cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr) :
    (bf.filter (fun it => decide (2 < it.deg))).length ≤
      (cf.filter (fun it => decide ((cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg < it.deg))).length ∧
    (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg = (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg + 2 ∧
    (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg = (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg + 2 := by
  let yc := (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  change 3 ≤ yc at hyc3
  change (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ 2 + yc at hb0_le
  change (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ 2 + yc at hc0_le
  change (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ yc + 1 ∨ _ at hbc_d2g
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  rcases s5_tail_dirty_count bf (by clear * - hM4; omega) hbfl hbflex hbf_op1 hb_tail_ne with ⟨hkM, hk_iff, hk_eq, _, hk_d2⟩
  rcases s5_tail_dirty_count cf (by clear * - hM4; omega) hcfl hcflex hcf_op1 hc_tail_ne with ⟨hrM, hr_iff, hr_eq, hDFc_lb, _⟩
  rw [hxb2] at hkM hk_iff hk_eq
  let k := (bf.filter (fun it => decide (2 < it.deg))).length
  let r := (cf.filter (fun it => decide (yc < it.deg))).length
  change k ≤ M at hkM
  change ∀ i (hi : i < M), i < k ↔ 2 < (bf[i]'(hbfl.symm ▸ hi)).deg at hk_iff
  change ∀ i (hi : i < M), k ≤ i → (bf[i]'(hbfl.symm ▸ hi)).deg = 2 ∧ _ at hk_eq
  change r ≤ M at hrM; change M - r ≤ s5ItemsDF cf at hDFc_lb
  change ∀ i (hi : i < M), i < r ↔ yc < (cf[i]'(hcfl.symm ▸ hi)).deg at hr_iff
  change ∀ i (hi : i < M), r ≤ i → (cf[i]'(hcfl.symm ▸ hi)).deg = yc ∧ _ at hr_eq
  have hb_bd : ∀ i (hi : i < M), 2 ≤ (bf[i]'(by clear * - hi hbfl; omega)).deg ∧
      (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := fun i hi =>
    ⟨hb2 _ (List.getElem_mem _), by cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hbfl; omega)⟩
  have hc_bd : ∀ i (hi : i < M), yc ≤ (cf[i]'(by clear * - hi hcfl; omega)).deg ∧
      (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ yc + 2 := fun i hi => by
    refine ⟨?_, le_trans (b := (cf[0]'(by clear * - hM4 hcfl; omega)).deg) ?_ (by clear * - hc0_le; omega)⟩
    · by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he; omega) (by clear * - hM4 hcfl; omega)
    · cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hcfl; omega)
  let bfn : Fin M → ℕ := fun i => (bf[i.val]'(by clear * - i hbfl; omega)).deg - 2
  let cfn : Fin M → ℕ := fun i => (cf[i.val]'(by clear * - i hcfl; omega)).deg - 2
  let mfn : Fin M → ℕ := fun i => min (bfn i) (cfn i)
  have hsb : ∑ i : Fin M, bfn i = 1 + sr + c₁ := by
    have h1 := list_sum_sub2_items bf hb2
    have h2 : ∑ i : Fin M, bfn i = (bf.map (fun it => it.deg - 2)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp [bfn]
    rw [h2]; clear * - h1 hs1 hbfl; omega
  have hsc : ∑ i : Fin M, cfn i = 1 + sr + b₁ := by
    have h1 := list_sum_sub2_items cf hc2
    have h2 : ∑ i : Fin M, cfn i = (cf.map (fun it => it.deg - 2)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp [cfn]
    rw [h2]; clear * - h1 hs1 hs2 hcfl; omega
  have hD : ∑ i : Fin M, mfn i = s5DcapAll bf cf + 1 := by
    have hbf0_3 : 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by
      by_contra hlt; have hall2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 := fun i hi => by
        have := hb_bd i hi; clear * - this hlt; omega
      have hz : ∑ i : Fin M, bfn i = 0 := Finset.sum_eq_zero (fun i _ => by simp [bfn, hall2 i.val i.isLt])
      clear * - hz hsb; omega
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0_3
      (by have := (hc_bd 0 (by clear * - hM4; omega)).1; clear * - this hyc3; omega)
    have h2 : ∑ i : Fin M, mfn i = (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [mfn, bfn, cfn]
    rw [h2, h1]
  have hind : ∀ t ≤ M, ∑ i : Fin M, (if i.val < t then (1 : ℕ) else 0) = t := fun t ht => by
    have hcard : (Finset.univ.filter (fun i : Fin M => i.val < t)).card = t := by
      have hbi : Finset.univ.filter (fun i : Fin M => i.val < t) =
          (Finset.range t).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this ht; omega⟩,
            fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨v, hv, he⟩ => by rw [← he]; exact hv⟩
      rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  have h2sr_b : 2 * sr + 4 ≤ (∑ i : Fin M, bfn i) + r := by clear * - hsb hub_c hDFc_lb hrM; omega
  have hcontra_b : (∀ i : Fin M, bfn i + (if i.val < r then 1 else 0) ≤ 2 * mfn i) → False := fun hpt => by
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hind r hrM, hD] at hsum
    clear * - hsum h2sr_b hover; omega
  by_cases hb0_le1 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ yc + 1
  · exfalso
    by_cases hkr : k ≤ r
    · have hle : ∑ i : Fin M, bfn i ≤ ∑ i : Fin M, mfn i := Finset.sum_le_sum (fun i _ => by
        have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
        by_cases hik : i.val < k
        · have hci := (hr_iff i.val i.isLt).mp (by clear * - hik hkr; omega)
          dsimp only [bfn, cfn, mfn]; clear * - hb hc hci hb0_le1; omega
        · have hbi := (hk_eq i.val i.isLt (by clear * - hik; omega)).1
          dsimp only [bfn, cfn, mfn]; clear * - hbi; omega)
      rw [hsb, hD] at hle; clear * - hle hover; omega
    · exact hcontra_b (fun i => by
        have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
        by_cases hir : i.val < r
        · have hci := (hr_iff i.val i.isLt).mp hir
          have hbi := (hk_iff i.val i.isLt).mp (by clear * - hir hkr; omega)
          dsimp only [bfn, cfn, mfn]; rw [if_pos hir]; clear * - hb hc hbi hci hb0_le1; omega
        · dsimp only [bfn, cfn, mfn]; rw [if_neg hir]; clear * - hb hc hb0_le1 hyc3; omega)
  · have hb0_eq : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = yc + 2 := by clear * - hb0_le hb0_le1; omega
    have hc0_eq : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = yc + 2 := by
      rcases hbc_d2g with hle1 | hle0
      · exfalso; clear * - hb0_eq hle1; omega
      · clear * - hb0_eq hle0 hc0_le; omega
    refine ⟨?_, hb0_eq, hc0_eq⟩
    change k ≤ r
    by_contra hkr
    have hrk : r < k := by clear * - hkr; omega
    have hr_pos : 1 ≤ r := by
      have := (hr_iff 0 (by clear * - hM4; omega)).mpr (by clear * - hc0_eq; omega); clear * - this; omega
    by_cases hyc4 : 4 ≤ yc
    · exact hcontra_b (fun i => by
        have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
        by_cases hir : i.val < r
        · have hci := (hr_iff i.val i.isLt).mp hir
          have hbi := (hk_iff i.val i.isLt).mp (by clear * - hir hrk; omega)
          dsimp only [bfn, cfn, mfn]; rw [if_pos hir]; clear * - hb hc hbi hci hb0_eq hyc4; omega
        · dsimp only [bfn, cfn, mfn]; rw [if_neg hir]; clear * - hb hc hb0_eq hyc4; omega)
    · have hyc_eq3 : yc = 3 := by clear * - hyc3 hyc4; omega
      by_cases hbr3 : (bf[r - 1]'(by clear * - hr_pos hrM hbfl; omega)).deg = 3
      · exact hcontra_b (fun i => by
          have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
          by_cases hir : i.val < r
          · have hci := (hr_iff i.val i.isLt).mp hir
            have hbi := (hk_iff i.val i.isLt).mp (by clear * - hir hrk; omega)
            dsimp only [bfn, cfn, mfn]; rw [if_pos hir]; clear * - hb hc hbi hci hb0_eq hyc_eq3; omega
          · have hbi_le3 : (bf[i.val]'(by clear * - i hbfl; omega)).deg ≤ 3 :=
              le_trans (list_pairwise_ge_getElem hbpw (i := r - 1) (j := i.val) (by clear * - hr_pos hir; omega) (by clear * - i hbfl; omega)) (by clear * - hbr3; omega)
            dsimp only [bfn, cfn, mfn]; rw [if_neg hir]; clear * - hb hc hbi_le3 hyc_eq3; omega)
      · have hbr4 : 4 ≤ (bf[r - 1]'(by clear * - hr_pos hrM hbfl; omega)).deg := by
          have hgt := (hk_iff (r - 1) (by clear * - hr_pos hrM; omega)).mp (by clear * - hr_pos hrk; omega)
          clear * - hgt hbr3; omega
        have hd2_eq : M - k = (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
          simpa [k, hxb2] using hk_d2 hxb2
        have h5b := h5_d2b (by clear * - hb0_eq hyc_eq3; omega)
        have h2sr_c : 2 * sr + 4 + M ≤ (∑ i : Fin M, cfn i) + 2 * k := by
          clear * - hsc h5b hd2_eq hkM; omega
        have hpt : ∀ i : Fin M, cfn i + 2 * (if i.val < k then 1 else 0) ≤ 2 * mfn i + 1 := fun i => by
          have hb := hb_bd i.val i.isLt; have hc := hc_bd i.val i.isLt
          by_cases hir : i.val < r
          · have hbi4 : 4 ≤ (bf[i.val]'(by clear * - i hbfl; omega)).deg := by
              by_cases he : i.val = r - 1
              · simp only [he]; exact hbr4
              · exact le_trans hbr4 (list_pairwise_ge_getElem hbpw (i := i.val) (j := r - 1) (by clear * - hir he hr_pos; omega) (by clear * - hr_pos hrM hbfl; omega))
            have hci := (hr_iff i.val i.isLt).mp hir
            dsimp only [bfn, cfn, mfn]; rw [if_pos (by clear * - hir hrk; omega)]; clear * - hb hc hbi4 hci hb0_eq hyc_eq3; omega
          · have hci := (hr_eq i.val i.isLt (by clear * - hir; omega)).1
            by_cases hik : i.val < k
            · have hbi := (hk_iff i.val i.isLt).mp hik
              dsimp only [bfn, cfn, mfn]; rw [if_pos hik]; clear * - hb hc hbi hci hyc_eq3; omega
            · dsimp only [bfn, cfn, mfn]; rw [if_neg hik]; clear * - hb hc hci hyc_eq3; omega
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, hind k hkM, hD] at hsum
        clear * - hsum h2sr_c hover; omega


private lemma s5_both_dirty_kr_loop :
    ∀ (steps : ℕ) {M sr b₁ c₁ yc Dm : ℕ} (bf cf : List S5Item)
      (hM3 : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : 3 ≤ yc) (_ : 2 ≤ Dm)
      (hbfl : bf.length = M) (hcfl : cf.length = M),
      List.Pairwise s5LexItems bf → List.Pairwise s5LexItems cf →
      (∀ it ∈ bf, it.valid true) → (∀ it ∈ cf, it.valid false) →
      (bf[0]'(s5_lt0 hbfl hM3)).deg = yc + 2 → (cf[0]'(s5_lt0 hcfl hM3)).deg = yc + 2 →
      (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ cf, it.ops = [] ∨ (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op, it.ops = [op] ∧ 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ cf, yc ≤ it.deg) →
      (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1) →
      (∀ it ∈ bf, it.deg = yc + 2 → Dm - 2 ≤ it.dF) →
      (steps + 2 ≤ (bf.filter (fun it => decide (it.deg = yc + 2))).length) →
      ((cf.filter (fun it => decide (it.deg = yc + 2))).length + steps ≤
        (bf.filter (fun it => decide (it.deg = yc + 2))).length) →
      (2 * steps + 2 ≤ (cf.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length) →
      ((bf.filter (fun it => decide (2 < it.deg))).length + steps ≤
        (cf.filter (fun it => decide (yc < it.deg))).length) →
      (steps * yc ≤ sr) →
      (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF bf ≤ M + b₁ →
      (Dm = 2 ∨ Dm ≤ s5ItemsDF cf) →
      ∃ (bf' cf' : List S5Item) (sr' Dm' : ℕ) (hbf3 : 3 ≤ bf'.length) (hcf_l : cf'.length = bf'.length),
        bf'.length = M - steps ∧ sr' = sr - steps * yc ∧ 2 ≤ Dm' ∧
        List.Pairwise s5LexItems bf' ∧ List.Pairwise s5LexItems cf' ∧
        (∀ it ∈ bf', it.valid true) ∧ (∀ it ∈ cf', it.valid false) ∧
        (bf'[0]'(s5g_lt0_ge3 hbf3)).deg = yc + 2 ∧ (cf'[0]'(hcf_l.symm ▸ s5g_lt0_ge3 hbf3)).deg = yc + 2 ∧
        (∀ it ∈ bf', ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf', ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ it ∈ cf', it.ops = [] ∨ (∀ op ∈ it.ops, s5OpDF op = 1) ∨
          ∃ op, it.ops = [op] ∧ 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ it ∈ cf', yc ≤ it.deg) ∧
        (∀ z ∈ bf', z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf'.erase z, z.dF ≤ w.dF + 1) ∧
        2 ≤ (bf'.filter (fun it => decide (it.deg = yc + 2))).length ∧
        (∀ it ∈ bf', it.deg = yc + 2 → Dm' - 2 ≤ it.dF) ∧
        (bf'.map S5Item.deg).sum = (2 * bf'.length + 1) + sr' + c₁ ∧
        (bf'.map S5Item.deg).sum + b₁ = (cf'.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' =
          s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf ∧
        s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' =
          s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf ∧
        sr' + s5ItemsDS bf' + s5ItemsDS cf' = sr + s5ItemsDS bf + s5ItemsDS cf ∧
        (2 * bf'.length + 1) + s5ItemsDF bf' + s5ItemsDF cf' =
          (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf ∧
        sr' + 3 ≤ bf'.length + c₁ ∧ sr' + 3 ≤ bf'.length + b₁ ∧
        3 + sr' + s5ItemsDF bf' ≤ bf'.length + b₁ ∧
        (Dm' = 2 ∨ Dm' ≤ s5ItemsDF cf') ∧
        (s5DcapAll bf' cf' + steps * (yc - 1) = s5DcapAll bf cf) := by
  intro steps
  induction steps with
  | zero =>
    intro M sr b₁ c₁ yc Dm bf cf hM3 hb1 hc1 hyc3 hDm2 hbfl hcfl hbflex hcflex hbf_all hcf_all
      hbf0 hcf0 hbf_op1 hcf_ops hcf_sh hcf_lb hbf_d2 hDm_bhi hnbhi haCB hncl hkr hsr_ge hs1 hs2 hsrc hsrb hub_b hDm_ex
    exact ⟨bf, cf, sr, Dm, by clear * - hM3 hbfl; omega, by clear * - hbfl hcfl; omega,
      by clear * - hbfl; omega, by omega, hDm2, hbflex, hcflex, hbf_all, hcf_all,
      hbf0, hcf0, hbf_op1, hcf_ops, hcf_sh, hcf_lb, hbf_d2, hnbhi, hDm_bhi,
      by simpa [hbfl] using hs1, hs2, rfl, rfl, rfl, by simp [hbfl],
      by simpa [hbfl] using hsrc, by simpa [hbfl] using hsrb, by simpa [hbfl] using hub_b, hDm_ex, by omega⟩
  | succ s ih =>
    intro M sr b₁ c₁ yc Dm bf cf hM3 hb1 hc1 hyc3 hDm2 hbfl hcfl hbflex hcflex hbf_all hcf_all
      hbf0 hcf0 hbf_op1 hcf_ops hcf_sh hcf_lb hbf_d2 hDm_bhi hnbhi haCB hncl hkr hsr_ge hs1 hs2 hsrc hsrb hub_b hDm_ex
    have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    let nb := (bf.filter (fun it => decide (it.deg = yc + 2))).length
    let nc := (cf.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length
    have hnb_le : nb ≤ M := by have := List.length_filter_le (p := fun it : S5Item => decide (it.deg = yc + 2)) bf; clear * - this hbfl; omega
    have hnc_le : nc ≤ M := by have := List.length_filter_le (p := fun it : S5Item => decide (it.deg = yc + 1 ∧ it.ops = [])) cf; clear * - this hcfl; omega
    have hM4 : 4 ≤ M := by clear * - hnbhi hnb_le hncl hnc_le; omega
    have hb_top_eq : ∀ i (hi : i < nb), (bf[i]'(by clear * - hi hnb_le hbfl; omega)).deg = yc + 2 := by
      have htake : bf.filter (fun it => decide (it.deg = yc + 2)) = bf.take nb := by
        have haux : ∀ (K : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) K →
            (∀ z ∈ K, z.deg ≤ yc + 2) →
            K.filter (fun it => decide (it.deg = yc + 2)) = K.take (K.filter (fun it => decide (it.deg = yc + 2))).length := by
          intro K; induction K with
          | nil => intro _ _; simp
          | cons a r ihk =>
            intro hp hle; rcases List.pairwise_cons.mp hp with ⟨ha, hr⟩
            by_cases he : a.deg = yc + 2
            · rw [List.filter_cons_of_pos (by simpa using he), List.length_cons, List.take_succ_cons]
              congr 1; exact ihk hr (fun z hz => hle z (by simp [hz]))
            · have hall : ∀ z ∈ r, z.deg ≠ yc + 2 := fun z hz => by
                have h1 := ha z hz; have h2 := hle a (by simp); clear * - h1 h2 he; omega
              have hnil : r.filter (fun it => decide (it.deg = yc + 2)) = [] :=
                List.filter_eq_nil_iff.mpr (fun z hz => by simp [hall z hz])
              rw [List.filter_cons_of_neg (by simpa using he), hnil, List.length_nil, List.take_zero]
        exact haux bf hbpw (fun z hz => by
          rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
          cases j with | zero => clear * - hbf0; omega | succ m =>
            have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hbf0; omega)
      intro i hi
      have hm : bf[i]'(by clear * - hi hnb_le hbfl; omega) ∈ bf.take nb :=
        List.mem_iff_getElem.mpr ⟨i, by simp [hbfl]; clear * - hi hnb_le; omega, by simp⟩
      rw [← htake] at hm; simpa using (List.mem_filter.mp hm).2
    let jb := nb - 1
    have hjb_lt : jb < M := by clear * - hnbhi hnb_le; omega
    have hjb_deg : (bf[jb]'(by clear * - hjb_lt hbfl; omega)).deg = yc + 2 := hb_top_eq jb (by clear * - hnbhi; omega)
    have hjb_min : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = yc + 2 →
        (bf[jb]'(by clear * - hjb_lt hbfl; omega)).dF ≤ (bf[i]'(by clear * - hi hbfl; omega)).dF := by
      intro i hi hdeg
      have hilt : i < nb := by
        by_contra hge
        have hnb_add : nb + 1 ≤ (bf.filter (fun it => decide (it.deg = yc + 2))).length := by
          have hsp : bf = bf.take (i + 1) ++ bf.drop (i + 1) := (List.take_append_drop (i + 1) bf).symm
          have hflt : (bf.take (i + 1)).filter (fun it => decide (it.deg = yc + 2)) = bf.take (i + 1) :=
            List.filter_eq_self.mpr (fun z hz => by
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              simp only [List.getElem_take, decide_eq_true_eq]
              have hle0 : (bf[j]'(by simp [hbfl] at hj; clear * - hj hi hbfl; omega)).deg ≤ yc + 2 := by
                cases j with | zero => clear * - hbf0; omega | succ m =>
                  have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) (by simp [hbfl] at hj; clear * - hj hi hbfl; omega); clear * - this hbf0; omega
              have hge_i : yc + 2 ≤ (bf[j]'(by simp [hbfl] at hj; clear * - hj hi hbfl; omega)).deg := by
                by_cases hje : j = i; subst hje; clear * - hdeg; omega
                have := list_pairwise_ge_getElem hbpw (i := j) (j := i) (by simp [hbfl] at hj; clear * - hj hje; omega) (by clear * - hi hbfl; omega); clear * - this hdeg; omega
              clear * - hle0 hge_i; omega)
          have h1 : (bf.take (i + 1)).length ≤ nb := by
            dsimp only [nb]; (conv_rhs => rw [hsp, List.filter_append, hflt]); rw [List.length_append]; omega
          simp only [List.length_take, hbfl, Nat.min_eq_left (show i + 1 ≤ M by clear * - hi; omega)] at h1
          clear * - h1 hge; omega
        dsimp only [nb] at hnb_add; clear * - hnb_add; omega
      by_cases he : i = jb
      · subst he; exact le_rfl
      · have hrel := List.pairwise_iff_getElem.mp hbflex i jb (by clear * - hi hbfl; omega) (by clear * - hjb_lt hbfl; omega) (by clear * - hilt he; omega)
        dsimp only [s5LexItems] at hrel; clear * - hrel hdeg hjb_deg; omega
    have hex_2c : ∃ hc jc, ∃ hhcM : hc < M, ∃ hjcM : jc < M, jc ≠ hc ∧
        (cf[hc]'(by clear * - hhcM hcfl; omega)).deg = yc + 1 ∧ (cf[hc]'(by clear * - hhcM hcfl; omega)).ops = [] ∧
        (cf[jc]'(by clear * - hjcM hcfl; omega)).deg = yc + 1 ∧ (cf[jc]'(by clear * - hjcM hcfl; omega)).ops = [] := by
      let idxs := (List.finRange M).filter (fun i : Fin M =>
        decide ((cf[i.val]'(by clear * - i hcfl; omega)).deg = yc + 1 ∧ (cf[i.val]'(by clear * - i hcfl; omega)).ops = []))
      have hlen_eq : idxs.length = nc := by
        have hmap : cf = (List.finRange M).map (fun i : Fin M => cf[i.val]'(by clear * - i hcfl; omega)) := by
          apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
        dsimp only [nc, idxs]; conv_rhs => rw [hmap, List.filter_map]
        rw [List.length_map]; rfl
      have hge2 : 2 ≤ idxs.length := by rw [hlen_eq]; clear * - hncl; omega
      have hnd : idxs.Nodup := (List.nodup_finRange M).filter _
      cases hq : idxs with
      | nil => simp [hq] at hge2
      | cons i1 r1 =>
        cases r1 with
        | nil => simp [hq] at hge2
        | cons i2 r2 =>
          have hi1 : i1 ∈ idxs := by simp [hq]
          have hi2 : i2 ∈ idxs := by simp [hq]
          have hne : i2 ≠ i1 := by
            rw [hq] at hnd; exact fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
          have hp1 := (List.mem_filter.mp hi1).2; have hp2 := (List.mem_filter.mp hi2).2
          simp only [decide_eq_true_eq] at hp1 hp2
          exact ⟨i1.val, i2.val, i1.isLt, i2.isLt, fun h => hne (Fin.ext h), hp1.1, hp1.2, hp2.1, hp2.2⟩
    rcases hex_2c with ⟨hc, jc, hhcM, hjcM, hjc_ne, hhc_deg, hhc_nil, hjc_deg, hjc_nil⟩
    have hhc_ne0 : hc ≠ 0 := by intro h; subst h; clear * - hhc_deg hcf0; omega
    have hjc_ne0 : jc ≠ 0 := by intro h; subst h; clear * - hjc_deg hcf0; omega
    rcases s5_pk_step_pairC_host bf cf hM4 hbfl hcfl hbf_all hcf_all hjb_lt hhcM hjcM hjc_ne
        ⟨0, by clear * - hM4; omega, by clear * - hnbhi; omega, by clear * - hbf0 hyc3; omega⟩
        (Or.inr ⟨0, by clear * - hM4; omega, hhc_ne0.symm, hjc_ne0.symm, by clear * - hcf0 hyc3; omega⟩)
        (by clear * - hjb_deg hjc_deg; omega) (by clear * - hjb_deg hjc_deg hhc_deg hyc3; omega)
        (by have h1 : yc ≤ (s + 1) * yc := Nat.le_mul_of_pos_left yc (Nat.succ_pos s); clear * - hjb_deg h1 hsr_ge; omega) hs1 hs2 hsrc hsrb with
      ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, _, hcnlex, hcn_all, _, hc0'_in,
       hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
    let bj := bf[jb]'(by clear * - hjb_lt hbfl; omega)
    let cj := cf[jc]'(by clear * - hjcM hcfl; omega)
    let c0 := cf[hc]'(by clear * - hhcM hcfl; omega)
    let op : S5Op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
    change c0' ∈ cn at hc0'_in
    change bj ::ₘ (bn : Multiset S5Item) = (bf : Multiset S5Item) at hbn_eq
    change cj ::ₘ c0 ::ₘ (cn : Multiset S5Item) = c0' ::ₘ (cf : Multiset S5Item) at hcn_eq
    have hcj_dF0 : cj.dF = 0 := by dsimp only [cj, S5Item.dF]; rw [hjc_nil]; rfl
    have hop_df : s5OpDF op = 2 + bj.dF := by
      dsimp only [op, s5OpDF]; change 2 + bj.dF + cj.dF = 2 + bj.dF; omega
    have hc0'_deg : c0'.deg = yc := by dsimp only [c0', c0, bj, cj]; clear * - hhc_deg hjb_deg hjc_deg; omega
    have hc0'_ops : c0'.ops = [op] := by simp [c0', c0, hhc_nil]
    let Dm1 := max Dm (2 + bj.dF)
    have hDm1_2 : 2 ≤ Dm1 := le_trans hDm2 (le_max_left _ _)
    have hbn_sub : ∀ it ∈ bn, it ∈ bf := fun it hit => by
      have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; exact Multiset.mem_coe.mp hm
    have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn := hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hnb_next : (bn.filter (fun it => decide (it.deg = yc + 2))).length = nb - 1 := by
      let P : S5Item → Prop := fun it => it.deg = yc + 2
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbn_eq
      have hbj_d : P bj := hjb_deg
      rw [Multiset.filter_cons_of_pos (p := P) _ hbj_d, Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [nb, P] at h1 ⊢; clear * - h1; omega
    have hbn0_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = yc + 2 := by
      have hge1 : 1 ≤ (bn.filter (fun it => decide (it.deg = yc + 2))).length := by rw [hnb_next]; clear * - hnbhi; omega
      have hne : bn.filter (fun it => decide (it.deg = yc + 2)) ≠ [] := by intro h; simp [h] at hge1
      rcases List.exists_mem_of_ne_nil _ hne with ⟨w, hw⟩
      rcases List.mem_filter.mp hw with ⟨hwin, hwdeg⟩; simp only [decide_eq_true_eq] at hwdeg
      have hle0 : w.deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
        rcases List.getElem_of_mem hwin with ⟨j, hj, rfl⟩
        cases j with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbn_pw (i := 0) (j := m + 1) (by omega) hj
      have hbn0_le : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ yc + 2 := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨j, hj, hj_eq⟩
        rw [← hj_eq]; cases j with | zero => clear * - hbf0; omega | succ m =>
          have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hbf0; omega
      clear * - hle0 hwdeg hbn0_le; omega
    have hcn0_eq : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = yc + 2 := by
      have hc0_in : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cn := by
        have hm : cf[0]'(by clear * - hM4 hcfl; omega) ∈ (c0' ::ₘ (cf : Multiset S5Item)) := by simp [List.getElem_mem]
        rw [← hcn_eq] at hm
        rcases Multiset.mem_cons.mp hm with h1 | hm2
        · exfalso; have := congrArg S5Item.deg h1; dsimp only [cj] at this; clear * - this hcf0 hjc_deg; omega
        · rcases Multiset.mem_cons.mp hm2 with h2 | h3
          · exfalso; have := congrArg S5Item.deg h2; dsimp only [c0] at this; clear * - this hcf0 hhc_deg; omega
          · exact Multiset.mem_coe.mp h3
      have hle0 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        rcases List.getElem_of_mem hc0_in with ⟨j, hj, hj_eq⟩
        rw [← hj_eq]; cases j with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcn_pw (i := 0) (j := m + 1) (by omega) hj
      have hcn0_le : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ yc + 2 := by
        have hm : cn[0]'(by clear * - hM4 hcnl; omega) ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [List.getElem_mem]
        rw [hcn_eq] at hm
        rcases Multiset.mem_cons.mp hm with h1 | h2
        · rw [h1, hc0'_deg]; omega
        · rcases List.getElem_of_mem (Multiset.mem_coe.mp h2) with ⟨j, hj, hj_eq⟩
          rw [← hj_eq]; cases j with | zero => clear * - hcf0; omega | succ m =>
            have := list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hcf0; omega
      clear * - hle0 hcf0 hcn0_le; omega
    have hnc_next : (cn.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length = nc - 2 := by
      let P : S5Item → Prop := fun it => it.deg = yc + 1 ∧ it.ops = []
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
      have hcj_p : P cj := ⟨hjc_deg, hjc_nil⟩
      have hc0_p : P c0 := ⟨hhc_deg, hhc_nil⟩
      have hc0'_f : ¬ P c0' := fun h => by clear * - h hc0'_deg; omega
      rw [Multiset.filter_cons_of_pos (p := P) _ hcj_p, Multiset.filter_cons_of_pos (p := P) _ hc0_p,
        Multiset.filter_cons_of_neg (p := P) _ hc0'_f, Multiset.card_cons, Multiset.card_cons,
        Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
      dsimp only [nc, P] at h1 ⊢; clear * - h1; omega
    have hkr_next : (bn.filter (fun it => decide (2 < it.deg))).length + s ≤
        (cn.filter (fun it => decide (yc < it.deg))).length := by
      let Pb : S5Item → Prop := fun it => 2 < it.deg
      let Pc : S5Item → Prop := fun it => yc < it.deg
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter Pb).card) hbn_eq
      have h2 := congrArg (fun m : Multiset S5Item => (m.filter Pc).card) hcn_eq
      have hbj_gt2 : Pb bj := by dsimp only [Pb, bj]; clear * - hjb_deg hyc3; omega
      have hcj_gty : Pc cj := by dsimp only [Pc, cj]; clear * - hjc_deg; omega
      have hc0_gty : Pc c0 := by dsimp only [Pc, c0]; clear * - hhc_deg; omega
      have hc0'_ng : ¬ Pc c0' := by dsimp only [Pc]; clear * - hc0'_deg; omega
      rw [Multiset.filter_cons_of_pos (p := Pb) _ hbj_gt2, Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at h1
      rw [Multiset.filter_cons_of_pos (p := Pc) _ hcj_gty, Multiset.filter_cons_of_pos (p := Pc) _ hc0_gty,
        Multiset.filter_cons_of_neg (p := Pc) _ hc0'_ng, Multiset.card_cons, Multiset.card_cons,
        Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h2
      dsimp only [Pb, Pc] at h1 h2; clear * - h1 h2 hkr; omega
    have haC_eq : (cn.filter (fun it => decide (it.deg = yc + 2))).length = (cf.filter (fun it => decide (it.deg = yc + 2))).length := by
      let P : S5Item → Prop := fun it => it.deg = yc + 2
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hcn_eq
      have hcj_n : ¬ P cj := by dsimp only [P, cj]; clear * - hjc_deg; omega
      have hc0_n : ¬ P c0 := by dsimp only [P, c0]; clear * - hhc_deg; omega
      have hc0'_n : ¬ P c0' := by dsimp only [P]; clear * - hc0'_deg; omega
      rw [Multiset.filter_cons_of_neg (p := P) _ hcj_n, Multiset.filter_cons_of_neg (p := P) _ hc0_n,
        Multiset.filter_cons_of_neg (p := P) _ hc0'_n, Multiset.filter_coe, Multiset.filter_coe,
        Multiset.coe_card, Multiset.coe_card] at h1
      exact h1
    have hdcap_step : s5DcapAll bn cn + (yc - 1) = s5DcapAll bf cf := by
      have hD_form : ∀ (B C : List S5Item) (N : ℕ) (hN3 : 3 ≤ N) (hBl : B.length = N) (hCl : C.length = N),
          List.Pairwise (fun a b => a.deg ≥ b.deg) B → List.Pairwise (fun a b => a.deg ≥ b.deg) C →
          (∀ it ∈ B, 2 ≤ it.deg ∧ it.deg ≤ yc + 2) → (∀ it ∈ C, yc ≤ it.deg ∧ it.deg ≤ yc + 2) →
          (B[0]'(by clear * - hN3 hBl; omega)).deg = yc + 2 → (C[0]'(by clear * - hN3 hCl; omega)).deg = yc + 2 →
          (B.filter (fun it => decide (2 < it.deg))).length ≤ (C.filter (fun it => decide (yc < it.deg))).length →
          (C.filter (fun it => decide (it.deg = yc + 2))).length ≤ (B.filter (fun it => decide (it.deg = yc + 2))).length →
          s5DcapAll B C + 1 + (B.filter (fun it => decide (it.deg = yc + 2))).length =
            (B.map (fun it => it.deg - 2)).sum + (C.filter (fun it => decide (it.deg = yc + 2))).length := by
        intro B C N hN3 hBl hCl hBpw hCpw hBbd hCbd hB0 hC0 hBkr hCB2
        have h1 := s5DcapAll_add_one_eq B C (by clear * - hN3; omega) hBl hCl
          (by clear * - hB0 hyc3; omega) (by clear * - hC0 hyc3; omega)
        let kB := (B.filter (fun it => decide (2 < it.deg))).length
        let rC := (C.filter (fun it => decide (yc < it.deg))).length
        let aB := (B.filter (fun it => decide (it.deg = yc + 2))).length
        let aC := (C.filter (fun it => decide (it.deg = yc + 2))).length
        have htake_eq : ∀ (L : List S5Item) (thr : ℕ), List.Pairwise (fun a b => a.deg ≥ b.deg) L →
            ∀ i (hi : i < L.length), i < (L.filter (fun it => decide (thr < it.deg))).length ↔ thr < (L[i]'hi).deg := by
          intro L thr hLp
          have htk : L.filter (fun it => decide (thr < it.deg)) = L.take (L.filter (fun it => decide (thr < it.deg))).length := by
            clear * - hLp; induction L with
            | nil => simp
            | cons a r ihl =>
              rcases List.pairwise_cons.mp hLp with ⟨ha, hr⟩
              by_cases h : thr < a.deg
              · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
                congr 1; exact ihl hr
              · have hn : r.filter (fun it => decide (thr < it.deg)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun z hz => by have := ha z hz; simp; clear * - this h; omega)
                rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]
          intro i hi; constructor
          · intro hilt
            have hm : L[i]'hi ∈ L.take (L.filter (fun it => decide (thr < it.deg))).length :=
              List.mem_iff_getElem.mpr ⟨i, by simp; exact ⟨hilt, hi⟩, by simp⟩
            rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
          · intro hgt; by_contra hge
            have hsp : L = L.take (i + 1) ++ L.drop (i + 1) := (List.take_append_drop (i + 1) L).symm
            have hf : (L.take (i + 1)).filter (fun it => decide (thr < it.deg)) = L.take (i + 1) :=
              List.filter_eq_self.mpr (fun z hz => by
                rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
                simp only [List.getElem_take, decide_eq_true_eq]
                by_cases hje : j = i
                · subst hje; exact hgt
                · have := list_pairwise_ge_getElem hLp (i := j) (j := i) (by simp at hj; clear * - hj hje; omega) hi; clear * - this hgt; omega)
            have hle : (L.take (i + 1)).length ≤ (L.filter (fun it => decide (thr < it.deg))).length := by
              (conv_rhs => rw [hsp, List.filter_append, hf]); rw [List.length_append]; omega
            simp only [List.length_take, Nat.min_eq_left (show i + 1 ≤ L.length by clear * - hi; omega)] at hle
            clear * - hle hge; omega
        have hB2_iff : ∀ i (hi : i < N), i < aB ↔ (B[i]'(by clear * - hi hBl; omega)).deg = yc + 2 := fun i hi => by
          have hf_eq : B.filter (fun it => decide (it.deg = yc + 2)) = B.filter (fun it => decide (yc + 1 < it.deg)) :=
            List.filter_congr (fun z hz => by have := hBbd z hz; simp only [decide_eq_decide]; clear * - this; omega)
          dsimp only [aB]; rw [hf_eq, htake_eq B (yc + 1) hBpw i (by clear * - hi hBl; omega)]
          have := hBbd _ (List.getElem_mem (n := i) (by clear * - hi hBl; omega)); clear * - this; omega
        have hC2_iff : ∀ i (hi : i < N), i < aC ↔ (C[i]'(by clear * - hi hCl; omega)).deg = yc + 2 := fun i hi => by
          have hf_eq : C.filter (fun it => decide (it.deg = yc + 2)) = C.filter (fun it => decide (yc + 1 < it.deg)) :=
            List.filter_congr (fun z hz => by have := hCbd z hz; simp only [decide_eq_decide]; clear * - this; omega)
          dsimp only [aC]; rw [hf_eq, htake_eq C (yc + 1) hCpw i (by clear * - hi hCl; omega)]
          have := hCbd _ (List.getElem_mem (n := i) (by clear * - hi hCl; omega)); clear * - this; omega
        have hpt_eq : ∀ i : Fin N, min ((B[i.val]'(by clear * - i hBl; omega)).deg - 2) ((C[i.val]'(by clear * - i hCl; omega)).deg - 2) +
            (if i.val < aB then 1 else 0) = ((B[i.val]'(by clear * - i hBl; omega)).deg - 2) + (if i.val < aC then 1 else 0) := fun i => by
          have hb := hBbd _ (List.getElem_mem (n := i.val) (by clear * - i hBl; omega))
          have hc := hCbd _ (List.getElem_mem (n := i.val) (by clear * - i hCl; omega))
          by_cases hiaC : i.val < aC
          · have hc2 := (hC2_iff i.val i.isLt).mp hiaC
            have hb2 := (hB2_iff i.val i.isLt).mp (by clear * - hiaC hCB2; omega)
            rw [if_pos (by clear * - hiaC hCB2; omega), if_pos hiaC, hb2, hc2]; omega
          · by_cases hiaB : i.val < aB
            · have hb2 := (hB2_iff i.val i.isLt).mp hiaB
              have hc_ne : (C[i.val]'(by clear * - i hCl; omega)).deg ≠ yc + 2 := fun h => hiaC ((hC2_iff i.val i.isLt).mpr h)
              have hci_gt : yc < (C[i.val]'(by clear * - i hCl; omega)).deg := by
                have hik : i.val < kB := (htake_eq B 2 hBpw i.val (by clear * - i hBl; omega)).mpr (by clear * - hb2 hyc3; omega)
                exact (htake_eq C yc hCpw i.val (by clear * - i hCl; omega)).mp (by clear * - hik hBkr; omega)
              rw [if_pos hiaB, if_neg hiaC]; clear * - hb2 hc hc_ne hci_gt hyc3; omega
            · have hb_ne : (B[i.val]'(by clear * - i hBl; omega)).deg ≠ yc + 2 := fun h => hiaB ((hB2_iff i.val i.isLt).mpr h)
              rw [if_neg hiaB, if_neg hiaC]
              by_cases hik : i.val < kB
              · have hci_gt := (htake_eq C yc hCpw i.val (by clear * - i hCl; omega)).mp (by clear * - hik hBkr; omega)
                clear * - hb hc hb_ne hci_gt; omega
              · have hbi_2 : (B[i.val]'(by clear * - i hBl; omega)).deg = 2 := by
                  have hng : ¬ (2 < (B[i.val]'(by clear * - i hBl; omega)).deg) := fun h => hik ((htake_eq B 2 hBpw i.val (by clear * - i hBl; omega)).mpr h)
                  clear * - hb hng; omega
                clear * - hbi_2; omega
        have hindN : ∀ t ≤ N, ∑ i : Fin N, (if i.val < t then (1 : ℕ) else 0) = t := fun t ht => by
          have hcard : (Finset.univ.filter (fun i : Fin N => i.val < t)).card = t := by
            have hbi : Finset.univ.filter (fun i : Fin N => i.val < t) =
                (Finset.range t).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this ht; omega⟩,
                  fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
                Subtype.exists, Finset.mem_range]
              exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨v, hv, he⟩ => by rw [← he]; exact hv⟩
            rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hcard]
        have hsum : ∑ i : Fin N, (min ((B[i.val]'(by clear * - i hBl; omega)).deg - 2) ((C[i.val]'(by clear * - i hCl; omega)).deg - 2) +
            (if i.val < aB then 1 else 0)) = ∑ i : Fin N, (((B[i.val]'(by clear * - i hBl; omega)).deg - 2) + (if i.val < aC then 1 else 0)) :=
          Finset.sum_congr rfl (fun i _ => hpt_eq i)
        simp only [Finset.sum_add_distrib] at hsum
        have haB_le : aB ≤ N := by have := List.length_filter_le (p := fun it : S5Item => decide (it.deg = yc + 2)) B; clear * - this hBl; omega
        have haC_le : aC ≤ N := by have := List.length_filter_le (p := fun it : S5Item => decide (it.deg = yc + 2)) C; clear * - this hCl; omega
        rw [hindN aB haB_le, hindN aC haC_le] at hsum
        have hD_s : ∑ i : Fin N, min ((B[i.val]'(by clear * - i hBl; omega)).deg - 2) ((C[i.val]'(by clear * - i hCl; omega)).deg - 2) = s5DcapAll B C + 1 := by
          rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBl, hCl]); intro i hi _; simp
        have hB_s : ∑ i : Fin N, ((B[i.val]'(by clear * - i hBl; omega)).deg - 2) = (B.map (fun it => it.deg - 2)).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBl]); intro i hi _; simp
        rw [hD_s, hB_s] at hsum; exact hsum
      have hbf_bd : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ yc + 2 := fun it hit => by
        refine ⟨(hbf_all it hit).1, ?_⟩
        rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩
        cases j with | zero => clear * - hbf0; omega | succ m =>
          have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hbf0; omega
      have hcf_bd : ∀ it ∈ cf, yc ≤ it.deg ∧ it.deg ≤ yc + 2 := fun it hit => by
        refine ⟨hcf_lb it hit, ?_⟩
        rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩
        cases j with | zero => clear * - hcf0; omega | succ m =>
          have := list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hcf0; omega
      have hcn_bd : ∀ it ∈ cn, yc ≤ it.deg ∧ it.deg ≤ yc + 2 := fun it hit => by
        have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
        · rw [hc0'_deg]; omega
        · exact hcf_bd it (Multiset.mem_coe.mp hcur)
      have hCB2_cur : (cf.filter (fun it => decide (it.deg = yc + 2))).length ≤ nb := by
        dsimp only [nb]; clear * - haCB; omega
      have hD_bf := hD_form bf cf M (by clear * - hM4; omega) hbfl hcfl hbpw hcpw hbf_bd hcf_bd hbf0 hcf0
        (by clear * - hkr; omega) hCB2_cur
      have hD_bn := hD_form bn cn (M - 1) (by clear * - hM4; omega) hbnl hcnl hbn_pw hcn_pw
        (fun it hit => hbf_bd it (hbn_sub it hit)) hcn_bd hbn0_eq hcn0_eq (by clear * - hkr_next; omega)
        (by rw [haC_eq, hnb_next]; dsimp only [nb] at haCB ⊢; clear * - haCB; omega)
      have hsb_diff : (bn.map (fun it => it.deg - 2)).sum + yc = (bf.map (fun it => it.deg - 2)).sum := by
        have h1 := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
        have h2 := list_sum_sub2_items bn (fun it hit => (hbn_all it hit).1)
        have hmul : yc ≤ (s + 1) * yc := Nat.le_mul_of_pos_left yc (Nat.succ_pos s)
        clear * - h1 h2 hs1 hs1' hbfl hbnl hjb_deg hmul hsr_ge hM4; omega
      clear * - hD_bf hD_bn hnb_next haC_eq hsb_diff hnbhi hyc3; omega
    have hbn_d2 : ∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1 := by
      intro z hz hz2
      rcases hbf_d2 z (hbn_sub z hz) hz2 with h0 | ⟨w, hw_er, hzw⟩
      · exact Or.inl h0
      · right
        have hms_bn : (bj ::ₘ (bn.erase z : Multiset S5Item)) = (bf.erase z : Multiset S5Item) := by
          have h1 : (z ::ₘ (bn.erase z : Multiset S5Item)) = (bn : Multiset S5Item) := by
            rw [← Multiset.coe_erase]; exact Multiset.cons_erase (Multiset.mem_coe.mpr hz)
          have h2 : (z ::ₘ (bf.erase z : Multiset S5Item)) = (bf : Multiset S5Item) := by
            rw [← Multiset.coe_erase]; exact Multiset.cons_erase (Multiset.mem_coe.mpr (hbn_sub z hz))
          have h3 : (z ::ₘ bj ::ₘ (bn.erase z : Multiset S5Item)) = (z ::ₘ (bf.erase z : Multiset S5Item)) := by
            rw [Multiset.cons_swap, h1, hbn_eq, h2]
          exact (Multiset.cons_inj_right z).mp h3
        have hwm : w ∈ (bj ::ₘ (bn.erase z : Multiset S5Item)) := by rw [hms_bn]; exact Multiset.mem_coe.mpr hw_er
        rcases Multiset.mem_cons.mp hwm with rfl | hwin
        · have hbn0_in : bn[0]'(by clear * - hM4 hbnl; omega) ∈ bn.erase z := by
            have hne : bn[0]'(by clear * - hM4 hbnl; omega) ≠ z := fun h => by
              have := congrArg S5Item.deg h; clear * - this hbn0_eq hz2 hyc3; omega
            exact Multiset.mem_coe.mp (by rw [← Multiset.coe_erase]; exact (Multiset.mem_erase_of_ne hne).mpr (Multiset.mem_coe.mpr (List.getElem_mem _)))
          refine ⟨bn[0]'(by clear * - hM4 hbnl; omega), hbn0_in, ?_⟩
          rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k, hk, hk_eq⟩
          have hmin := hjb_min k (by clear * - hk hbfl; omega) (by rw [hk_eq]; exact hbn0_eq)
          rw [hk_eq] at hmin; dsimp only [bj] at hzw; clear * - hzw hmin; omega
        · exact ⟨w, Multiset.mem_coe.mp hwin, hzw⟩
    have hcn_sh' : ∀ it ∈ cn, it.ops = [] ∨ (∀ op ∈ it.ops, s5OpDF op = 1) ∨
        ∃ op, it.ops = [op] ∧ 2 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1 := by
      intro it hit
      have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · exact Or.inr (Or.inr ⟨op, hc0'_ops, by clear * - hop_df; omega, by dsimp only [Dm1]; clear * - hop_df; omega⟩)
      · rcases hcf_sh it (Multiset.mem_coe.mp hcur) with h1 | h2 | ⟨op', hop', h2', hle'⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨op', hop', h2', le_trans hle' (le_max_left _ _)⟩)
    have hcn_ops' : ∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1 := by
      intro it hit q hq
      rcases hcn_sh' it hit with hnil | h1 | ⟨op', hop', h2', hle'⟩
      · rw [hnil] at hq; simp at hq
      · have := h1 q hq; clear * - this hDm1_2; omega
      · rw [hop'] at hq; rcases List.mem_singleton.mp hq with rfl; clear * - h2' hle'; omega
    have hDm1_bhi : ∀ it ∈ bn, it.deg = yc + 2 → Dm1 - 2 ≤ it.dF := by
      intro it hit hdeg
      have h1 := hDm_bhi it (hbn_sub it hit) hdeg
      rcases List.getElem_of_mem (hbn_sub it hit) with ⟨k, hk, hk_eq⟩
      have h2 := hjb_min k (by clear * - hk hbfl; omega) (by rw [hk_eq]; exact hdeg)
      rw [hk_eq] at h2; dsimp only [Dm1, bj]; clear * - h1 h2; omega
    have hub_b' : 3 + (sr - yc) + s5ItemsDF bn ≤ (M - 1) + b₁ := by
      have h1 := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
      have hmul : yc ≤ (s + 1) * yc := Nat.le_mul_of_pos_left yc (Nat.succ_pos s)
      dsimp only [s5ItemsDF] at hub_b ⊢; clear * - h1 hub_b hmul hsr_ge hyc3 hM4; omega
    have hDm1_ex : Dm1 = 2 ∨ Dm1 ≤ s5ItemsDF cn := by
      have hc0'_df : c0'.dF = 2 + bj.dF := by
        change s5OpDF op + s5OpsDF c0.ops = 2 + bj.dF
        rw [hop_df, show c0.ops = [] from hhc_nil]; simp [s5OpsDF]
      have hdfc : s5ItemsDF cn ≥ 2 + bj.dF := by
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hc0'_in)
        dsimp only [s5ItemsDF]; clear * - hle hc0'_df; omega
      have hdfc_ge : s5ItemsDF cf ≤ s5ItemsDF cn := by
        have h1 := congrArg (fun m => (m.map S5Item.dF).sum) hcn_eq
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        have hc0_dF0 : c0.dF = 0 := by dsimp only [c0, S5Item.dF]; rw [hhc_nil]; rfl
        dsimp only [s5ItemsDF]; clear * - h1 hcj_dF0 hc0_dF0 hc0'_df; omega
      by_cases h2 : Dm1 = 2
      · exact Or.inl h2
      · right; dsimp only [Dm1] at h2 ⊢
        rcases hDm_ex with hDm_e2 | hDm_le
        · clear * - h2 hDm_e2 hdfc; omega
        · clear * - hDm_le hdfc_ge hdfc; omega
    have hmul_s : (s + 1) * yc = s * yc + yc := Nat.succ_mul s yc
    rcases ih bn cn (by clear * - hM4; omega) hb1 hc1 hyc3 hDm1_2 hbnl hcnl hbnlex hcnlex hbn_all hcn_all
        hbn0_eq hcn0_eq (fun it hit => hbf_op1 it (hbn_sub it hit)) hcn_ops' hcn_sh'
        (fun it hit => by
          have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
          rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · rw [hc0'_deg]
          · exact hcf_lb it (Multiset.mem_coe.mp hcur))
        hbn_d2 hDm1_bhi
        (by rw [hnb_next]; clear * - hnbhi; omega)
        (by rw [haC_eq, hnb_next]; dsimp only [nb] at haCB ⊢; clear * - haCB; omega)
        (by rw [hnc_next]; clear * - hncl; omega)
        hkr_next (by clear * - hmul_s hsr_ge; omega)
        (by simpa [hjb_deg] using hs1') hs2'
        (by simpa [hjb_deg] using hsrc') (by simpa [hjb_deg] using hsrb')
        hub_b' hDm1_ex with
      ⟨bf', cf', sr', Dm', hbf'3, hcf'l, hlen', hsr'e, hDm'2, hbf'lex, hcf'lex, hbf'_all, hcf'_all,
       hbf'0, hcf'0, hbf'_op1, hcf'_ops, hcf'_sh, hcf'_lb, hbf'_d2, hnb'2, hDm'_bhi,
       hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hubbf, hDm'ex, hdcapf⟩
    exact ⟨bf', cf', sr', Dm', hbf'3, hcf'l, by clear * - hlen' hM4; omega,
      by clear * - hsr'e hmul_s hsr_ge; omega, hDm'2, hbf'lex, hcf'lex, hbf'_all, hcf'_all,
      hbf'0, hcf'0, hbf'_op1, hcf'_ops, hcf'_sh, hcf'_lb, hbf'_d2, hnb'2, hDm'_bhi,
      hs1f, hs2f, hwmf.trans hwm', hcmf.trans hcm',
      hdsf.trans (by simpa [hjb_deg] using hds'), hdff.trans hdf', hsrcf, hsrbf, hubbf, hDm'ex,
      by have hmul_d : (s + 1) * (yc - 1) = s * (yc - 1) + (yc - 1) := Nat.succ_mul s (yc - 1)
         clear * - hdcapf hdcap_step hmul_d hyc3; omega⟩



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


private lemma s5_F3A_both_dirty_ordered {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []))
    (h5_d2b : 5 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg →
      3 + sr + 2 * (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + b₁)
    (hbc_d2g : (∃ z ∈ bf, z.deg = 2 ∧ z.ops ≠ []) →
      ∀ w ∈ cf, w.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ w.deg + 1 ∨ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hb_tail_ne : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).ops ≠ [])
    (hc_tail_ne : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).ops ≠ [])
    (hxy : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg ≤ (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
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
  have hb_att_p := s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
  have hc_att_p := s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
  have hbf_op1 := hb_att_p.2.1; have hcf_op1 := hc_att_p.2.1
  have hub_b_df : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [← hb_att_p.2.2.2.2]; exact hub_b
  have hub_c_df : 3 + sr + s5ItemsDF cf ≤ M + c₁ := by rw [← hc_att_p.2.2.2.2]; exact hub_c
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  let yc := (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  have hxb2 : 2 ≤ xb := (hbf_all _ (List.getElem_mem _)).1
  have hyc2 : 2 ≤ yc := (hcf_all _ (List.getElem_mem _)).1
  have hb0_le : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ xb + yc := hbf_gap _ (List.getElem_mem _) hb_tail_ne
  have hc0_le : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ yc + xb := hcf_gap _ (List.getElem_mem _) hc_tail_ne
  by_cases hxb3 : 3 ≤ xb
  · exact (s5_both_dirty_contra_ge3 bf cf hM4 hbfl hcfl hbflex hcflex
      (fun it hit => (hbf_all it hit).1) (fun it hit => (hcf_all it hit).1)
      hbf_op1 hcf_op1 hb_tail_ne hc_tail_ne hxb3 hxy hb0_le (by clear * - hc0_le; omega)
      hs1 hs2 hub_b_df hub_c_df hover).elim
  · have hxb_eq2 : xb = 2 := by clear * - hxb2 hxb3; omega
    by_cases hyc3 : 3 ≤ yc
    swap
    · exfalso
      have hyc_eq2 : yc = 2 := by clear * - hyc2 hyc3; omega
      rcases hone2f with hb_c2 | hc_c2
      · exact hb_tail_ne (hb_c2 _ (List.getElem_mem _) hxb_eq2)
      · exact hc_tail_ne (hc_c2 _ (List.getElem_mem _) hyc_eq2)
    have hbc_g : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ yc + 1 ∨
        (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg :=
      hbc_d2g ⟨bf[M - 1]'(by clear * - hM4 hbfl; omega), List.getElem_mem _, hxb_eq2, hb_tail_ne⟩
        (cf[M - 1]'(by clear * - hM4 hcfl; omega)) (List.getElem_mem _) hc_tail_ne
    rcases s5_both_dirty_xb2_structure bf cf hM4 hbfl hcfl hbflex hcflex
        (fun it hit => (hbf_all it hit).1) (fun it hit => (hcf_all it hit).1)
        hbf_op1 hcf_op1 hb_tail_ne hc_tail_ne hxb_eq2 hyc3 (by clear * - hb0_le hxb_eq2; omega)
        (by clear * - hc0_le hxb_eq2; omega) hbc_g h5_d2b hs1 hs2 hub_c_df hover with
      ⟨hkr, hbf0_eq, hcf0_eq⟩
    change (bf.filter (fun it => decide (2 < it.deg))).length ≤ (cf.filter (fun it => decide (yc < it.deg))).length at hkr
    change (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg = yc + 2 at hbf0_eq
    change (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg = yc + 2 at hcf0_eq
    have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcf_lb : ∀ it ∈ cf, yc ≤ it.deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
    have hbf_ub : ∀ it ∈ bf, it.deg ≤ yc + 2 := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with | zero => clear * - hbf0_eq; omega | succ m =>
        have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) hi; clear * - this hbf0_eq; omega
    have hcf_ub : ∀ it ∈ cf, it.deg ≤ yc + 2 := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with | zero => clear * - hcf0_eq; omega | succ m =>
        have := list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (by omega) hi; clear * - this hcf0_eq; omega
    let k := (bf.filter (fun it => decide (2 < it.deg))).length
    let r := (cf.filter (fun it => decide (yc < it.deg))).length
    let aB := (bf.filter (fun it => decide (it.deg = yc + 2))).length
    let aC := (cf.filter (fun it => decide (it.deg = yc + 2))).length
    let need := sr - s5DcapAll bf cf
    have hneed1 : 1 ≤ need := by dsimp only [need]; clear * - hover; omega
    have haB_le_k : aB ≤ k := by
      have hlen : ∀ (L : List S5Item), (L.filter (fun it => decide (it.deg = yc + 2))).length ≤ (L.filter (fun it => decide (2 < it.deg))).length := by
        intro L; induction L with | nil => simp | cons a tl ihl =>
          by_cases h1 : a.deg = yc + 2
          · have h2 : 2 < a.deg := by clear * - h1 hyc3; omega
            rw [List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_pos (by simpa using h2)]
            simp only [List.length_cons]; omega
          · rw [List.filter_cons_of_neg (by simpa using h1)]
            by_cases h2 : 2 < a.deg
            · rw [List.filter_cons_of_pos (by simpa using h2)]; simp only [List.length_cons]; omega
            · rw [List.filter_cons_of_neg (by simpa using h2)]; exact ihl
      exact hlen bf
    have haC_pos : 1 ≤ aC := by
      have hmem : cf[0]'(by clear * - hM4 hcfl; omega) ∈ cf.filter (fun it => decide (it.deg = yc + 2)) :=
        List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hcf0_eq]⟩
      have hne : cf.filter (fun it => decide (it.deg = yc + 2)) ≠ [] := List.ne_nil_of_mem hmem
      exact List.length_pos_iff_ne_nil.mpr hne
    have htake_thr : ∀ (L : List S5Item) (thr : ℕ), List.Pairwise (fun a b => a.deg ≥ b.deg) L →
        ∀ i (hi : i < L.length), i < (L.filter (fun it => decide (thr < it.deg))).length ↔ thr < (L[i]'hi).deg := by
      intro L thr hLp
      have htk : L.filter (fun it => decide (thr < it.deg)) = L.take (L.filter (fun it => decide (thr < it.deg))).length := by
        clear * - hLp; induction L with
        | nil => simp
        | cons a tl ihl =>
          rcases List.pairwise_cons.mp hLp with ⟨ha, htl⟩
          by_cases h : thr < a.deg
          · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
            congr 1; exact ihl htl
          · have hn : tl.filter (fun it => decide (thr < it.deg)) = [] :=
              List.filter_eq_nil_iff.mpr (fun z hz => by have := ha z hz; simp; clear * - this h; omega)
            rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]
      intro i hi; constructor
      · intro hilt
        have hm : L[i]'hi ∈ L.take (L.filter (fun it => decide (thr < it.deg))).length :=
          List.mem_iff_getElem.mpr ⟨i, by simp; exact ⟨hilt, hi⟩, by simp⟩
        rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
      · intro hgt; by_contra hge
        have hsp : L = L.take (i + 1) ++ L.drop (i + 1) := (List.take_append_drop (i + 1) L).symm
        have hf : (L.take (i + 1)).filter (fun it => decide (thr < it.deg)) = L.take (i + 1) :=
          List.filter_eq_self.mpr (fun z hz => by
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            simp only [List.getElem_take, decide_eq_true_eq]
            by_cases hje : j = i; subst hje; exact hgt
            have := list_pairwise_ge_getElem hLp (i := j) (j := i) (by simp at hj; clear * - hj hje; omega) hi; clear * - this hgt; omega)
        have hle : (L.take (i + 1)).length ≤ (L.filter (fun it => decide (thr < it.deg))).length := by
          (conv_rhs => rw [hsp, List.filter_append, hf]); rw [List.length_append]; omega
        simp only [List.length_take, Nat.min_eq_left (show i + 1 ≤ L.length by clear * - hi; omega)] at hle
        clear * - hle hge; omega
    have haB_iff : ∀ i (hi : i < M), i < aB ↔ (bf[i]'(by clear * - hi hbfl; omega)).deg = yc + 2 := fun i hi => by
      have hf : bf.filter (fun it => decide (it.deg = yc + 2)) = bf.filter (fun it => decide (yc + 1 < it.deg)) :=
        List.filter_congr (fun z hz => by have := hbf_ub z hz; simp only [decide_eq_decide]; clear * - this; omega)
      dsimp only [aB]; rw [hf, htake_thr bf (yc + 1) hbpw i (by clear * - hi hbfl; omega)]
      have := hbf_ub _ (List.getElem_mem (n := i) (by clear * - hi hbfl; omega)); clear * - this; omega
    have haC_iff : ∀ i (hi : i < M), i < aC ↔ (cf[i]'(by clear * - hi hcfl; omega)).deg = yc + 2 := fun i hi => by
      have hf : cf.filter (fun it => decide (it.deg = yc + 2)) = cf.filter (fun it => decide (yc + 1 < it.deg)) :=
        List.filter_congr (fun z hz => by have := hcf_ub z hz; simp only [decide_eq_decide]; clear * - this; omega)
      dsimp only [aC]; rw [hf, htake_thr cf (yc + 1) hcpw i (by clear * - hi hcfl; omega)]
      have := hcf_ub _ (List.getElem_mem (n := i) (by clear * - hi hcfl; omega)); clear * - this; omega
    have hD_sum : ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) =
        s5DcapAll bf cf + 1 := by
      have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
      rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
    have hsb_sum : ∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) = 1 + sr + c₁ := by
      have h1 := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
      have h2 : ∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) = (bf.map (fun it => it.deg - 2)).sum := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
      rw [h2]; clear * - h1 hs1 hbfl; omega
    have haC_lt_aB : aC < aB := by
      by_contra hge
      have hle : ∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ≤
          ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) :=
        Finset.sum_le_sum (fun i _ => by
          have hb := hbf_ub _ (List.getElem_mem (n := i.val) (by clear * - i hbfl; omega))
          by_cases hiaB : i.val < aB
          · have hc2 := (haC_iff i.val i.isLt).mp (by clear * - hiaB hge; omega)
            clear * - hb hc2; omega
          · have hbne : (bf[i.val]'(by clear * - i hbfl; omega)).deg ≠ yc + 2 := fun h => hiaB ((haB_iff i.val i.isLt).mpr h)
            by_cases hik : i.val < k
            · have hci := (htake_thr cf yc hcpw i.val (by clear * - i hcfl; omega)).mp (by clear * - hik hkr; omega)
              clear * - hb hbne hci; omega
            · have hbi2 : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 := by
                have hng : ¬ (2 < (bf[i.val]'(by clear * - i hbfl; omega)).deg) := fun h => hik ((htake_thr bf 2 hbpw i.val (by clear * - i hbfl; omega)).mpr h)
                have := (hbf_all _ (List.getElem_mem (n := i.val) (by clear * - i hbfl; omega))).1
                clear * - this hng; omega
              clear * - hbi2; omega)
      rw [hsb_sum, hD_sum] at hle; clear * - hle hover; omega
    have hindM : ∀ t ≤ M, ∑ i : Fin M, (if i.val < t then (1 : ℕ) else 0) = t := fun t ht => by
      have hcard : (Finset.univ.filter (fun i : Fin M => i.val < t)).card = t := by
        have hbi : Finset.univ.filter (fun i : Fin M => i.val < t) =
            (Finset.range t).attach.map ⟨fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this ht; omega⟩,
              fun a b h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
            Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨v, hv, he⟩ => by rw [← he]; exact hv⟩
        rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hcard]
    have hkM : k ≤ M := by have := List.length_filter_le (p := fun it : S5Item => decide (2 < it.deg)) bf; clear * - this hbfl; omega
    have hrM : r ≤ M := by have := List.length_filter_le (p := fun it : S5Item => decide (yc < it.deg)) cf; clear * - this hcfl; omega
    have haB_M : aB ≤ M := le_trans haB_le_k hkM
    have haC_M : aC ≤ M := by clear * - haC_lt_aB haB_M; omega
    have hD_eq_sb : (s5DcapAll bf cf + 1) + aB = (1 + sr + c₁) + aC := by
      have hpt : ∀ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) +
          (if i.val < aB then 1 else 0) = ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) + (if i.val < aC then 1 else 0) := fun i => by
        have hb := hbf_ub _ (List.getElem_mem (n := i.val) (by clear * - i hbfl; omega))
        have hc := hcf_ub _ (List.getElem_mem (n := i.val) (by clear * - i hcfl; omega))
        by_cases hiaC : i.val < aC
        · have hc2 := (haC_iff i.val i.isLt).mp hiaC
          have hb2 := (haB_iff i.val i.isLt).mp (by clear * - hiaC haC_lt_aB; omega)
          rw [if_pos (by clear * - hiaC haC_lt_aB; omega), if_pos hiaC, hb2, hc2]; omega
        · by_cases hiaB : i.val < aB
          · have hb2 := (haB_iff i.val i.isLt).mp hiaB
            have hcne : (cf[i.val]'(by clear * - i hcfl; omega)).deg ≠ yc + 2 := fun h => hiaC ((haC_iff i.val i.isLt).mpr h)
            have hci := (htake_thr cf yc hcpw i.val (by clear * - i hcfl; omega)).mp (by clear * - hiaB haB_le_k hkr; omega)
            rw [if_pos hiaB, if_neg hiaC]; clear * - hb2 hc hcne hci hyc3; omega
          · have hbne : (bf[i.val]'(by clear * - i hbfl; omega)).deg ≠ yc + 2 := fun h => hiaB ((haB_iff i.val i.isLt).mpr h)
            rw [if_neg hiaB, if_neg hiaC]
            by_cases hik : i.val < k
            · have hci := (htake_thr cf yc hcpw i.val (by clear * - i hcfl; omega)).mp (by clear * - hik hkr; omega)
              clear * - hb hbne hci; omega
            · have hbi2 : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 := by
                have hng : ¬ (2 < (bf[i.val]'(by clear * - i hbfl; omega)).deg) := fun h => hik ((htake_thr bf 2 hbpw i.val (by clear * - i hbfl; omega)).mpr h)
                have := (hbf_all _ (List.getElem_mem (n := i.val) (by clear * - i hbfl; omega))).1
                clear * - this hng; omega
              clear * - hbi2; omega
      have hs := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hpt i)
      simp only [Finset.sum_add_distrib, hindM aB haB_M, hindM aC haC_M, hD_sum, hsb_sum] at hs
      exact hs
    have haB_eq : aB = aC + need + c₁ := by dsimp only [need]; clear * - hD_eq_sb hover haC_lt_aB; omega
    have hD_lb1 : yc * aC + (yc - 1) * (aB - aC) ≤ s5DcapAll bf cf + 1 := by
      have hpt : ∀ i : Fin M, (if i.val < aC then yc else if i.val < aB then yc - 1 else 0) ≤
          min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := fun i => by
        by_cases hiaC : i.val < aC
        · rw [if_pos hiaC]
          have hc2 := (haC_iff i.val i.isLt).mp hiaC
          have hb2 := (haB_iff i.val i.isLt).mp (by clear * - hiaC haC_lt_aB; omega)
          clear * - hb2 hc2; omega
        · rw [if_neg hiaC]; by_cases hiaB : i.val < aB
          · rw [if_pos hiaB]
            have hb2 := (haB_iff i.val i.isLt).mp hiaB
            have hci := (htake_thr cf yc hcpw i.val (by clear * - i hcfl; omega)).mp (by clear * - hiaB haB_le_k hkr; omega)
            clear * - hb2 hci; omega
          · rw [if_neg hiaB]; omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      rw [hD_sum] at hs
      have hsplit : ∑ i : Fin M, (if i.val < aC then yc else if i.val < aB then yc - 1 else 0) =
          (yc - 1) * (∑ i : Fin M, (if i.val < aB then (1 : ℕ) else 0)) + ∑ i : Fin M, (if i.val < aC then (1 : ℕ) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by
          by_cases h1 : i.val < aC
          · rw [if_pos h1, if_pos (by clear * - h1 haC_lt_aB; omega), if_pos h1]; clear * - hyc3; omega
          · rw [if_neg h1, if_neg h1]; by_cases h2 : i.val < aB <;> simp [h2])
      rw [hsplit, hindM aB haB_M, hindM aC haC_M] at hs
      have hmul : yc * aC + (yc - 1) * (aB - aC) = (yc - 1) * aB + aC := by
        have hsub : aB = aC + (aB - aC) := by clear * - haC_lt_aB; omega
        have h1 : (yc - 1) * aB = (yc - 1) * aC + (yc - 1) * (aB - aC) := by conv_lhs => rw [hsub, Nat.mul_add]
        have h2 : (yc - 1) * aC + aC = yc * aC := by
          have : yc = (yc - 1) + 1 := by clear * - hyc3; omega
          conv_rhs => rw [this, Nat.add_mul, one_mul]
        clear * - h1 h2; omega
      rw [hmul]; exact hs
    have hD_lb2 : k + aB + aC ≤ s5DcapAll bf cf + 1 := by
      have hpt : ∀ i : Fin M, (if i.val < aC then (1 : ℕ) else 0) + (if i.val < aB then (1 : ℕ) else 0) + (if i.val < k then (1 : ℕ) else 0) ≤
          min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := fun i => by
        by_cases hiaC : i.val < aC
        · rw [if_pos hiaC, if_pos (by clear * - hiaC haC_lt_aB; omega), if_pos (by clear * - hiaC haC_lt_aB haB_le_k; omega)]
          have hc2 := (haC_iff i.val i.isLt).mp hiaC; have hb2 := (haB_iff i.val i.isLt).mp (by clear * - hiaC haC_lt_aB; omega)
          clear * - hb2 hc2 hyc3; omega
        · rw [if_neg hiaC]; by_cases hiaB : i.val < aB
          · rw [if_pos hiaB, if_pos (by clear * - hiaB haB_le_k; omega)]
            have hb2 := (haB_iff i.val i.isLt).mp hiaB
            have hci := (htake_thr cf yc hcpw i.val (by clear * - i hcfl; omega)).mp (by clear * - hiaB haB_le_k hkr; omega)
            clear * - hb2 hci hyc3; omega
          · rw [if_neg hiaB]; by_cases hik : i.val < k
            · rw [if_pos hik]
              have hbi := (htake_thr bf 2 hbpw i.val (by clear * - i hbfl; omega)).mp hik
              have hci := (htake_thr cf yc hcpw i.val (by clear * - i hcfl; omega)).mp (by clear * - hik hkr; omega)
              clear * - hbi hci hyc3; omega
            · rw [if_neg hik]; omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      simp only [Finset.sum_add_distrib, hindM aC haC_M, hindM aB haB_M, hindM k hkM, hD_sum] at hs
      clear * - hs; omega
    have hdfc_split : (M - r) + (cf.filter (fun it => decide (yc < it.deg ∧ it.ops ≠ []))).length ≤ s5ItemsDF cf := by
      rcases s5_tail_dirty_count cf (by clear * - hM4; omega) hcfl hcflex hcf_op1 hc_tail_ne with ⟨_, _, hr_eq, _, _⟩
      have hsp : cf = cf.take r ++ cf.drop r := (List.take_append_drop r cf).symm
      have hdrop_lb : M - r ≤ ((cf.drop r).map S5Item.dF).sum := by
        have h1 := list_length_mul_le_sum (L := (cf.drop r).map S5Item.dF) (a := 1) (fun x hx => by
          rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
          rcases List.mem_iff_getElem.mp hit with ⟨j, hj, rfl⟩
          simp only [List.getElem_drop]
          exact (hr_eq (r + j) (by simp [hcfl] at hj; clear * - hj hrM; omega) (by dsimp only [r, yc]; omega)).2.2)
        simp only [List.length_map, List.length_drop, hcfl, mul_one] at h1; exact h1
      have htake_eq : cf.filter (fun it => decide (yc < it.deg ∧ it.ops ≠ [])) =
          (cf.take r).filter (fun it => decide (it.ops ≠ [])) := by
        have hflt_drop : (cf.drop r).filter (fun it => decide (yc < it.deg ∧ it.ops ≠ [])) = [] :=
          List.filter_eq_nil_iff.mpr (fun z hz => by
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            simp only [List.getElem_drop, decide_eq_true_eq, not_and]
            have := (hr_eq (r + j) (by simp [hcfl] at hj; clear * - hj hrM; omega) (by dsimp only [r, yc]; omega)).1
            dsimp only [yc] at this ⊢; intro hgt; clear * - this hgt; omega)
        have hflt_take : (cf.take r).filter (fun it => decide (yc < it.deg ∧ it.ops ≠ [])) =
            (cf.take r).filter (fun it => decide (it.ops ≠ [])) :=
          List.filter_congr (fun z hz => by
            rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
            simp only [List.getElem_take, decide_eq_decide]
            have hgt := (htake_thr cf yc hcpw j (by simp [hcfl] at hj; clear * - hj hrM hcfl; omega)).mp (by simp [hcfl] at hj; clear * - hj hrM; omega)
            exact ⟨fun h => h.2, fun h => ⟨hgt, h⟩⟩)
        conv_lhs => rw [hsp, List.filter_append, hflt_drop, List.append_nil, hflt_take]
      have htake_lb : ((cf.take r).filter (fun it => decide (it.ops ≠ []))).length ≤ ((cf.take r).map S5Item.dF).sum := by
        have haux : ∀ (L : List S5Item), (∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1) →
            (L.filter (fun it => decide (it.ops ≠ []))).length ≤ (L.map S5Item.dF).sum := by
          intro L; induction L with | nil => intro _; simp | cons a tl ihl =>
            intro h1; have hr' := ihl (fun z hz => h1 z (by simp [hz]))
            simp only [List.map_cons, List.sum_cons]
            by_cases hne : a.ops ≠ []
            · rw [List.filter_cons_of_pos (by simpa using hne), List.length_cons]
              cases h : a.ops with | nil => exact (hne h).elim | cons op rest =>
              have ho := h1 a (by simp) op (by simp [h])
              have hadf : 1 ≤ a.dF := by simp [S5Item.dF, h, s5OpsDF, ho]
              clear * - hr' hadf; omega
            · rw [List.filter_cons_of_neg (by simpa using hne)]; clear * - hr'; omega
        exact haux (cf.take r) (fun it hit => hcf_op1 it (List.mem_of_mem_take hit))
      rw [htake_eq]; dsimp only [s5ItemsDF]; conv_rhs => rw [hsp, List.map_append, List.sum_append]
      clear * - hdrop_lb htake_lb; omega
    have hcl_lb : r ≤ aC + (cf.filter (fun it => decide (yc < it.deg ∧ it.ops ≠ []))).length +
        (cf.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length := by
      have haux : ∀ (L : List S5Item), (∀ it ∈ L, it.deg ≤ yc + 2) →
          (L.filter (fun it => decide (yc < it.deg))).length ≤
          (L.filter (fun it => decide (it.deg = yc + 2))).length +
          (L.filter (fun it => decide (yc < it.deg ∧ it.ops ≠ []))).length +
          (L.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length := by
        intro L; induction L with | nil => intro _; simp | cons a tl ihl =>
          intro hub; have htl := ihl (fun z hz => hub z (by simp [hz]))
          have ha := hub a (by simp)
          by_cases hgt : yc < a.deg
          · rw [List.filter_cons_of_pos (by simpa using hgt), List.length_cons]
            by_cases h2 : a.deg = yc + 2
            · rw [List.filter_cons_of_pos (by simpa using h2), List.length_cons]
              have hle1 : (tl.filter (fun it => decide (yc < it.deg ∧ it.ops ≠ []))).length ≤
                  ((a :: tl).filter (fun it => decide (yc < it.deg ∧ it.ops ≠ []))).length := by
                by_cases hne : a.ops ≠ []
                · rw [List.filter_cons_of_pos (by simpa using ⟨hgt, hne⟩), List.length_cons]; omega
                · rw [List.filter_cons_of_neg (by simpa using fun _ => hne)]
              have hle2 : (tl.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length ≤
                  ((a :: tl).filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length := by
                rw [List.filter_cons_of_neg (by simp; clear * - h2; omega)]
              clear * - htl hle1 hle2; omega
            · have h1 : a.deg = yc + 1 := by clear * - ha hgt h2; omega
              rw [List.filter_cons_of_neg (by simpa using h2)]
              by_cases hnil : a.ops = []
              · rw [List.filter_cons_of_neg (by simp [hnil]),
                  List.filter_cons_of_pos (by simp [h1, hnil]), List.length_cons]
                clear * - htl; omega
              · rw [List.filter_cons_of_pos (by simp [hgt, hnil]), List.length_cons,
                  List.filter_cons_of_neg (by simp [hnil])]
                clear * - htl; omega
          · rw [List.filter_cons_of_neg (by simpa using hgt),
              List.filter_cons_of_neg (by simp; clear * - hgt; omega),
              List.filter_cons_of_neg (by simp [hgt]),
              List.filter_cons_of_neg (by simp; clear * - hgt; omega)]
            exact htl
      exact haux cf hcf_ub
    have hD_2 : 3 * aC + 2 * need + 2 * c₁ ≤ s5DcapAll bf cf + 1 := by
      have h1 : 3 * aC ≤ yc * aC := Nat.mul_le_mul_right aC hyc3
      have h2 : 2 * (need + c₁) ≤ (yc - 1) * (aB - aC) := by
        rw [show aB - aC = need + c₁ by clear * - haB_eq; omega]
        exact Nat.mul_le_mul_right _ (by clear * - hyc3; omega)
      clear * - hD_lb1 h1 h2; omega
    have hcl_ge : 2 * need + 2 ≤ (cf.filter (fun it => decide (it.deg = yc + 1 ∧ it.ops = []))).length := by
      have hsr_eq : sr = s5DcapAll bf cf + need := by dsimp only [need]; clear * - hover; omega
      clear * - hub_c_df hdfc_split hcl_lb hD_2 haC_pos hsr_eq hrM hc1; omega
    have hkr_ge : k + need ≤ r := by
      have hsr_eq : sr = s5DcapAll bf cf + need := by dsimp only [need]; clear * - hover; omega
      clear * - hub_c_df hdfc_split hD_lb2 haB_eq haC_pos hsr_eq hrM hc1; omega
    have hsr_mul : need * yc ≤ sr := by
      have hsr_eq : sr = s5DcapAll bf cf + need := by dsimp only [need]; clear * - hover; omega
      have h1 : (yc - 1) * (aB - aC) + yc * aC = (yc - 1) * need + (yc - 1) * c₁ + yc * aC := by
        rw [show aB - aC = need + c₁ by clear * - haB_eq; omega, Nat.mul_add]
      have h2 : (yc - 1) * need + need = need * yc := by
        have : yc = (yc - 1) + 1 := by clear * - hyc3; omega
        rw [mul_comm need yc]; conv_rhs => rw [this, Nat.add_mul, one_mul]
      have h3 : 1 ≤ yc * aC := by have := Nat.mul_le_mul hyc3 haC_pos; clear * - this; omega
      clear * - hD_lb1 h1 h2 h3 hsr_eq; omega
    rcases s5_both_dirty_kr_loop need bf cf (by clear * - hM4; omega) hb1 hc1 hyc3 le_rfl hbfl hcfl
        hbflex hcflex hbf_all hcf_all hbf0_eq hcf0_eq hbf_op1
        (fun it hit op hop => by have := hcf_op1 it hit op hop; clear * - this; omega)
        (fun it hit => Or.inr (Or.inl (hcf_op1 it hit))) hcf_lb hbf_d2 (fun _ _ _ => by omega)
        (by clear * - haB_eq haC_pos hc1; omega) (by clear * - haB_eq hc1; omega)
        hcl_ge hkr_ge hsr_mul hs1 hs2 hsrc hsrb hub_b_df (Or.inl rfl) with
      ⟨bf', cf', sr', Dm', hbf'3, hcf'l, hlen', hsr'e, hDm'2, hbf'lex, hcf'lex, hbf'_all, hcf'_all,
       hbf'0, hcf'0, hbf'_op1, hcf'_ops, hcf'_sh, hcf'_lb, hbf'_d2, hnb'2, hDm'_bhi,
       hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hubbf, hDm'ex, hdcapf⟩
    have hsr'_le : sr' ≤ s5DcapAll bf' cf' := by
      have hmul : need * yc = need * (yc - 1) + need := by
        have : yc = (yc - 1) + 1 := by clear * - hyc3; omega
        conv_lhs => rw [this, Nat.mul_add, mul_one]
      dsimp only [need] at hsr'e hdcapf hmul ⊢; clear * - hsr'e hdcapf hmul hover; omega
    have hsum_f' : p + q + t = (2 * bf'.length + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by
      clear * - hsum_f hdff; omega
    have hd' : d = p + q + t + sr' + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hd hdsf; omega
    have hna3' : ¬ ((∀ it ∈ bf', it.deg = 3) ∧ (∀ it ∈ cf', it.deg = 3) ∧ sr' = bf'.length - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨hb3, _, _, _, _⟩; have := hb3 _ (List.getElem_mem (n := 0) (by clear * - hbf'3; omega)); clear * - this hbf'0 hyc3; omega
    by_cases hDm2_eq : Dm' = 2
    · have h2D_b2 : ∀ i (hi : i < bf'.length), (bf'[i]'hi).deg = 2 → 2 * (bf'[i]'hi).dF ≤ s5ItemsDF bf' + 2 := fun i hi hd2 => by
        rcases hbf'_d2 _ (List.getElem_mem _) hd2 with h0 | ⟨w, hw_er, hzw⟩
        · clear * - h0; omega
        · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf') (n := i) hi))
          have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
          rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
          have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
          dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
      rcases s5_F3A_terminal_Dm2 hbf'3 hp2 hpq hq3 hqt hb1 hc1 bf' cf' rfl hcf'l hbf'lex hcf'lex
          hbf'_all (by clear * - hbf'0 hyc3; omega) hcf'_all (by clear * - hcf'0 hyc3; omega)
          (fun it hit op hop => by have := hbf'_op1 it hit op hop; clear * - this; omega)
          (fun it hit op hop => by have := (hcf'_ops it hit op hop).2; clear * - this hDm2_eq; omega)
          hs1f hs2f hsum_f' hsrcf hsrbf
          (Or.inl ⟨h2D_b2, fun it hit h2 => by exfalso; have := hcf'_lb it hit; clear * - this h2 hyc3; omega⟩)
          (fun _ ⟨h3, _⟩ => by clear * - h3 hbf'0 hyc3; omega) hna3' (Or.inl hsr'_le) hd' with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩
    · have hDm3 : 3 ≤ Dm' := by clear * - hDm'2 hDm2_eq; omega
      have hbf'_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf' := hbf'lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
      have hbf'1_deg : (bf'[1]'(by clear * - hbf'3; omega)).deg = yc + 2 := by
        have htk : bf'.filter (fun it => decide (it.deg = yc + 2)) = bf'.take (bf'.filter (fun it => decide (it.deg = yc + 2))).length := by
          have haux : ∀ (K : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) K → (∀ z ∈ K, z.deg ≤ yc + 2) →
              K.filter (fun it => decide (it.deg = yc + 2)) = K.take (K.filter (fun it => decide (it.deg = yc + 2))).length := by
            intro K; induction K with | nil => intro _ _; simp | cons a tl ihk =>
              intro hp hub; rcases List.pairwise_cons.mp hp with ⟨ha, htl⟩
              by_cases h : a.deg = yc + 2
              · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
                congr 1; exact ihk htl (fun z hz => hub z (by simp [hz]))
              · have hn : tl.filter (fun it => decide (it.deg = yc + 2)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun z hz => by have h1 := ha z hz; have h2 := hub a (by simp); simp; clear * - h1 h2 h; omega)
                rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]
          exact haux bf' hbf'_pw (fun z hz => by
            rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
            cases j with | zero => clear * - hbf'0; omega | succ m =>
              have := list_pairwise_ge_getElem hbf'_pw (i := 0) (j := m + 1) (by omega) hj; clear * - this hbf'0; omega)
        have hm : bf'[1]'(by clear * - hbf'3; omega) ∈ bf'.take (bf'.filter (fun it => decide (it.deg = yc + 2))).length :=
          List.mem_iff_getElem.mpr ⟨1, by simp; exact ⟨by clear * - hnb'2; omega, by clear * - hbf'3; omega⟩, by simp⟩
        rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
      have hCap0' : 2 * (Dm' - 1) ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' ∧
          ∀ it_b ∈ bf', ∀ it_c ∈ cf', Dm' + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' := by
        have h0 := hDm'_bhi _ (List.getElem_mem (n := 0) (by clear * - hbf'3; omega)) hbf'0
        have h1 := hDm'_bhi _ (List.getElem_mem (n := 1) (by clear * - hbf'3; omega)) hbf'1_deg
        have h01 : (bf'[0]'(by clear * - hbf'3; omega)).dF + (bf'[1]'(by clear * - hbf'3; omega)).dF ≤ s5ItemsDF bf' := by
          have hof : s5ItemsDF bf' = ∑ i : Fin bf'.length, (bf'[i.val]'i.isLt).dF := by
            dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
          rw [hof]
          have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin bf'.length => (bf'[i.val]'i.isLt).dF)
            (Finset.subset_univ ({⟨0, by clear * - hbf'3; omega⟩, ⟨1, by clear * - hbf'3; omega⟩} : Finset (Fin bf'.length)))
          rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle; exact hle
        refine ⟨by clear * - h0 h1 h01 hb1 hc1 hDm3; omega, fun it_b hit_b it_c hit_c => ?_⟩
        rcases List.getElem_of_mem hit_b with ⟨ib, hib, rfl⟩
        have hsum_b : (bf'[ib]'hib).dF + (Dm' - 2) ≤ s5ItemsDF bf' := by
          have hof : s5ItemsDF bf' = ∑ i : Fin bf'.length, (bf'[i.val]'i.isLt).dF := by
            dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
          rw [hof]
          by_cases hib0 : ib = 0
          · subst hib0; rw [← hof]; clear * - h01 h1; omega
          · have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin bf'.length => (bf'[i.val]'i.isLt).dF)
              (Finset.subset_univ ({⟨0, by clear * - hbf'3; omega⟩, ⟨ib, hib⟩} : Finset (Fin bf'.length)))
            rw [Finset.sum_pair (by intro h; have hv : (0 : ℕ) = ib := congrArg Fin.val h; exact hib0 hv.symm)] at hle
            dsimp only at hle; clear * - hle h0; omega
        have hcu : it_c.u1 ≤ s5ItemsU1 cf' := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.u1) hit_c)
        clear * - hsum_b hcu hb1 hc1 hDm3; omega
      have hcf'_dom : ∀ it ∈ cf', (∃ w ∈ cf', 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm') ∨
          (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm' ≤ s5ItemsDF cf' + 1) := fun it hit => by
        rcases hcf'_sh it hit with hnil | h1 | ⟨op, hop, _, hle⟩
        · exact Or.inl ⟨cf'[0]'(by clear * - hbf'3 hcf'l; omega), List.getElem_mem _, by clear * - hcf'0 hyc3; omega, by simp [S5Item.dF, hnil, s5OpsDF]⟩
        · exact Or.inl ⟨it, hit, by have := hcf'_lb it hit; clear * - this hyc3; omega, by omega⟩
        · exact Or.inl ⟨cf'[0]'(by clear * - hbf'3 hcf'l; omega), List.getElem_mem _, by clear * - hcf'0 hyc3; omega, by simp [S5Item.dF, hop, s5OpsDF]; clear * - hle; omega⟩
      rcases s5_F3A_terminal_Dmge3_on_c (d := d) hbf'3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf' cf' rfl hcf'l hbf'lex hcf'lex
          hbf'_all hcf'_all (by clear * - hbf'0 hyc3; omega) (by clear * - hcf'0 hyc3; omega)
          hbf'_op1 hcf'_ops hbf'_d2
          (fun it hit _ _ => by have h1 := (hbf'_all it hit).1; have h2 := hcf'_lb _ (List.getElem_mem (n := bf'.length - 1) (by clear * - hbf'3 hcf'l; omega)); clear * - hbf'0 h1 h2; omega)
          (fun it hit _ _ => by have h1 := hcf'_lb it hit; have h2 := (hbf'_all _ (List.getElem_mem (n := bf'.length - 1) (by clear * - hbf'3; omega))).1; clear * - hcf'0 h1 h2; omega)
          (Or.inl (hDm'_bhi _ (List.getElem_mem (n := 0) (by clear * - hbf'3; omega)) hbf'0))
          hCap0'
          (by have h0 := hDm'_bhi _ (List.getElem_mem (n := 0) (by clear * - hbf'3; omega)) hbf'0
              have h1 := hDm'_bhi _ (List.getElem_mem (n := 1) (by clear * - hbf'3; omega)) hbf'1_deg
              have h01 : (bf'[0]'(by clear * - hbf'3; omega)).dF + (bf'[1]'(by clear * - hbf'3; omega)).dF ≤ s5ItemsDF bf' := by
                have hof : s5ItemsDF bf' = ∑ i : Fin bf'.length, (bf'[i.val]'i.isLt).dF := by
                  dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp
                rw [hof]
                have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin bf'.length => (bf'[i.val]'i.isLt).dF)
                  (Finset.subset_univ ({⟨0, by clear * - hbf'3; omega⟩, ⟨1, by clear * - hbf'3; omega⟩} : Finset (Fin bf'.length)))
                rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle; exact hle
              have hD := hDm'ex.resolve_left hDm2_eq; clear * - h0 h1 h01 hD hb1 hc1 hDm3; omega)
          (hDm'ex.resolve_left hDm2_eq) hcf'_dom
          (fun z hz hz2 => by exfalso; have := hcf'_lb z hz; clear * - this hz2 hyc3; omega)
          hs1f hs2f hsum_f' hsrcf hsrbf hubbf hna3' (Or.inl hsr'_le) hd' with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩


private lemma s5_F3A_both_dirty_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1)
    (hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []))
    (h5_d2b : 5 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg →
      3 + sr + 2 * (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + b₁)
    (h5_d2c : 5 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg →
      3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)
    (hbc_d2g : (∃ z ∈ bf, z.deg = 2 ∧ z.ops ≠ []) →
      ∀ w ∈ cf, w.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ w.deg + 1 ∨ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hcb_d2g : (∃ z ∈ cf, z.deg = 2 ∧ z.ops ≠ []) →
      ∀ w ∈ bf, w.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ w.deg + 1 ∨ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hb_tail_ne : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).ops ≠ [])
    (hc_tail_ne : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).ops ≠ [])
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
  by_cases hxy : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  · exact s5_F3A_both_dirty_ordered hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_att hcf_att hbf_gap hcf_gap hbf_d2 hone2f
      h5_d2b hbc_d2g hs1 hs2 hsum_f hsrc hsrb hub_b hub_c hb_tail_ne hc_tail_ne hxy hover hd
  · have hb_sym := (s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))).1
    have hc_sym := (s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))).1
    rcases s5ItemsFlip_agg bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, _, _, _, _⟩
    rcases s5ItemsFlip_agg cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, _, _, _⟩
    apply s5_F3A_flip_sol bf cf hb_sym hc_sym
    have hcf_fl_att : ∀ it ∈ cf.map s5ItemFlip, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
      rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
      rcases (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩
      rcases hcf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩
    have hbf_fl_att : ∀ it ∈ bf.map s5ItemFlip, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
      rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
      rcases (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩
      rcases hbf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩
    have hdcap_fl : s5DcapAll (cf.map s5ItemFlip) (bf.map s5ItemFlip) = s5DcapAll bf cf := by
      have h1 := s5DcapAll_add_one_eq (M := M) (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by clear * - hM4; omega)
        (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl]) (by simp [s5ItemFlip]; exact hcf0) (by simp [s5ItemFlip]; exact hbf0)
      have h2 := s5DcapAll_add_one_eq (M := M) cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
      have h3 := s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
      have hmb : (bf.map s5ItemFlip).map (fun it => it.deg - 2) = bf.map (fun it => it.deg - 2) := by
        simp [List.map_map, Function.comp, s5ItemFlip]
      have hmc : (cf.map s5ItemFlip).map (fun it => it.deg - 2) = cf.map (fun it => it.deg - 2) := by
        simp [List.map_map, Function.comp, s5ItemFlip]
      rw [hmb, hmc] at h1; clear * - h1 h2 h3; omega
    exact s5_F3A_both_dirty_ordered hM4 hp2 hpq hq3 hqt hc1 hb1
      (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
      (s5_flip_lex_pw cf hcflex hc_sym) (s5_flip_lex_pw bf hbflex hb_sym)
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hcf_all a ha))
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hbf_all a ha))
      (by simp [s5ItemFlip]; exact hcf0) (by simp [s5ItemFlip]; exact hbf0)
      hcf_fl_att hbf_fl_att
      (fun it hit hne => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hpa := s5ItemFlip_props a (hc_sym a ha)
        simp only [List.getElem_map, s5ItemFlip]
        exact hcf_gap a ha (by intro h; exact hne (hpa.2.2.2.2.2.2.2.2.1.mpr h)))
      (fun it hit hne => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hpa := s5ItemFlip_props a (hb_sym a ha)
        simp only [List.getElem_map, s5ItemFlip]
        exact hbf_gap a ha (by intro h; exact hne (hpa.2.2.2.2.2.2.2.2.1.mpr h)))
      (s5_flip_d2_inv cf hc_sym hcf_d2)
      (by
        rcases hone2f with hb_c2 | hc_c2
        · right; intro z hz hz2; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hb_c2 a ha hz2)
        · left; intro z hz hz2; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hc_c2 a ha hz2))
      (fun h5 => by rw [s5_flip_filter_d2_len cf hc_sym]; exact h5_d2c (by simpa [s5ItemFlip] using h5))
      (fun ⟨z, hz, hz2, hzne⟩ w hw hwne => by
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
        have hpa := s5ItemFlip_props a (hc_sym a ha); have hpu := s5ItemFlip_props u (hb_sym u hu)
        simpa [s5ItemFlip] using hcb_d2g ⟨a, ha, hz2, fun h => hzne (hpa.2.2.2.2.2.2.2.2.1.mpr h)⟩ u hu (fun h => hwne (hpu.2.2.2.2.2.2.2.2.1.mpr h)))
      (by rw [hfl_cdg]; clear * - hs1 hs2; omega)
      (by rw [hfl_cdg, hfl_bdg]; clear * - hs2; omega)
      (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f; omega)
      hsrb hsrc (by rw [hfl_cu1]; exact hub_c) (by rw [hfl_bu1]; exact hub_b)
      (by simp only [List.getElem_map]; intro h; exact hc_tail_ne ((s5ItemFlip_props _ (hc_sym _ (List.getElem_mem _))).2.2.2.2.2.2.2.2.1.mp h))
      (by simp only [List.getElem_map]; intro h; exact hb_tail_ne ((s5ItemFlip_props _ (hb_sym _ (List.getElem_mem _))).2.2.2.2.2.2.2.2.1.mp h))
      (by simp only [List.getElem_map, s5ItemFlip]; clear * - hxy; omega)
      (by rw [hdcap_fl]; exact hover)
      (by rw [hfl_cds, hfl_bds]; clear * - hd; omega)


/-! ###### Part 5g.4b: `F3-A` `E1` (`sr < xb + yc - 2`, Clean Tails) Finisher -/


private lemma s5_F3A_E1_b1_eq2_close {d M p q t b1' c1' : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1' : 1 ≤ b1') (hc1' : 1 ≤ c1')
    (B C : List S5Item) (hBl : B.length = M) (hCl : C.length = M)
    (hBlex : List.Pairwise s5LexItems B) (hClex : List.Pairwise s5LexItems C)
    (hBall : ∀ it ∈ B, it.valid true) (hCall : ∀ it ∈ C, it.valid false)
    (_hB0 : 3 ≤ (B[0]'(s5g_lt0_ge4 hBl hM4)).deg)
    (hC0 : 3 ≤ (C[0]'(s5g_lt0_ge4 hCl hM4)).deg)
    (hB_sym : ∀ it ∈ B, s5OpsSym it.ops)
    (hB_ops : ∀ it ∈ B, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2)
    (hCatt : ∀ it ∈ C, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hB2_clean : ∀ z ∈ B, z.deg = 2 → z.ops = [])
    (hCd2 : ∀ z ∈ C, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ C.erase z, z.dF ≤ w.dF + 1)
    (hBs1 : (B.map S5Item.deg).sum = (2 * M + 1) + 1 + c1')
    (hBs2 : (B.map S5Item.deg).sum + b1' = (C.map S5Item.deg).sum + c1')
    (hBsf : p + q + t = (2 * M + 1) + s5ItemsDF B + s5ItemsDF C + b1' + c1')
    (hBsrc : 1 + 3 ≤ M + c1') (hBsrb : 1 + 3 ≤ M + b1')
    (hBubc : 3 + 1 + s5ItemsU1 C ≤ M + c1')
    (hB1_2 : (B[1]'(s5g_lt1_ge4 hBl hM4)).deg = 2)
    (hC0_3 : min ((B[0]'(s5g_lt0_ge4 hBl hM4)).deg - 2) ((C[0]'(s5g_lt0_ge4 hCl hM4)).deg - 2) = 1)
    (hBd : d = p + q + t + 1 + s5ItemsDS B + s5ItemsDS C) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (1 + s5ItemsDS B + s5ItemsDS C) 1 ∧
      fullCycleType y = s5ItemsWMs B + s5ItemsBExt B + s5ItemsBExt C + Multiset.replicate b1' 1 ∧
      fullCycleType z = s5ItemsCMs C + s5ItemsCExt B + s5ItemsCExt C + Multiset.replicate c1' 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hBpw : List.Pairwise (fun a b => a.deg ≥ b.deg) B := hBlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hCpw : List.Pairwise (fun a b => a.deg ≥ b.deg) C := hClex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hC_att_p := s5_items_att_u1_eq_dF C (fun it hit op hop => Or.inr (hCatt it hit op hop))
  have hB_rest2 : ∀ i (hi : i < M), 1 ≤ i → (B[i]'(by clear * - hi hBl; omega)).deg = 2 := fun i hi hi1 => by
    have hge := (hBall _ (List.getElem_mem (n := i) (by clear * - hi hBl; omega))).1
    have hle : (B[i]'(by clear * - hi hBl; omega)).deg ≤ 2 := by
      by_cases he : i = 1; subst he; exact le_of_eq hB1_2
      exact le_trans (list_pairwise_ge_getElem hBpw (i := 1) (j := i) (by clear * - hi1 he; omega) (by clear * - hi hBl; omega)) (le_of_eq hB1_2)
    clear * - hge hle; omega
  have hB_tl : (B[M - 1]'(by clear * - hM4 hBl; omega)).ops = [] :=
    hB2_clean _ (List.getElem_mem _) (hB_rest2 (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega))
  have hB0_eq : (B[0]'(by clear * - hM4 hBl; omega)).deg = 4 + c1' := by
    have h1 := list_sum_sub2_items B (fun it hit => (hBall it hit).1)
    have hof : (B.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, ((B[i.val]'(by clear * - i hBl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hBl]); intro i hi _; simp
    rw [Finset.sum_eq_single ⟨0, by clear * - hM4; omega⟩
      (fun i _ hne => by have := hB_rest2 i.val i.isLt (by have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega); clear * - this; omega) (by simp)] at hof
    dsimp only at hof; clear * - h1 hof hBs1 hBl; omega
  have hC0_eq3 : (C[0]'(by clear * - hM4 hCl; omega)).deg = 3 := by clear * - hB0_eq hc1' hC0_3 hC0; omega
  let rC := (C.filter (fun it => decide (it.deg = 3))).length
  have hrC_eq : rC = 2 + b1' := by
    have h1 := list_sum_sub2_items C (fun it hit => (hCall it hit).1)
    have hC_23 : ∀ it ∈ C, it.deg = 2 ∨ it.deg = 3 := fun it hit => by
      have hge := (hCall it hit).1
      have hle : it.deg ≤ 3 := by
        rcases List.getElem_of_mem hit with ⟨j, hj, rfl⟩
        cases j with | zero => clear * - hC0_eq3; omega | succ m =>
          have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hC0_eq3; omega
      clear * - hge hle; omega
    have haux : ∀ (L : List S5Item), (∀ it ∈ L, it.deg = 2 ∨ it.deg = 3) →
        (L.map (fun it => it.deg - 2)).sum = (L.filter (fun it => decide (it.deg = 3))).length := by
      intro L; induction L with | nil => intro _; simp | cons a tl ihl =>
        intro h23; rcases h23 a (by simp) with h2 | h3
        · simp [h2, ihl (fun z hz => h23 z (by simp [hz]))]
        · simp [h3, ihl (fun z hz => h23 z (by simp [hz]))]; omega
    have h2 := haux C hC_23
    dsimp only [rC]; clear * - h1 h2 hBs1 hBs2 hCl; omega
  have hrC_le : rC ≤ M := by have := List.length_filter_le (p := fun it : S5Item => decide (it.deg = 3)) C; clear * - this hCl; omega
  have hC_top3 : ∀ i (hi : i < rC), (C[i]'(by clear * - hi hrC_le hCl; omega)).deg = 3 := by
    have htk : C.filter (fun it => decide (it.deg = 3)) = C.take rC := by
      have haux : ∀ (K : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) K → (∀ z ∈ K, z.deg ≤ 3) →
          K.filter (fun it => decide (it.deg = 3)) = K.take (K.filter (fun it => decide (it.deg = 3))).length := by
        intro K; induction K with | nil => intro _ _; simp | cons a tl ihk =>
          intro hp hub; rcases List.pairwise_cons.mp hp with ⟨ha, htl⟩
          by_cases h : a.deg = 3
          · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
            congr 1; exact ihk htl (fun z hz => hub z (by simp [hz]))
          · have hn : tl.filter (fun it => decide (it.deg = 3)) = [] :=
              List.filter_eq_nil_iff.mpr (fun z hz => by have h1 := ha z hz; have h2 := hub a (by simp); simp; clear * - h1 h2 h; omega)
            rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]
      exact haux C hCpw (fun z hz => by
        rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
        cases j with | zero => clear * - hC0_eq3; omega | succ m =>
          have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) hj; clear * - this hC0_eq3; omega)
    intro i hi
    have hm : C[i]'(by clear * - hi hrC_le hCl; omega) ∈ C.take rC :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hCl]; clear * - hi hrC_le; omega, by simp⟩
    rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
  let jc := rC - 1
  have hjcM : jc < M := by clear * - hrC_eq hrC_le hb1'; omega
  have hjc_deg : (C[jc]'(by clear * - hjcM hCl; omega)).deg = 3 := hC_top3 jc (by clear * - hrC_eq hb1'; omega)
  have hjc_min : ∀ i (hi : i < rC), (C[jc]'(by clear * - hjcM hCl; omega)).dF ≤ (C[i]'(by clear * - hi hrC_le hCl; omega)).dF := fun i hi => by
    by_cases he : i = jc; subst he; exact le_rfl
    have hrel := List.pairwise_iff_getElem.mp hClex i jc (by clear * - hi hrC_le hCl; omega) (by clear * - hjcM hCl; omega) (by clear * - hi he; omega)
    have hdi := hC_top3 i hi; dsimp only [s5LexItems] at hrel; clear * - hrel hdi hjc_deg; omega
  rcases s5_pk_step_pairW_host (hb := 0) (jb := M - 1) (jc := jc) B C hM4 hBl hCl hBall hCall
      (hhbM := by clear * - hM4; omega) (hjbM := by clear * - hM4; omega) (hjb_ne := by clear * - hM4; omega)
      (hjcM := hjcM)
      (Or.inl (by have := hB_rest2 (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega); clear * - this hB0_eq hc1' hjc_deg; omega))
      ⟨0, by clear * - hM4; omega, by clear * - hrC_eq hb1'; omega, hC0⟩
      (by have := hB_rest2 (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega); clear * - this hjc_deg; omega)
      (by have := hB_rest2 (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega); clear * - this hjc_deg hB0_eq hc1'; omega)
      (by clear * - hjc_deg; omega) hBs1 hBs2 hBsrc hBsrb with
    ⟨Bn, Cn, hBnl, hCnl, hBnlex, hBn_all, hBn0, hCnlex, hCn_all, hCn0, hB0'_in,
     hBn_eq, hCn_eq, hBs1', hBs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
  let B0 := B[0]'(by clear * - hM4 hBl; omega)
  let Bj := B[M - 1]'(by clear * - hM4 hBl; omega)
  let Cj := C[jc]'(by clear * - hjcM hCl; omega)
  let op : S5Op := S5Op.pairW Bj.deg Cj.deg Bj.ops Cj.ops
  let B0' : S5Item := ⟨B0.deg - (Cj.deg - Bj.deg), op :: B0.ops⟩
  change B0' ∈ Bn at hB0'_in
  change Bj ::ₘ B0 ::ₘ (Bn : Multiset S5Item) = B0' ::ₘ (B : Multiset S5Item) at hBn_eq
  change Cj ::ₘ (Cn : Multiset S5Item) = (C : Multiset S5Item) at hCn_eq
  have hBj_dF0 : s5OpsDF Bj.ops = 0 := by simp [Bj, hB_tl, s5OpsDF]
  have hop_df : s5OpDF op = 2 + Cj.dF := by simp [op, s5OpDF, S5Item.dF, hBj_dF0]
  have hB0'_deg : B0'.deg = 3 + c1' := by
    have := hB_rest2 (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega)
    dsimp only [B0', B0, Bj, Cj]; clear * - this hjc_deg hB0_eq; omega
  have hsr'_0 : 1 - (Cj.deg - 2) = 0 := by dsimp only [Cj]; clear * - hjc_deg; omega
  rw [hsr'_0] at hBs1' hds' hsrc' hsrb'
  have hCn_sub : ∀ it ∈ Cn, it ∈ C := fun it hit => by
    have hm : it ∈ (Cj ::ₘ (Cn : Multiset S5Item)) := by simp [hit]
    rw [hCn_eq] at hm; exact Multiset.mem_coe.mp hm
  have hBn_2_nil : ∀ z ∈ Bn, z.deg = 2 → z.ops = [] := fun z hz hz2 => by
    have hm : z ∈ (Bj ::ₘ B0 ::ₘ (Bn : Multiset S5Item)) := by simp [hz]
    rw [hBn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
    · exfalso; clear * - hz2 hB0'_deg hc1'; omega
    · exact hB2_clean z (Multiset.mem_coe.mp hcur) hz2
  have hna3' : ¬ ((∀ it ∈ Bn, it.deg = 3) ∧ (∀ it ∈ Cn, it.deg = 3) ∧ 0 = (M - 1) - 2 ∧ b1' = 1 ∧ c1' = 1) := by
    rintro ⟨hB3, _, _, _, _⟩; have := hB3 _ hB0'_in; clear * - this hB0'_deg hc1'; omega
  by_cases hCj0 : Cj.dF = 0
  · have h2D_C2 : ∀ i (hi : i < M - 1), (Cn[i]'(by clear * - hi hCnl; omega)).deg = 2 →
        2 * (Cn[i]'(by clear * - hi hCnl; omega)).dF ≤ s5ItemsDF Cn + 2 := fun i hi hd2 => by
      rcases hCd2 _ (hCn_sub _ (List.getElem_mem _)) hd2 with h0 | ⟨w, hw_er, hzw⟩
      · clear * - h0; omega
      · have hCdf_eq : s5ItemsDF Cn = s5ItemsDF C := by
          have h1 := congrArg (fun m => (m.map S5Item.dF).sum) hCn_eq
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
          dsimp only [s5ItemsDF]; clear * - h1 hCj0; omega
        have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (hCn_sub _ (List.getElem_mem (n := i) (by clear * - hi hCnl; omega))))
        have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
        rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
        have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
        dsimp only [s5ItemsDF] at hCdf_eq ⊢; clear * - hsum hwle hzw hCdf_eq; omega
    rcases s5_F3A_terminal_Dm2 (d := d) (by clear * - hM4; omega) hp2 hpq hq3 hqt
        hb1' hc1' Bn Cn hBnl hCnl hBnlex hCnlex hBn_all hBn0 hCn_all hCn0
        (fun it hit q hq => by
          have hm : it ∈ (Bj ::ₘ B0 ::ₘ (Bn : Multiset S5Item)) := by simp [hit]
          rw [hBn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
          · rcases List.mem_cons.mp hq with rfl | hqr
            · clear * - hop_df hCj0; omega
            · exact (hB_ops B0 (List.getElem_mem _) q hqr).2
          · exact (hB_ops it (Multiset.mem_coe.mp hcur) q hq).2)
        (fun it hit q hq => by have := hC_att_p.2.1 it (hCn_sub it hit) q hq; clear * - this; omega)
        hBs1' hBs2' (by clear * - hBsf hdf' hM4; omega) hsrc' hsrb'
        (Or.inr ⟨h2D_C2, fun it hit h2 => by simp [S5Item.dF, hBn_2_nil it hit h2, s5OpsDF]⟩)
        (fun h0 _ => by exfalso; clear * - h0 hdf' hM4; omega) hna3' (Or.inl (Nat.zero_le _))
        (by clear * - hBd hds'; omega) with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩
  · let Dm' := 2 + Cj.dF
    have hDm3 : 3 ≤ Dm' := by dsimp only [Dm']; clear * - hCj0; omega
    have hBn_sym : ∀ it ∈ Bn, s5OpsSym it.ops := fun it hit => by
      have hm : it ∈ (Bj ::ₘ B0 ::ₘ (Bn : Multiset S5Item)) := by simp [hit]
      rw [hBn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · refine ⟨⟨hB_sym Bj (List.getElem_mem _), hC_att_p.1 Cj (List.getElem_mem _)⟩, hB_sym B0 (List.getElem_mem _)⟩
      · exact hB_sym it (Multiset.mem_coe.mp hcur)
    have hCn_sym : ∀ it ∈ Cn, s5OpsSym it.ops := fun it hit => hC_att_p.1 it (hCn_sub it hit)
    rcases s5ItemsFlip_agg Bn hBn_sym with ⟨hfl_Bl, hfl_Bdg, hfl_Bdf, hfl_Bds, hfl_Bu1, _, _, _, _⟩
    rcases s5ItemsFlip_agg Cn hCn_sym with ⟨hfl_Cl, hfl_Cdg, hfl_Cdf, hfl_Cds, hfl_Cu1, _, _, _, _⟩
    have hCn_d2 : ∀ z ∈ Cn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ Cn.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
      rcases hCd2 z (hCn_sub z hz) hz2 with h0 | ⟨w, hw_er, hzw⟩
      · exact Or.inl h0
      · right
        have hms_cn : (Cj ::ₘ (Cn.erase z : Multiset S5Item)) = (C.erase z : Multiset S5Item) := by
          have h1 : (z ::ₘ (Cn.erase z : Multiset S5Item)) = (Cn : Multiset S5Item) := by
            rw [← Multiset.coe_erase]; exact Multiset.cons_erase (Multiset.mem_coe.mpr hz)
          have h2 : (z ::ₘ (C.erase z : Multiset S5Item)) = (C : Multiset S5Item) := by
            rw [← Multiset.coe_erase]; exact Multiset.cons_erase (Multiset.mem_coe.mpr (hCn_sub z hz))
          exact (Multiset.cons_inj_right z).mp (by rw [Multiset.cons_swap, h1, hCn_eq, h2])
        have hwm : w ∈ (Cj ::ₘ (Cn.erase z : Multiset S5Item)) := by rw [hms_cn]; exact Multiset.mem_coe.mpr hw_er
        rcases Multiset.mem_cons.mp hwm with rfl | hwin
        · have hCn0_in : Cn[0]'(by clear * - hM4 hCnl; omega) ∈ Cn.erase z := by
            have hne : Cn[0]'(by clear * - hM4 hCnl; omega) ≠ z := fun h => by
              have := congrArg S5Item.deg h; clear * - this hCn0 hz2; omega
            exact Multiset.mem_coe.mp (by rw [← Multiset.coe_erase]; exact (Multiset.mem_erase_of_ne hne).mpr (Multiset.mem_coe.mpr (List.getElem_mem _)))
          refine ⟨Cn[0]'(by clear * - hM4 hCnl; omega), hCn0_in, ?_⟩
          rcases List.getElem_of_mem (hCn_sub _ (List.getElem_mem (n := 0) (by clear * - hM4 hCnl; omega))) with ⟨k, hk, hk_eq⟩
          have hk3 : (C[k]'(by clear * - hk hCl; omega)).deg = 3 := by
            have h1 : 3 ≤ (C[k]'(by clear * - hk hCl; omega)).deg := by rw [hk_eq]; exact hCn0
            have h2 : (C[k]'(by clear * - hk hCl; omega)).deg ≤ 3 := by
              cases k with | zero => clear * - hC0_eq3; omega | succ m =>
                have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hC0_eq3; omega
            clear * - h1 h2; omega
          have hk_lt : k < rC := by
            by_contra hge
            have hsp : C = C.take (k + 1) ++ C.drop (k + 1) := (List.take_append_drop (k + 1) C).symm
            have hflt : (C.take (k + 1)).filter (fun it => decide (it.deg = 3)) = C.take (k + 1) :=
              List.filter_eq_self.mpr (fun a ha => by
                rcases List.mem_iff_getElem.mp ha with ⟨j, hj, rfl⟩
                simp only [List.getElem_take, decide_eq_true_eq]
                have hle : (C[j]'(by simp [hCl] at hj; clear * - hj hk hCl; omega)).deg ≤ 3 := by
                  cases j with | zero => clear * - hC0_eq3; omega | succ m =>
                    have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) (by simp [hCl] at hj; clear * - hj hk hCl; omega); clear * - this hC0_eq3; omega
                have hge3 : 3 ≤ (C[j]'(by simp [hCl] at hj; clear * - hj hk hCl; omega)).deg := by
                  by_cases hje : j = k; subst hje; clear * - hk3; omega
                  have := list_pairwise_ge_getElem hCpw (i := j) (j := k) (by simp [hCl] at hj; clear * - hj hje; omega) hk; clear * - this hk3; omega
                clear * - hle hge3; omega)
            have h1 : (C.take (k + 1)).length ≤ rC := by
              dsimp only [rC]; (conv_rhs => rw [hsp, List.filter_append, hflt]); rw [List.length_append]; omega
            simp only [List.length_take, hCl, Nat.min_eq_left (show k + 1 ≤ M by clear * - hk hCl; omega)] at h1
            clear * - h1 hge; omega
          have hmin := hjc_min k hk_lt; rw [hk_eq] at hmin; dsimp only [Cj] at hzw; clear * - hzw hmin; omega
        · exact ⟨w, Multiset.mem_coe.mp hwin, hzw⟩
    have hCn01_df : Cj.dF ≤ (Cn[0]'(by clear * - hM4 hCnl; omega)).dF ∧
        Cj.dF ≤ (Cn[1]'(by clear * - hM4 hCnl; omega)).dF := by
      have hCn_rC : (Cn.filter (fun it => decide (it.deg = 3))).length = rC - 1 := by
        let P : S5Item → Prop := fun it => it.deg = 3
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hCn_eq
        have hCj_d : P Cj := hjc_deg
        rw [Multiset.filter_cons_of_pos _ hCj_d, Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
          Multiset.coe_card, Multiset.coe_card] at h1
        dsimp only [rC, P] at h1 ⊢; clear * - h1; omega
      have hCnpw : List.Pairwise (fun a b => a.deg ≥ b.deg) Cn := hCnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
      have hCn_3 : ∀ j (hj : j < 2), (Cn[j]'(by clear * - hj hM4 hCnl; omega)).deg = 3 := fun j hj => by
        have htk : Cn.filter (fun it => decide (it.deg = 3)) = Cn.take (rC - 1) := by
          rw [← hCn_rC]
          have haux : ∀ (K : List S5Item), List.Pairwise (fun a b => a.deg ≥ b.deg) K → (∀ z ∈ K, z.deg ≤ 3) →
              K.filter (fun it => decide (it.deg = 3)) = K.take (K.filter (fun it => decide (it.deg = 3))).length := by
            intro K; induction K with | nil => intro _ _; simp | cons a tl ihk =>
              intro hp hub; rcases List.pairwise_cons.mp hp with ⟨ha, htl⟩
              by_cases h : a.deg = 3
              · rw [List.filter_cons_of_pos (by simpa using h), List.length_cons, List.take_succ_cons]
                congr 1; exact ihk htl (fun z hz => hub z (by simp [hz]))
              · have hn : tl.filter (fun it => decide (it.deg = 3)) = [] :=
                  List.filter_eq_nil_iff.mpr (fun z hz => by have h1 := ha z hz; have h2 := hub a (by simp); simp; clear * - h1 h2 h; omega)
                rw [List.filter_cons_of_neg (by simpa using h), hn, List.length_nil, List.take_zero]
          exact haux Cn hCnpw (fun z hz => by
            rcases List.getElem_of_mem (hCn_sub z hz) with ⟨k, hk, rfl⟩
            cases k with | zero => clear * - hC0_eq3; omega | succ m =>
              have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hC0_eq3; omega)
        have hm : Cn[j]'(by clear * - hj hM4 hCnl; omega) ∈ Cn.take (rC - 1) :=
          List.mem_iff_getElem.mpr ⟨j, by simp [hCnl]; clear * - hj hrC_eq hrC_le hb1' hM4; omega, by simp⟩
        rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
      have hge_j : ∀ j (hj : j < 2), Cj.dF ≤ (Cn[j]'(by clear * - hj hM4 hCnl; omega)).dF := fun j hj => by
        rcases List.getElem_of_mem (hCn_sub _ (List.getElem_mem (n := j) (by clear * - hj hM4 hCnl; omega))) with ⟨k, hk, hk_eq⟩
        have hk3 : (C[k]'(by clear * - hk hCl; omega)).deg = 3 := by rw [hk_eq]; exact hCn_3 j hj
        have hk_lt : k < rC := by
          by_contra hge
          have hsp : C = C.take (k + 1) ++ C.drop (k + 1) := (List.take_append_drop (k + 1) C).symm
          have hflt : (C.take (k + 1)).filter (fun it => decide (it.deg = 3)) = C.take (k + 1) :=
            List.filter_eq_self.mpr (fun a ha => by
              rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
              simp only [List.getElem_take, decide_eq_true_eq]
              have hle : (C[i]'(by simp [hCl] at hi; clear * - hi hk hCl; omega)).deg ≤ 3 := by
                cases i with | zero => clear * - hC0_eq3; omega | succ m =>
                  have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) (by simp [hCl] at hi; clear * - hi hk hCl; omega); clear * - this hC0_eq3; omega
              have hge3 : 3 ≤ (C[i]'(by simp [hCl] at hi; clear * - hi hk hCl; omega)).deg := by
                by_cases hie : i = k; subst hie; clear * - hk3; omega
                have := list_pairwise_ge_getElem hCpw (i := i) (j := k) (by simp [hCl] at hi; clear * - hi hie; omega) hk; clear * - this hk3; omega
              clear * - hle hge3; omega)
          have h1 : (C.take (k + 1)).length ≤ rC := by
            dsimp only [rC]; (conv_rhs => rw [hsp, List.filter_append, hflt]); rw [List.length_append]; omega
          simp only [List.length_take, hCl, Nat.min_eq_left (show k + 1 ≤ M by clear * - hk hCl; omega)] at h1
          clear * - h1 hge; omega
        have := hjc_min k hk_lt; rw [hk_eq] at this; exact this
      exact ⟨hge_j 0 (by omega), hge_j 1 (by omega)⟩
    have hms_b : (Bj ::ₘ (Bn : Multiset S5Item)) = (B0' ::ₘ (B.tail : Multiset S5Item)) := by
      have hBcons : B = B0 :: B.tail := by
        cases hB : B with | nil => simp [hB] at hBl; omega | cons a tl => dsimp only [B0]; simp [hB]
      have h1 : (B : Multiset S5Item) = B0 ::ₘ (B.tail : Multiset S5Item) := by rw [hBcons]; rfl
      have h2 := hBn_eq; rw [h1] at h2; rw [Multiset.cons_swap, Multiset.cons_swap B0' B0] at h2
      exact (Multiset.cons_inj_right B0).mp h2
    have hBn_only0 : ∀ it ∈ Bn, it = B0' ∨ it.deg = 2 := fun it hit => by
      have hm2 : it ∈ (Bj ::ₘ (Bn : Multiset S5Item)) := by simp [hit]
      rw [hms_b] at hm2; rcases Multiset.mem_cons.mp hm2 with rfl | htl
      · exact Or.inl rfl
      · rcases List.getElem_of_mem (Multiset.mem_coe.mp htl) with ⟨j, hj, rfl⟩
        have heq_get : B.tail[j]'hj = B[j + 1]'(by simp [hBl] at hj ⊢; clear * - hj hBl; omega) := by
          have haux : ∀ (L : List S5Item) (k : ℕ) (h1 : k < L.tail.length) (h2 : k + 1 < L.length), L.tail[k]'h1 = L[k + 1]'h2 := by
            intro L; cases L with | nil => intro k h1 _; simp at h1 | cons a tl => intros; rfl
          exact haux B j hj _
        exact Or.inr (by rw [heq_get]; exact hB_rest2 (j + 1) (by simp [hBl] at hj; clear * - hj hBl; omega) (by omega))
    have hBn0_eq : Bn[0]'(by clear * - hM4 hBnl; omega) = B0' := by
      rcases hBn_only0 _ (List.getElem_mem (n := 0) (by clear * - hM4 hBnl; omega)) with h | h2
      · exact h
      · exfalso; clear * - h2 hBn0; omega
    have hCap0_fl : 2 * (Dm' - 1) ≤ c1' + b1' + s5ItemsDF (Cn.map s5ItemFlip) + s5ItemsU1 (Bn.map s5ItemFlip) ∧
        ∀ it_b ∈ Cn.map s5ItemFlip, ∀ it_c ∈ Bn.map s5ItemFlip,
          Dm' + (it_b.dF + it_c.u1) ≤ c1' + b1' + s5ItemsDF (Cn.map s5ItemFlip) + s5ItemsU1 (Bn.map s5ItemFlip) := by
      have h01 : (Cn[0]'(by clear * - hM4 hCnl; omega)).dF + (Cn[1]'(by clear * - hM4 hCnl; omega)).dF ≤ s5ItemsDF Cn := by
        have hof : s5ItemsDF Cn = ∑ i : Fin (M - 1), (Cn[i.val]'(by clear * - i hCnl; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCnl]); intro i hi _; simp
        rw [hof]
        have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin (M - 1) => (Cn[i.val]'(by clear * - i hCnl; omega)).dF)
          (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩} : Finset (Fin (M - 1))))
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle; exact hle
      refine ⟨by rw [hfl_Cdf]; dsimp only [Dm']; clear * - hCn01_df h01 hb1' hc1'; omega, fun it_b hit_b it_c hit_c => ?_⟩
      rcases List.mem_map.mp hit_b with ⟨cb, hcb, rfl⟩
      rcases List.getElem_of_mem hcb with ⟨ib, hib, rfl⟩
      have hsum_b : (Cn[ib]'hib).dF + Cj.dF ≤ s5ItemsDF Cn := by
        have hof : s5ItemsDF Cn = ∑ i : Fin (M - 1), (Cn[i.val]'(by clear * - i hCnl; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCnl]); intro i hi _; simp
        by_cases hib0 : ib = 0
        · subst hib0; clear * - h01 hCn01_df; omega
        · rw [hof]
          have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin (M - 1) => (Cn[i.val]'(by clear * - i hCnl; omega)).dF)
            (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨ib, by clear * - hib hCnl; omega⟩} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair (by intro h; have hv : (0 : ℕ) = ib := congrArg Fin.val h; exact hib0 hv.symm)] at hle
          dsimp only at hle; clear * - hle hCn01_df; omega
      have hcu : it_c.u1 ≤ s5ItemsU1 (Bn.map s5ItemFlip) := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.u1) hit_c)
      rw [hfl_Cdf, (s5ItemFlip_props _ (hCn_sym _ hcb)).2.1]; dsimp only [Dm']; clear * - hsum_b hcu hb1' hc1'; omega
    have hsol_fl := s5_F3A_terminal_Dmge3_on_c (d := d) (by clear * - hM4; omega) hp2 hpq hq3 hqt
      hc1' hb1' hDm3
      (Cn.map s5ItemFlip) (Bn.map s5ItemFlip) (by rw [hfl_Cl, hCnl]) (by rw [hfl_Bl, hBnl])
      (s5_flip_lex_pw Cn hCnlex hCn_sym) (s5_flip_lex_pw Bn hBnlex hBn_sym)
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hCn_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hCn_all a ha))
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hBn_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hBn_all a ha))
      (by simp [s5ItemFlip]; exact hCn0) (by simp [s5ItemFlip]; exact hBn0)
      (fun it hit q hq => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        rcases (s5ItemFlip_props a (hCn_sym a ha)).2.2.2.2.2.2.2.2.2.2 q hq with ⟨p, hp, _, hpeq⟩
        rw [hpeq]; exact hC_att_p.2.1 a (hCn_sub a ha) p hp)
      (fun it hit q hq => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        rcases (s5ItemFlip_props a (hBn_sym a ha)).2.2.2.2.2.2.2.2.2.2 q hq with ⟨p, hp, _, hpeq⟩
        rw [hpeq]
        rcases hBn_only0 a ha with rfl | ha2
        · rcases List.mem_cons.mp hp with rfl | hpr
          · dsimp only [Dm']; clear * - hop_df; omega
          · have := hB_ops B0 (List.getElem_mem _) p hpr; clear * - this hDm3; omega
        · rw [hBn_2_nil a ha ha2] at hp; simp at hp)
      (s5_flip_d2_inv Cn hCn_sym hCn_d2)
      (fun it hit _ _ => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have ha2 := (hCn_all a ha).1
        have hC0_le3 : (Cn[0]'(by clear * - hM4 hCnl; omega)).deg ≤ 3 := by
          rcases List.getElem_of_mem (hCn_sub _ (List.getElem_mem (n := 0) (by clear * - hM4 hCnl; omega))) with ⟨k, hk, hk_eq⟩
          rw [← hk_eq]; cases k with | zero => clear * - hC0_eq3; omega | succ m =>
            have := list_pairwise_ge_getElem hCpw (i := 0) (j := m + 1) (by omega) hk; clear * - this hC0_eq3; omega
        have hB_last := (hBn_all _ (List.getElem_mem (n := M - 1 - 1) (by clear * - hM4 hBnl; omega))).1
        simp only [List.getElem_map, s5ItemFlip]; clear * - ha2 hC0_le3 hB_last; omega)
      (fun it hit _ hgt => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hpa := s5ItemFlip_props a (hBn_sym a ha)
        rcases hBn_only0 a ha with rfl | ha2
        · simp only [List.getElem_map, s5ItemFlip, hBn0_eq]; omega
        · exfalso; have h0 : (s5ItemFlip a).dF = 0 := by rw [hpa.2.1]; simp [S5Item.dF, hBn_2_nil a ha ha2, s5OpsDF]
          rcases hgt with hgt | ⟨_, hgt⟩ <;> (clear * - h0 hgt; omega))
      (Or.inl (by simp only [List.getElem_map]; rw [(s5ItemFlip_props _ (hCn_sym _ (List.getElem_mem _))).2.1]; dsimp only [Dm']; clear * - hCn01_df; omega))
      hCap0_fl
      (by
        rw [hfl_Cdf, hfl_Bdf]
        have h01 : (Cn[0]'(by clear * - hM4 hCnl; omega)).dF + (Cn[1]'(by clear * - hM4 hCnl; omega)).dF ≤ s5ItemsDF Cn := by
          have hof : s5ItemsDF Cn = ∑ i : Fin (M - 1), (Cn[i.val]'(by clear * - i hCnl; omega)).dF := by
            dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hCnl]); intro i hi _; simp
          rw [hof]
          have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin (M - 1) => (Cn[i.val]'(by clear * - i hCnl; omega)).dF)
            (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle; exact hle
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hB0'_in)
        have hB0'_df : B0'.dF = (2 + Cj.dF) + B0.dF := by dsimp only [B0', S5Item.dF, s5OpsDF]; rw [hop_df]; rfl
        dsimp only [s5ItemsDF, Dm'] at h01 ⊢; clear * - hCn01_df h01 hle hB0'_df hb1' hc1'; omega)
      (by
        rw [hfl_Bdf]
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hB0'_in)
        have hB0'_df : B0'.dF = (2 + Cj.dF) + B0.dF := by dsimp only [B0', S5Item.dF, s5OpsDF]; rw [hop_df]; rfl
        dsimp only [s5ItemsDF, Dm']; clear * - hle hB0'_df; omega)
      (fun it hit => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hpa := s5ItemFlip_props a (hBn_sym a ha)
        rcases hBn_only0 a ha with rfl | ha2
        · exact Or.inl ⟨s5ItemFlip B0', List.mem_map_of_mem hB0'_in, by simp only [s5ItemFlip, hB0'_deg]; omega, by omega⟩
        · exact Or.inl ⟨s5ItemFlip B0', List.mem_map_of_mem hB0'_in, by simp only [s5ItemFlip, hB0'_deg]; omega,
            by rw [hpa.2.1]; simp [S5Item.dF, hBn_2_nil a ha ha2, s5OpsDF]⟩)
      (fun z hz hz2 => Or.inl (by
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        rw [(s5ItemFlip_props a (hBn_sym a ha)).2.1]; simp [S5Item.dF, hBn_2_nil a ha hz2, s5OpsDF]))
      (by rw [hfl_Cdg]; clear * - hBs1' hBs2'; omega)
      (by rw [hfl_Cdg, hfl_Bdg]; clear * - hBs2'; omega)
      (by rw [hfl_Cdf, hfl_Bdf]; clear * - hBsf hdf' hM4; omega)
      hsrb' hsrc'
      (by
        rw [hfl_Cdf]
        have h1 := congrArg (fun m => (m.map S5Item.dF).sum) hCn_eq
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        have hCu := hC_att_p.2.2.2.2; rw [hCu] at hBubc
        dsimp only [s5ItemsDF] at hBubc ⊢; clear * - h1 hBubc hCj0 hM4; omega)
      (by rintro ⟨_, hB3, _, _, _⟩; have := hB3 _ (List.mem_map_of_mem hB0'_in); dsimp only [s5ItemFlip] at this; rw [hB0'_deg] at this; clear * - this hc1'; omega)
      (Or.inl (Nat.zero_le _))
      (by rw [hfl_Cds, hfl_Bds]; clear * - hBd hds'; omega)
    rcases s5_F3A_flip_sol Bn Cn hBn_sym hCn_sym hsol_fl with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩


private lemma s5_F3A_E1_ordered {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1)
    (_hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hb_tail_nil : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).ops = [])
    (hc_tail_nil : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).ops = [])
    (hxy : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg ≤ (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hsr_lt : sr < (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg - 2)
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
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  let yc := (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  have hxb2 : 2 ≤ xb := (hbf_all _ (List.getElem_mem _)).1
  have hyc2 : 2 ≤ yc := (hcf_all _ (List.getElem_mem _)).1
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb_att_p := s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))
  have hc_att_p := s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))
  have hbf_op1 := hb_att_p.2.1; have hcf_op1 := hc_att_p.2.1
  have hbf_lb : ∀ it ∈ bf, xb ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  have hcf_lb : ∀ it ∈ cf, yc ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
  by_cases hlt_xy : xb < yc
  · have hbf0_gt : yc < (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by
      by_contra hle
      have hD_ge : (bf.map (fun it => it.deg - 2)).sum ≤ s5DcapAll bf cf + 1 := by
        rw [s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0]
        have h1 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg - 2 ≤
            min ((bf[i]'(by clear * - hi hbfl; omega)).deg - 2) ((cf[i]'(by clear * - hi hcfl; omega)).deg - 2) := fun i hi => by
          have hb1 : (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ yc := by
            cases i with | zero => clear * - hle; omega | succ m =>
              have := list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (by omega) (by clear * - hi hbfl; omega); clear * - this hle; omega
          have hc1' := hcf_lb _ (List.getElem_mem (n := i) (by clear * - hi hcfl; omega))
          clear * - hb1 hc1'; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i : Fin M => fun _ => h1 i.val i.isLt)
        have hL : ∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) = (bf.map (fun it => it.deg - 2)).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
        have hR : ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) =
            (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
        rw [hL, hR] at hs; exact hs
      have hsb := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
      clear * - hD_ge hsb hs1 hbfl hover hc1; omega
    have hsr_ge_yc : yc - 2 ≤ sr := by
      have hD_ge : yc - 2 ≤ s5DcapAll bf cf + 1 := by
        rw [s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0]
        have hc0_ge : yc ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := hcf_lb _ (List.getElem_mem _)
        have h0_mem : min ((bf[0]'(by clear * - hM4 hbfl; omega)).deg - 2) ((cf[0]'(by clear * - hM4 hcfl; omega)).deg - 2) ∈
            ((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) :=
          List.mem_iff_getElem.mpr ⟨0, by simp [hbfl, hcfl]; clear * - hM4; omega, by simp⟩
        have hle := List.le_sum_of_mem h0_mem
        clear * - hle hbf0_gt hc0_ge; dsimp only [yc] at hbf0_gt hc0_ge ⊢; omega
      clear * - hD_ge hover; omega
    rcases s5_pk_step_pairW_host (hb := 0) (jb := M - 1) (jc := M - 1) bf cf hM4 hbfl hcfl hbf_all hcf_all
        (hhbM := by clear * - hM4; omega) (hjbM := by clear * - hM4; omega) (hjb_ne := by clear * - hM4; omega)
        (hjcM := by clear * - hM4; omega)
        (Or.inl (by clear * - hbf0_gt hlt_xy hxb2; omega))
        ⟨0, by clear * - hM4; omega, by clear * - hM4; omega, hcf0⟩
        hlt_xy (by clear * - hbf0_gt hlt_xy hxb2; omega) hsr_ge_yc hs1 hs2 hsrc hsrb with
      ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hb0'_in,
       hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
    let b0 := bf[0]'(by clear * - hM4 hbfl; omega)
    let bj := bf[M - 1]'(by clear * - hM4 hbfl; omega)
    let cj := cf[M - 1]'(by clear * - hM4 hcfl; omega)
    let op : S5Op := S5Op.pairW bj.deg cj.deg bj.ops cj.ops
    let b0' : S5Item := ⟨b0.deg - (cj.deg - bj.deg), op :: b0.ops⟩
    change b0' ∈ bn at hb0'_in
    change bj ::ₘ b0 ::ₘ (bn : Multiset S5Item) = b0' ::ₘ (bf : Multiset S5Item) at hbn_eq
    change cj ::ₘ (cn : Multiset S5Item) = (cf : Multiset S5Item) at hcn_eq
    have hop_df : s5OpDF op = 2 := by dsimp only [op, bj, cj]; simp [s5OpDF, hb_tail_nil, hc_tail_nil, s5OpsDF]
    have hb0'_deg3 : xb + 1 ≤ b0'.deg := by dsimp only [b0', b0, bj, cj]; clear * - hbf0_gt hlt_xy hxb2; omega
    have hbn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) bn := hbnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcn_pw : List.Pairwise (fun a b => a.deg ≥ b.deg) cn := hcnlex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hbn_lb : ∀ it ∈ bn, xb ≤ it.deg := fun it hit => by
      have hm : it ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
      · clear * - hb0'_deg3; omega
      · exact hbf_lb it (Multiset.mem_coe.mp hcur)
    have hcn_lb : ∀ it ∈ cn, yc ≤ it.deg := fun it hit => by
      have hm : it ∈ (cj ::ₘ (cn : Multiset S5Item)) := by simp [hit]
      rw [hcn_eq] at hm; exact hcf_lb it (Multiset.mem_coe.mp hm)
    have hbn0_ge : xb + 1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
      rcases List.getElem_of_mem hb0'_in with ⟨j, hj, hj_eq⟩
      have hle : b0'.deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
        rw [← hj_eq]; cases j with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbn_pw (i := 0) (j := m + 1) (by omega) hj
      clear * - hle hb0'_deg3; omega
    by_cases hclose_dir : sr - (yc - 2) ≤ s5DcapAll bn cn ∨ M - 1 = 3
    · have h2D_b2 : ∀ i (hi : i < M - 1), (bn[i]'(by clear * - hi hbnl; omega)).deg = 2 →
          2 * (bn[i]'(by clear * - hi hbnl; omega)).dF ≤ s5ItemsDF bn + 2 := fun i hi hd2 => by
        have hm : bn[i]'(by clear * - hi hbnl; omega) ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [List.getElem_mem]
        rw [hbn_eq] at hm
        rcases Multiset.mem_cons.mp hm with heq | hcur
        · exfalso; have := congrArg S5Item.deg heq; clear * - this hd2 hb0'_deg3 hxb2; omega
        · rcases hbf_d2 _ (Multiset.mem_coe.mp hcur) hd2 with h0 | ⟨w, hw_er, hzw⟩
          · clear * - h0; omega
          · have hms_all := congrArg (fun m => (m.map S5Item.dF).sum) hbn_eq
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hms_all
            have hbj_df0 : bj.dF = 0 := by simp [bj, S5Item.dF, hb_tail_nil, s5OpsDF]
            have hb0'_df : b0'.dF = 2 + b0.dF := by dsimp only [b0', S5Item.dF, s5OpsDF]; rw [hop_df]
            have hbn_df_ge : s5ItemsDF bf + 2 = s5ItemsDF bn := by dsimp only [s5ItemsDF]; clear * - hms_all hbj_df0 hb0'_df; omega
            have hms := Multiset.cons_erase hcur
            have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
            dsimp only [s5ItemsDF] at hbn_df_ge ⊢; clear * - hsum hwle hzw hbn_df_ge; omega
      have hc2_z : ∀ it ∈ cn, it.deg = 2 → it.dF = 0 := fun it hit h2 => by
        exfalso; have := hcn_lb it hit; clear * - this h2 hlt_xy hxb2; omega
      have hna3' : ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧
          sr - (yc - 2) = (M - 1) - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
        rintro ⟨hb3, hc3, hsr3, hb1_1, hc1_1⟩
        have hxb3 : xb = 2 := by
          have h1 := hb3 _ hb0'_in; clear * - h1 hb0'_deg3 hxb2; omega
        have hyc3 : yc = 3 := by
          have h1 := hc3 _ (List.getElem_mem (n := 0) (by clear * - hM4 hcnl; omega))
          have h2 := hcn_lb _ (List.getElem_mem (n := 0) (by clear * - hM4 hcnl; omega))
          clear * - h1 h2 hlt_xy hxb3; omega
        by_cases hM5 : 5 ≤ M
        · dsimp only [xb, yc] at hsr3 hsr_lt hxb3 hyc3; clear * - hsr3 hsr_lt hxb3 hyc3 hM5; omega
        · have hM_eq4 : M = 4 := by clear * - hM4 hM5; omega
          have hsr_2 : sr = 2 := by dsimp only [xb, yc] at hsr3 hsr_lt hxb3 hyc3; clear * - hsr3 hsr_lt hxb3 hyc3 hM_eq4; omega
          let P2 : S5Item → Prop := fun z => z.deg = 2
          have hcnt2 : (bf.filter (fun z => decide (z.deg = 2))).length = 1 := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter P2).card) hbn_eq
            have hbj2 : P2 bj := hxb3
            have hb0n2 : ¬ P2 b0 := by dsimp only [P2, b0, yc] at hyc3 hbf0_gt ⊢; clear * - hyc3 hbf0_gt; omega
            have hb0'n2 : ¬ P2 b0' := by have := hb3 _ hb0'_in; dsimp only [P2]; clear * - this; omega
            have hbn_no2 : (bn.filter (fun z => decide (z.deg = 2))).length = 0 := by
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp [hb3 z hz]
            rw [Multiset.filter_cons_of_pos _ hbj2, Multiset.filter_cons_of_neg _ hb0n2,
              Multiset.filter_cons_of_neg _ hb0'n2, Multiset.card_cons, Multiset.filter_coe, Multiset.filter_coe,
              Multiset.coe_card, Multiset.coe_card] at h1
            dsimp only [P2] at h1; rw [hbn_no2] at h1; clear * - h1; omega
          have hcnt2_sum : ∑ i : Fin M, (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 then (1 : ℕ) else 0) = 1 := by
            have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 2))).length =
                (L.map (fun z => if z.deg = 2 then (1 : ℕ) else 0)).sum := by
              intro L; induction L with | nil => rfl | cons a tl ih =>
                simp only [List.filter_cons, List.map_cons, List.sum_cons]
                by_cases h : a.deg = 2
                · simp [h, ih]; omega
                · simp [h, ih]
            have hof : (bf.map (fun z => if z.deg = 2 then (1 : ℕ) else 0)).sum =
                ∑ i : Fin M, (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 then (1 : ℕ) else 0) := by
              rw [← List.sum_ofFn]; congr 1
              apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
            rw [← hof, ← haux bf, hcnt2]
          have hbf_ge3 : ∀ i (hi : i < 3), 3 ≤ (bf[i]'(by clear * - hi hM_eq4 hbfl; omega)).deg := fun i hi => by
            by_contra hlt
            have hi2 : (bf[i]'(by clear * - hi hM_eq4 hbfl; omega)).deg = 2 := by
              have := (hbf_all _ (List.getElem_mem (n := i) (by clear * - hi hM_eq4 hbfl; omega))).1; clear * - this hlt; omega
            have hle := Finset.sum_le_sum_of_subset
              (f := fun k : Fin M => if (bf[k.val]'(by clear * - k hbfl; omega)).deg = 2 then (1 : ℕ) else 0)
              (Finset.subset_univ ({⟨i, by clear * - hi hM_eq4; omega⟩, ⟨3, by clear * - hM_eq4; omega⟩} : Finset (Fin M)))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hi; omega), hcnt2_sum] at hle
            have h32 : (bf[3]'(by clear * - hM_eq4 hbfl; omega)).deg = 2 := by
              have : M - 1 = 3 := by clear * - hM_eq4; omega
              simpa [xb, this] using hxb3
            dsimp only at hle; rw [if_pos hi2, if_pos h32] at hle; clear * - hle; omega
          have hD_eq := s5DcapAll_add_one_eq (M := M) bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
          have hof : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
              ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
          rw [hof] at hD_eq
          have hle := Finset.sum_le_sum_of_subset
            (f := fun i : Fin M => min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2))
            (Finset.subset_univ ({⟨0, by clear * - hM_eq4; omega⟩, ⟨1, by clear * - hM_eq4; omega⟩, ⟨2, by clear * - hM_eq4; omega⟩} : Finset (Fin M)))
          have hne01 : (⟨0, by clear * - hM_eq4; omega⟩ : Fin M) ≠ ⟨1, by clear * - hM_eq4; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
          have hne02 : (⟨0, by clear * - hM_eq4; omega⟩ : Fin M) ≠ ⟨2, by clear * - hM_eq4; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
          have hne12 : (⟨1, by clear * - hM_eq4; omega⟩ : Fin M) ≠ ⟨2, by clear * - hM_eq4; omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
          rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_pair hne12, ← hD_eq] at hle
          have hb_0 := hbf_ge3 0 (by omega); have hb_1 := hbf_ge3 1 (by omega); have hb_2 := hbf_ge3 2 (by omega)
          have hc_0 := hcf_lb _ (List.getElem_mem (n := 0) (by clear * - hM_eq4 hcfl; omega))
          have hc_1 := hcf_lb _ (List.getElem_mem (n := 1) (by clear * - hM_eq4 hcfl; omega))
          have hc_2 := hcf_lb _ (List.getElem_mem (n := 2) (by clear * - hM_eq4 hcfl; omega))
          dsimp only at hle; clear * - hle hb_0 hb_1 hb_2 hc_0 hc_1 hc_2 hyc3 hover hsr_2; omega
      rcases s5_F3A_terminal_Dm2 (d := d) (by clear * - hM4; omega) hp2 hpq hq3 hqt
          hb1 hc1 bn cn hbnl hcnl hbnlex hcnlex hbn_all hbn0 hcn_all hcn0
          (fun it hit q hq => by
            have hm : it ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [hit]
            rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
            · rcases List.mem_cons.mp hq with rfl | hqr
              · rw [hop_df]
              · have := hbf_op1 b0 (List.getElem_mem _) q hqr; clear * - this; omega
            · have := hbf_op1 it (Multiset.mem_coe.mp hcur) q hq; clear * - this; omega)
          (fun it hit q hq => by
            have hm : it ∈ (cj ::ₘ (cn : Multiset S5Item)) := by simp [hit]
            rw [hcn_eq] at hm; have := hcf_op1 it (Multiset.mem_coe.mp hm) q hq; clear * - this; omega)
          hs1' hs2' (by clear * - hsum_f hdf' hM4; omega) hsrc' hsrb' (Or.inl ⟨h2D_b2, hc2_z⟩)
          (fun h0 _ => by exfalso; clear * - h0 hdf' hM4; omega) hna3' hclose_dir
          (by clear * - hd hds'; omega) with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩
    · push Not at hclose_dir
      rcases hclose_dir with ⟨hgt_dcap, hM_ne4⟩
      have hM5 : 5 ≤ M := by clear * - hM4 hM_ne4; omega
      have hD_eq := s5DcapAll_add_one_eq bn cn (by clear * - hM4; omega) hbnl hcnl hbn0 hcn0
      have hxb_eq2 : xb = 2 := by
        by_contra hne
        have hxb3 : 3 ≤ xb := by clear * - hxb2 hne; omega
        have hpt : ∀ i : Fin (M - 1), (if i.val = 0 then xb - 1 else xb - 2) ≤
            min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2) := fun i => by
          have hb := hbn_lb _ (List.getElem_mem (n := i.val) (by clear * - i hbnl; omega))
          have hc := hcn_lb _ (List.getElem_mem (n := i.val) (by clear * - i hcnl; omega))
          by_cases h0 : i.val = 0
          · rw [if_pos h0]; have hi0 : i = ⟨0, by clear * - hM4; omega⟩ := Fin.ext h0; subst hi0; dsimp only [xb, yc] at hbn0_ge hc hlt_xy ⊢; clear * - hbn0_ge hc hlt_xy; omega
          · rw [if_neg h0]; clear * - hb hc hlt_xy; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        have hR : ∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2) =
            s5DcapAll bn cn + 1 := by
          rw [hD_eq, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
        have hL : ∑ i : Fin (M - 1), (if i.val = 0 then xb - 1 else xb - 2) = (xb - 1) + (M - 2) * (xb - 2) := by
          have hsp : ∑ i : Fin (M - 1), (if i.val = 0 then xb - 1 else xb - 2) =
              (∑ i : Fin (M - 1), (xb - 2)) + ∑ i : Fin (M - 1), (if i.val = 0 then (1 : ℕ) else 0) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> clear * - hxb3 <;> omega)
          rw [hsp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          have h01 : ∑ i : Fin (M - 1), (if i.val = 0 then (1 : ℕ) else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨0, by clear * - hM4; omega⟩ (fun i _ hne => if_neg (fun h => hne (Fin.ext h))) (by simp)]; simp
          rw [h01]; have : M - 1 = (M - 2) + 1 := by clear * - hM4; omega
          (conv_lhs => rw [this, Nat.add_mul, one_mul]); clear * - hxb3; omega
        rw [hL, hR] at hs
        have hmul : 2 * (xb - 2) ≤ (M - 2) * (xb - 2) := Nat.mul_le_mul_right _ (by clear * - hM4; omega)
        clear * - hs hmul hsr_lt hxb3 hlt_xy hgt_dcap; omega
      have hsr'_1 : sr - (yc - 2) = 1 := by clear * - hsr_lt hxb_eq2 hgt_dcap; omega
      have hdcap_0 : s5DcapAll bn cn = 0 := by clear * - hsr'_1 hgt_dcap; omega
      rw [hdcap_0] at hD_eq
      have hsb_n : (bn.map (fun it => it.deg - 2)).sum = 2 + c₁ := by
        have h1 := list_sum_sub2_items bn (fun it hit => (hbn_all it hit).1)
        clear * - h1 hs1' hbnl hsr'_1; omega
      have hbn0_ge4 : 4 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
        by_contra hlt4
        have hbn0_eq3 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 3 := by clear * - hbn0 hlt4; omega
        have hbn1_ge3 : 3 ≤ (bn[1]'(by clear * - hM4 hbnl; omega)).deg := by
          by_contra hlt2
          have hbn1_2 : (bn[1]'(by clear * - hM4 hbnl; omega)).deg = 2 := by
            have := (hbn_all _ (List.getElem_mem (n := 1) (by clear * - hM4 hbnl; omega))).1; clear * - this hlt2; omega
          have hsum_0 : (bn.map (fun it => it.deg - 2)).sum = 1 := by
            have hof : (bn.map (fun it => it.deg - 2)).sum = ∑ i : Fin (M - 1), ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) := by
              rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl]); intro i hi _; simp
            rw [hof, Finset.sum_eq_single ⟨0, by clear * - hM4; omega⟩ (fun i _ hne => by
              have hi1 : 1 ≤ i.val := by have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega
              have hle : (bn[i.val]'(by clear * - i hbnl; omega)).deg ≤ 2 := by
                by_cases he : i.val = 1
                · simp only [he, hbn1_2]; exact le_rfl
                · exact le_trans (list_pairwise_ge_getElem hbn_pw (i := 1) (j := i.val) (by clear * - hi1 he; omega) (by clear * - i hbnl; omega)) (le_of_eq hbn1_2)
              clear * - hle; omega) (by simp)]
            dsimp only; clear * - hbn0_eq3; omega
          clear * - hsum_0 hsb_n hc1; omega
        have hc0 := hcn_lb _ (List.getElem_mem (n := 0) (by clear * - hM4 hcnl; omega))
        have hc1' := hcn_lb _ (List.getElem_mem (n := 1) (by clear * - hM4 hcnl; omega))
        have hof : (((bn.map (fun it => it.deg - 2)).zip (cn.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
        rw [hof] at hD_eq
        have hle := Finset.sum_le_sum_of_subset
          (f := fun i : Fin (M - 1) => min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2))
          (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩} : Finset (Fin (M - 1))))
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle
        dsimp only at hle; clear * - hle hD_eq hbn0_eq3 hbn1_ge3 hc0 hc1' hlt_xy hxb_eq2; omega
      have hyc_eq3 : yc = 3 := by
        by_contra hne
        have hyc4 : 4 ≤ yc := by clear * - hlt_xy hxb_eq2 hne; omega
        have hc0 := hcn_lb _ (List.getElem_mem (n := 0) (by clear * - hM4 hcnl; omega))
        have hm : min ((bn[0]'(by clear * - hM4 hbnl; omega)).deg - 2) ((cn[0]'(by clear * - hM4 hcnl; omega)).deg - 2) ∈
            ((bn.map (fun it => it.deg - 2)).zip (cn.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) :=
          List.mem_iff_getElem.mpr ⟨0, by simp [hbnl, hcnl]; clear * - hM4; omega, by simp⟩
        have := List.le_sum_of_mem hm; clear * - this hD_eq hbn0_ge4 hc0 hyc4; omega
      have hsr_eq2 : sr = 2 := by clear * - hsr'_1 hyc_eq3 hsr_ge_yc; omega
      have hcn0_eq3 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = 3 := by
        by_contra hne
        have hcn0_4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by clear * - hcn0 hne; omega
        have hm : min ((bn[0]'(by clear * - hM4 hbnl; omega)).deg - 2) ((cn[0]'(by clear * - hM4 hcnl; omega)).deg - 2) ∈
            ((bn.map (fun it => it.deg - 2)).zip (cn.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) :=
          List.mem_iff_getElem.mpr ⟨0, by simp [hbnl, hcnl]; clear * - hM4; omega, by simp⟩
        have := List.le_sum_of_mem hm; clear * - this hD_eq hbn0_ge4 hcn0_4; omega
      have hbn1_eq2 : (bn[1]'(by clear * - hM4 hbnl; omega)).deg = 2 := by
        by_contra hne
        have hbn1_3 : 3 ≤ (bn[1]'(by clear * - hM4 hbnl; omega)).deg := by
          have := (hbn_all _ (List.getElem_mem (n := 1) (by clear * - hM4 hbnl; omega))).1; clear * - this hne; omega
        have hc0 := hcn_lb _ (List.getElem_mem (n := 0) (by clear * - hM4 hcnl; omega))
        have hc1' := hcn_lb _ (List.getElem_mem (n := 1) (by clear * - hM4 hcnl; omega))
        have hof : (((bn.map (fun it => it.deg - 2)).zip (cn.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin (M - 1), min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl, hcnl]); intro i hi _; simp
        rw [hof] at hD_eq
        have hle := Finset.sum_le_sum_of_subset
          (f := fun i : Fin (M - 1) => min ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) ((cn[i.val]'(by clear * - i hcnl; omega)).deg - 2))
          (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩} : Finset (Fin (M - 1))))
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle
        dsimp only at hle; clear * - hle hD_eq hbn0_ge4 hbn1_3 hc0 hc1' hyc_eq3; omega
      have hbn0_eq_c1 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 + c₁ := by
        have hrest0 : ∀ i (hi : i < M - 1), 1 ≤ i → (bn[i]'(by clear * - hi hbnl; omega)).deg - 2 = 0 := fun i hi hi1 => by
          have hle : (bn[i]'(by clear * - hi hbnl; omega)).deg ≤ 2 := by
            by_cases he : i = 1; subst he; exact le_of_eq hbn1_eq2
            exact le_trans (list_pairwise_ge_getElem hbn_pw (i := 1) (j := i) (by clear * - hi1 he; omega) (by clear * - hi hbnl; omega)) (le_of_eq hbn1_eq2)
          clear * - hle; omega
        have hsum_0 : (bn.map (fun it => it.deg - 2)).sum = (bn[0]'(by clear * - hM4 hbnl; omega)).deg - 2 := by
          have hof : (bn.map (fun it => it.deg - 2)).sum = ∑ i : Fin (M - 1), ((bn[i.val]'(by clear * - i hbnl; omega)).deg - 2) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbnl]); intro i hi _; simp
          rw [hof, Finset.sum_eq_single ⟨0, by clear * - hM4; omega⟩
            (fun i _ hne => hrest0 i.val i.isLt (by have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega)) (by simp)]
        clear * - hsum_0 hsb_n hc1; omega
      have hbn0_ge5 : 5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by clear * - hbn0_eq_c1 hc1; omega
      have hb0_ge6 : 6 ≤ b0.deg := by
        have hbf1_2 : ∀ it ∈ bf, it = b0 ∨ it.deg = 2 := by
          have hms_b : (bj ::ₘ (bn : Multiset S5Item)) = (b0' ::ₘ (bf.tail : Multiset S5Item)) := by
            have hcons : bf = b0 :: bf.tail := by cases hB : bf with | nil => simp [hB] at hbfl; omega | cons a tl => dsimp only [b0]; simp [hB]
            have h1 : (bf : Multiset S5Item) = b0 ::ₘ (bf.tail : Multiset S5Item) := by rw [hcons]; rfl
            have h2 := hbn_eq; rw [h1] at h2; rw [Multiset.cons_swap, Multiset.cons_swap b0' b0] at h2
            exact (Multiset.cons_inj_right b0).mp h2
          intro it hit
          have hcons : bf = b0 :: bf.tail := by cases hB : bf with | nil => simp [hB] at hbfl; omega | cons a tl => dsimp only [b0]; simp [hB]
          rw [hcons] at hit; rcases List.mem_cons.mp hit with rfl | htl
          · exact Or.inl rfl
          · right
            have hm2 : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by rw [hms_b]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr htl)
            rcases Multiset.mem_cons.mp hm2 with rfl | hbn_m
            · exact hxb_eq2
            · rcases List.getElem_of_mem (Multiset.mem_coe.mp hbn_m) with ⟨k, hk, rfl⟩
              cases k with
              | zero =>
                exfalso
                have hsb_orig := list_sum_sub2_items bf (fun z hz => (hbf_all z hz).1)
                have hlt_b0 : b0'.deg < b0.deg := by dsimp only [b0', b0, bj, cj, xb, yc] at hlt_xy hbf0_gt hxb_eq2 hyc_eq3 ⊢; clear * - hlt_xy hbf0_gt hxb_eq2 hyc_eq3; omega
                have h2_mem : b0' ∈ bn := hb0'_in
                rcases List.getElem_of_mem h2_mem with ⟨r, hr, hr_eq⟩
                cases r with
                | zero =>
                  have h1_lt : b0'.deg = (bn[0]'(by clear * - hM4 hbnl; omega)).deg := congrArg S5Item.deg hr_eq.symm
                  have hb0'_in_tl : b0' ∈ bf.tail := by rw [← hr_eq]; exact htl
                  have hbn_sum_ge : b0'.deg - 2 + (b0.deg - 2) ≤ (bf.map (fun z => z.deg - 2)).sum := by
                    have h1 : (bf.map (fun z => z.deg - 2)).sum = (b0.deg - 2) + (bf.tail.map (fun z => z.deg - 2)).sum := by
                      rw [hcons]; simp
                    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun z : S5Item => z.deg - 2) hb0'_in_tl)
                    clear * - h1 h2; omega
                  clear * - hbn_sum_ge hsb_orig hs1 hbfl hsr_eq2 hbn0_eq_c1 h1_lt hlt_b0; omega
                | succ m =>
                  have hle1 : (bn[m + 1]'hr).deg ≤ 2 := by
                    by_cases hm0 : m = 0; subst hm0; exact le_of_eq hbn1_eq2
                    exact le_trans (list_pairwise_ge_getElem hbn_pw (i := 1) (j := m + 1) (by clear * - hm0; omega) hr) (le_of_eq hbn1_eq2)
                  rw [hr_eq] at hle1; clear * - hle1 hb0'_deg3 hxb_eq2; omega
              | succ m =>
                have hle : (bn[m + 1]'hk).deg ≤ 2 := by
                  by_cases hm0 : m = 0; subst hm0; exact le_of_eq hbn1_eq2
                  exact le_trans (list_pairwise_ge_getElem hbn_pw (i := 1) (j := m + 1) (by clear * - hm0; omega) hk) (le_of_eq hbn1_eq2)
                have hge := (hbn_all _ (List.getElem_mem hk)).1; clear * - hle hge; omega
        have hbn0_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = b0'.deg := by
          have hm : bn[0]'(by clear * - hM4 hbnl; omega) ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [List.getElem_mem]
          rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with heq | hcur
          · exact congrArg S5Item.deg heq
          · rcases hbf1_2 _ (Multiset.mem_coe.mp hcur) with heq | h2
            · exfalso
              have hms_b : (bj ::ₘ (bn : Multiset S5Item)) = (b0' ::ₘ (bf.tail : Multiset S5Item)) := by
                have hcons : bf = b0 :: bf.tail := by cases hB : bf with | nil => simp [hB] at hbfl; omega | cons a tl => dsimp only [b0]; simp [hB]
                have h1 : (bf : Multiset S5Item) = b0 ::ₘ (bf.tail : Multiset S5Item) := by rw [hcons]; rfl
                have h2 := hbn_eq; rw [h1] at h2; rw [Multiset.cons_swap, Multiset.cons_swap b0' b0] at h2
                exact (Multiset.cons_inj_right b0).mp h2
              have hm2 : bn[0]'(by clear * - hM4 hbnl; omega) ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [List.getElem_mem]
              rw [hms_b] at hm2; rcases Multiset.mem_cons.mp hm2 with h0 | htl
              · have := congrArg S5Item.deg h0; rw [heq] at this; dsimp only [b0', b0, bj, cj, xb, yc] at this hbf0_gt hxb_eq2 hyc_eq3; clear * - this hbf0_gt hxb_eq2 hyc_eq3; omega
              · have hsum_bf := list_sum_sub2_items bf (fun z hz => (hbf_all z hz).1)
                have hcons : bf = b0 :: bf.tail := by cases hB : bf with | nil => simp [hB] at hbfl; omega | cons a tl => dsimp only [b0]; simp [hB]
                have h1 : (bf.map (fun z => z.deg - 2)).sum = (b0.deg - 2) + (bf.tail.map (fun z => z.deg - 2)).sum := by
                  rw [hcons]; simp
                have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun z : S5Item => z.deg - 2) (Multiset.mem_coe.mp htl))
                rw [heq] at h2; have hdeg_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = b0.deg := congrArg S5Item.deg heq
                clear * - hsum_bf h1 h2 hs1 hbfl hsr_eq2 hbn0_eq_c1 hdeg_eq; omega
            · exfalso; clear * - h2 hbn0; omega
        dsimp only [b0', b0, bj, cj, xb, yc] at hbn0_eq hxb_eq2 hyc_eq3 ⊢; clear * - hbn0_eq hbn0_ge5 hxb_eq2 hyc_eq3; omega
      have hbn2_clean : ∀ z ∈ bn, z.deg = 2 → z.ops = [] := fun z hz hz2 => by
        have hm : z ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [hz]
        rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
        · exfalso; clear * - hz2 hb0'_deg3 hxb_eq2; omega
        · by_contra hne; have := hbf_gap z (Multiset.mem_coe.mp hcur) hne
          dsimp only [b0, yc] at hb0_ge6 hyc_eq3; clear * - this hz2 hyc_eq3 hb0_ge6; omega
      have hbn_sym : ∀ it ∈ bn, s5OpsSym it.ops := fun it hit => by
        have hm : it ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
        · exact ⟨⟨hb_att_p.1 bj (List.getElem_mem _), hc_att_p.1 cj (List.getElem_mem _)⟩, hb_att_p.1 b0 (List.getElem_mem _)⟩
        · exact hb_att_p.1 it (Multiset.mem_coe.mp hcur)
      have hbn_ops : ∀ it ∈ bn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ 2 := fun it hit q hq => by
        have hm : it ∈ (bj ::ₘ b0 ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hcur
        · rcases List.mem_cons.mp hq with rfl | hqr
          · clear * - hop_df; omega
          · have := hbf_op1 b0 (List.getElem_mem _) q hqr; clear * - this; omega
        · have := hbf_op1 it (Multiset.mem_coe.mp hcur) q hq; clear * - this; omega
      have hcn_att : ∀ it ∈ cn, ∀ q ∈ it.ops, ∃ x, q = S5Op.attachW x [] := fun it hit q hq => by
        have hm : it ∈ (cj ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_eq] at hm; exact hcf_att it (Multiset.mem_coe.mp hm) q hq
      have hcn_u1 : s5ItemsU1 cn = s5ItemsU1 cf := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hcn_eq
        have hcj_u1 : cj.u1 = 0 := by dsimp only [cj, S5Item.u1, s5ItemU1]; rw [hc_tail_nil]; rfl
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hcj_u1, zero_add] at h1
        exact h1
      have hsr'_1' : sr - ((cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg - 2) = 1 := hsr'_1
      rw [hsr'_1'] at hs1' hds' hsrc' hsrb'
      rcases s5_F3A_E1_b1_eq2_close (d := d) (by clear * - hM5; omega) hp2 hpq hq3 hqt
          hb1 hc1 bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hcn0
          hbn_sym hbn_ops hcn_att hbn2_clean
          (fun z hz hz2 => by exfalso; have := hcn_lb z hz; clear * - this hz2 hyc_eq3; omega)
          hs1' hs2' (by clear * - hsum_f hdf' hM4; omega) hsrc' hsrb'
          (by rw [hcn_u1]; clear * - hub_c hsr_eq2 hM5; omega) hbn1_eq2
          (by clear * - hbn0_ge5 hcn0_eq3; omega) (by clear * - hd hds'; omega) with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩
  · have hxy_eq : xb = yc := by clear * - hxy hlt_xy; omega
    by_cases hxb3 : 3 ≤ xb
    · exfalso
      have hD_ge : M * (xb - 2) ≤ s5DcapAll bf cf + 1 := by
        rw [s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0]
        have h1 := list_length_mul_le_sum (L := ((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2))
          (a := xb - 2) (fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            simp only [List.getElem_map, List.getElem_zip]
            have hb := hbf_lb _ (List.getElem_mem (n := i) (by simp [hbfl, hcfl] at hi; clear * - hi hbfl; omega))
            have hc := hcf_lb _ (List.getElem_mem (n := i) (by simp [hbfl, hcfl] at hi; clear * - hi hcfl; omega))
            clear * - hb hc hxy_eq; omega)
        simp [hbfl, hcfl] at h1; exact h1
      have h4 : 4 * (xb - 2) ≤ M * (xb - 2) := Nat.mul_le_mul_right _ hM4
      clear * - hD_ge h4 hover hsr_lt hxy_eq hxb3; omega
    · have hxb_eq2 : xb = 2 := by clear * - hxb2 hxb3; omega
      have hyc_eq2 : yc = 2 := by clear * - hxb_eq2 hxy_eq; omega
      have hsr_eq1 : sr = 1 := by clear * - hsr_lt hover hxb_eq2 hyc_eq2; omega
      have hdcap_0 : s5DcapAll bf cf = 0 := by clear * - hover hsr_eq1; omega
      have hD_eq1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
      rw [hdcap_0] at hD_eq1
      have hmin1_0 : min ((bf[1]'(by clear * - hM4 hbfl; omega)).deg - 2) ((cf[1]'(by clear * - hM4 hcfl; omega)).deg - 2) = 0 := by
        have hof : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
        rw [hof] at hD_eq1
        have hle := Finset.sum_le_sum_of_subset
          (f := fun i : Fin M => min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2))
          (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨1, by clear * - hM4; omega⟩} : Finset (Fin M)))
        rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle
        dsimp only at hle; clear * - hle hD_eq1 hbf0 hcf0; omega
      have hmin0_1 : min ((bf[0]'(by clear * - hM4 hbfl; omega)).deg - 2) ((cf[0]'(by clear * - hM4 hcfl; omega)).deg - 2) = 1 := by
        have h0m : min ((bf[0]'(by clear * - hM4 hbfl; omega)).deg - 2) ((cf[0]'(by clear * - hM4 hcfl; omega)).deg - 2) ∈
            ((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2) :=
          List.mem_iff_getElem.mpr ⟨0, by simp [hbfl, hcfl]; clear * - hM4; omega, by simp⟩
        have hle := List.le_sum_of_mem h0m
        clear * - hle hD_eq1 hbf0 hcf0; omega
      by_cases hb1_eq2 : (bf[1]'(by clear * - hM4 hbfl; omega)).deg = 2
      · have hbf0_eq : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 4 + c₁ := by
          have h1 := list_sum_sub2_items bf (fun it hit => (hbf_all it hit).1)
          have hof : (bf.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
          rw [Finset.sum_eq_single ⟨0, by clear * - hM4; omega⟩ (fun i _ hne => by
            have hi1 : 1 ≤ i.val := by have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega
            have hle : (bf[i.val]'(by clear * - i hbfl; omega)).deg ≤ 2 := by
              by_cases he : i.val = 1
              · simp only [he, hb1_eq2]; exact le_rfl
              · exact le_trans (list_pairwise_ge_getElem hbpw (i := 1) (j := i.val) (by clear * - hi1 he; omega) (by clear * - i hbfl; omega)) (le_of_eq hb1_eq2)
            clear * - hle; omega) (by simp)] at hof
          dsimp only at hof; clear * - h1 hof hs1 hsr_eq1 hbfl; omega
        rw [hsr_eq1]
        exact s5_F3A_E1_b1_eq2_close hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
          hbflex hcflex hbf_all hcf_all hbf0 hcf0 hb_att_p.1
          (fun it hit q hq => by have := hbf_op1 it hit q hq; clear * - this; omega)
          hcf_att (fun z hz hz2 => by by_contra hne; have := hbf_gap z hz hne; dsimp only [yc] at hyc_eq2; clear * - this hz2 hyc_eq2 hbf0_eq hc1; omega)
          hcf_d2 (by simpa [hsr_eq1] using hs1) hs2 hsum_f (by simpa [hsr_eq1] using hsrc)
          (by simpa [hsr_eq1] using hsrb) (by simpa [hsr_eq1] using hub_c) hb1_eq2 hmin0_1
          (by simpa [hsr_eq1] using hd)
      · have hc1_eq2 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by
          have hb1_3 : 3 ≤ (bf[1]'(by clear * - hM4 hbfl; omega)).deg := by
            have := (hbf_all _ (List.getElem_mem (n := 1) (by clear * - hM4 hbfl; omega))).1; clear * - this hb1_eq2; omega
          have hc1_2 := (hcf_all _ (List.getElem_mem (n := 1) (by clear * - hM4 hcfl; omega))).1
          clear * - hmin1_0 hb1_3 hc1_2; omega
        have hcf0_eq : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 4 + b₁ := by
          have h1 := list_sum_sub2_items cf (fun it hit => (hcf_all it hit).1)
          have hof : (cf.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp
          rw [Finset.sum_eq_single ⟨0, by clear * - hM4; omega⟩ (fun i _ hne => by
            have hi1 : 1 ≤ i.val := by have : i.val ≠ 0 := fun h => hne (Fin.ext h); omega
            have hle : (cf[i.val]'(by clear * - i hcfl; omega)).deg ≤ 2 := by
              by_cases he : i.val = 1
              · simp only [he, hc1_eq2]; exact le_rfl
              · exact le_trans (list_pairwise_ge_getElem hcpw (i := 1) (j := i.val) (by clear * - hi1 he; omega) (by clear * - i hcfl; omega)) (le_of_eq hc1_eq2)
            clear * - hle; omega) (by simp)] at hof
          dsimp only at hof; clear * - h1 hof hs1 hs2 hsr_eq1 hcfl; omega
        have hb_sym := hb_att_p.1; have hc_sym := hc_att_p.1
        rcases s5ItemsFlip_agg bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, _, _, _, _⟩
        rcases s5ItemsFlip_agg cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, _, _, _⟩
        apply s5_F3A_flip_sol bf cf hb_sym hc_sym
        rw [hsr_eq1]
        exact s5_F3A_E1_b1_eq2_close hM4 hp2 hpq hq3 hqt hc1 hb1
          (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
          (s5_flip_lex_pw cf hcflex hc_sym) (s5_flip_lex_pw bf hbflex hb_sym)
          (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hcf_all a ha))
          (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hbf_all a ha))
          (by simp [s5ItemFlip]; exact hcf0) (by simp [s5ItemFlip]; exact hbf0)
          (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5OpFlip_sym (s5OpsNodes a.ops)).2 a.ops le_rfl (hc_sym a ha))
          (fun it hit q hq => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; rcases (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 q hq with ⟨p, hp, _, hpeq⟩; rw [hpeq]; have := hcf_op1 a ha p hp; clear * - this; omega)
          (fun it hit op hop => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; rcases (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩; rcases hbf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
          (fun z hz hz2 => by rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; have hpa := s5ItemFlip_props a (hc_sym a ha); rw [hpa.1] at hz2; exact hpa.2.2.2.2.2.2.2.2.1.mpr (by by_contra hne; have := hcf_gap a ha hne; dsimp only [xb] at hxb_eq2; clear * - this hz2 hxb_eq2 hcf0_eq hb1; omega))
          (s5_flip_d2_inv bf hb_sym hbf_d2)
          (by rw [hfl_cdg]; clear * - hs1 hs2 hsr_eq1; omega)
          (by rw [hfl_cdg, hfl_bdg]; clear * - hs2; omega)
          (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f; omega)
          (by simpa [hsr_eq1] using hsrb) (by simpa [hsr_eq1] using hsrc)
          (by rw [hfl_bu1]; simpa [hsr_eq1] using hub_b)
          (by simp [s5ItemFlip, hc1_eq2])
          (by simp only [List.getElem_map, s5ItemFlip]; clear * - hmin0_1; omega)
          (by rw [hfl_cds, hfl_bds]; clear * - hd hsr_eq1; omega)


private lemma s5_F3A_E1_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [])
    (hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [])
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1)
    (hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 bf ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hb_tail_nil : (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).ops = [])
    (hc_tail_nil : (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).ops = [])
    (hsr_lt : sr < (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg - 2)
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
  by_cases hxy : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ≤ (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  · exact s5_F3A_E1_ordered hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_att hcf_att hbf_gap hcf_gap hbf_d2 hcf_d2 hone2f
      hs1 hs2 hsum_f hsrc hsrb hub_b hub_c hb_tail_nil hc_tail_nil hxy hsr_lt hover hd
  · have hb_sym := (s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop))).1
    have hc_sym := (s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop))).1
    rcases s5ItemsFlip_agg bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, _, _, _, _⟩
    rcases s5ItemsFlip_agg cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, _, _, _⟩
    apply s5_F3A_flip_sol bf cf hb_sym hc_sym
    have hdcap_fl : s5DcapAll (cf.map s5ItemFlip) (bf.map s5ItemFlip) = s5DcapAll bf cf := by
      have h1 := s5DcapAll_add_one_eq (M := M) (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by clear * - hM4; omega)
        (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl]) (by simp [s5ItemFlip]; exact hcf0) (by simp [s5ItemFlip]; exact hbf0)
      have h2 := s5DcapAll_add_one_eq (M := M) cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
      have h3 := s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
      have hmb : (bf.map s5ItemFlip).map (fun it => it.deg - 2) = bf.map (fun it => it.deg - 2) := by
        simp [List.map_map, Function.comp, s5ItemFlip]
      have hmc : (cf.map s5ItemFlip).map (fun it => it.deg - 2) = cf.map (fun it => it.deg - 2) := by
        simp [List.map_map, Function.comp, s5ItemFlip]
      rw [hmb, hmc] at h1; clear * - h1 h2 h3; omega
    exact s5_F3A_E1_ordered hM4 hp2 hpq hq3 hqt hc1 hb1
      (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
      (s5_flip_lex_pw cf hcflex hc_sym) (s5_flip_lex_pw bf hbflex hb_sym)
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hcf_all a ha))
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hbf_all a ha))
      (by simp [s5ItemFlip]; exact hcf0) (by simp [s5ItemFlip]; exact hbf0)
      (fun it hit op hop => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; rcases (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩; rcases hcf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
      (fun it hit op hop => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; rcases (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨p, hp, rfl, _⟩; rcases hbf_att a ha p hp with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
      (fun it hit hne => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; have hpa := s5ItemFlip_props a (hc_sym a ha); simp only [List.getElem_map, s5ItemFlip]; exact hcf_gap a ha (fun h => hne (hpa.2.2.2.2.2.2.2.2.1.mpr h)))
      (fun it hit hne => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; have hpa := s5ItemFlip_props a (hb_sym a ha); simp only [List.getElem_map, s5ItemFlip]; exact hbf_gap a ha (fun h => hne (hpa.2.2.2.2.2.2.2.2.1.mpr h)))
      (s5_flip_d2_inv cf hc_sym hcf_d2) (s5_flip_d2_inv bf hb_sym hbf_d2)
      (by rcases hone2f with hb_c2 | hc_c2
          · right; intro z hz hz2; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hb_c2 a ha hz2)
          · left; intro z hz hz2; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.1.mpr (hc_c2 a ha hz2))
      (by rw [hfl_cdg]; clear * - hs1 hs2; omega) (by rw [hfl_cdg, hfl_bdg]; clear * - hs2; omega)
      (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f; omega) hsrb hsrc
      (by rw [hfl_cu1]; exact hub_c) (by rw [hfl_bu1]; exact hub_b)
      (by simp only [List.getElem_map]; exact (s5ItemFlip_props _ (hc_sym _ (List.getElem_mem _))).2.2.2.2.2.2.2.2.1.mpr hc_tail_nil)
      (by simp only [List.getElem_map]; exact (s5ItemFlip_props _ (hb_sym _ (List.getElem_mem _))).2.2.2.2.2.2.2.2.1.mpr hb_tail_nil)
      (by simp only [List.getElem_map, s5ItemFlip]; clear * - hxy; omega)
      (by simp only [List.getElem_map, s5ItemFlip]; clear * - hsr_lt; omega)
      (by rw [hdcap_fl]; exact hover) (by rw [hfl_cds, hfl_bds]; clear * - hd; omega)


/-! ###### Part 5g.4c: `F3-A` `EQ4` (`b[0] = c[0] = 4 ∧ xb = yc = 2`) Finisher -/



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

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hxy hone2 h5b h5c hbc_g hcb_g hcase
  have : Fact H1 := ⟨hH1⟩
  have : Fact H2 := ⟨hH2⟩
  have : Fact H3 := ⟨hH3⟩
  have : Fact H4 := ⟨hH4⟩
  set M := bF.length
  let bf := bF.map (f3aFlatToItem true)
  let cf := cF.map (f3aFlatToItem false)
  rcases f3aFlatToItems_agg true bF with ⟨hbfl, hbfdeg, hbfdf, hbfu1, hbfds, hbfw, _⟩
  rcases f3aFlatToItems_agg false cF with ⟨hcfl0, hcfdeg, hcfdf, hcfu1, hcfds, _, hcfc⟩
  rcases hbfw rfl with ⟨hbfwms, hbfbext0, hbfcext⟩
  rcases hcfc rfl with ⟨hcfcms, hcfbext, hcfcext0⟩
  have hcfl : cf.length = M := by rw [hcfl0, hcFl]
  have hM3 : 3 ≤ M := by clear * - hM4; omega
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
  have hbf0 : 3 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg := by rw [hbH_eq] at hbH3; simpa [bf, f3aFlatToItem] using hbH3
  have hcf0 : 3 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg := by rw [hcH_eq] at hcH3; simpa [cf, f3aFlatToItem] using hcH3
  have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    simpa using (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop
  have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    simpa using (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop
  have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred_ge4 hcfl hM4)).deg := by
    intro it hit hne; rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred_ge4 hbfl hM4)).deg := by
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
  have hone2f : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨ (∀ z ∈ cf, z.deg = 2 → z.ops = []) := by
    rcases hone2 with hb0 | hc0
    · exact Or.inl (f3a_n2_zero_of_flat true bF hb0)
    · exact Or.inr (f3a_n2_zero_of_flat false cF hc0)
  have h5_d2b : 5 ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg →
      3 + sr + 2 * (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + b₁ := fun h5 => by
    rw [f3a_countP_flat_eq true bF]; exact h5b (by rw [hbH_eq]; simpa [bf, f3aFlatToItem] using h5)
  have h5_d2c : 5 ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg →
      3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁ := fun h5 => by
    rw [f3a_countP_flat_eq false cF]; exact h5c (by rw [hcH_eq]; simpa [cf, f3aFlatToItem] using h5)
  have hbc_d2g : (∃ z ∈ bf, z.deg = 2 ∧ z.ops ≠ []) →
      ∀ w ∈ cf, w.ops ≠ [] → (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ w.deg + 1 ∨
        (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg := fun hex w hw hwne => by
    rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hwne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hbc_g (f3a_n2_pos_of_flat true bF hex) r hr hrne
    rw [hbH_eq, hcH_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hcb_d2g : (∃ z ∈ cf, z.deg = 2 ∧ z.ops ≠ []) →
      ∀ w ∈ bf, w.ops ≠ [] → (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ w.deg + 1 ∨
        (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg := fun hex w hw hwne => by
    rcases List.mem_map.mp hw with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hwne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hcb_g (f3a_n2_pos_of_flat false cF hex) r hr hrne
    rw [hbH_eq, hcH_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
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
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hcase with ⟨hbn, hcn⟩ | ⟨hbn, hcn, hsr_lt⟩
    · refine s5_F3A_both_dirty_finish hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all
        hbf0 hcf0 hbf_att hcf_att hbf_gap hcf_gap hbf_d2 hcf_d2 hone2f h5_d2b h5_d2c hbc_d2g hcb_d2g
        hs1' hs2' hsumf' hsrc' hsrb' hub_b' hub_c' ?_ ?_ hover' rfl
      · rw [hbL_eq] at hbn; intro h0
        exact hbn ((f3aFlatToItem_props true _).2.1.mp (by simpa [bf] using h0))
      · rw [hcL_eq] at hcn; intro h0
        exact hcn ((f3aFlatToItem_props false _).2.1.mp (by simpa [cf] using h0))
    · refine s5_F3A_E1_finish hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all
        hbf0 hcf0 hbf_att hcf_att hbf_gap hcf_gap hbf_d2 hcf_d2 hone2f
        hs1' hs2' hsumf' hsrc' hsrb' hub_b' hub_c' ?_ ?_ ?_ hover' rfl
      · rw [hbL_eq] at hbn; simp [bf, f3aFlatToItem, hbn]
      · rw [hcL_eq] at hcn; simp [cf, f3aFlatToItem, hcn]
      · rw [hbL_eq, hcL_eq] at hsr_lt; simpa [bf, cf, f3aFlatToItem] using hsr_lt
  rw [hbfds, hcfds, hbfwms, hbfbext0, add_zero, hcfbext, hcfcms, hbfcext, hcfcext0, add_zero] at hres
  exact hres


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
