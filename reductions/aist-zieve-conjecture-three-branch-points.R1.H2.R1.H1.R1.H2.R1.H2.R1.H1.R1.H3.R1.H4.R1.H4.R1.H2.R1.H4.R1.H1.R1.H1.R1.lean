import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H1.R1.H1 (drain_clean) Universal Reduction

Reduces the F3-A ge5 drain_clean branch to the four universal F3-A terminal leaves (HI, DM2, DMGE3, THETA).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1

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


private lemma s5g_lt0_ge2 {M n : ℕ} (h1 : n = M) (h2 : 2 ≤ M) : 0 < n := by omega

private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


private lemma s5_sr_lt_dcap_of_ge {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM2 : 2 ≤ M) (hblen : b.length = M) (hclen : c.length = M)
    (hc2 : ∀ it ∈ c, 2 ≤ it.deg) (hb0 : 3 ≤ (b[0]'(s5g_lt0_ge2 hblen hM2)).deg)
    (hc0 : 3 ≤ ((c)[0]'(s5g_lt0_ge2 hclen hM2)).deg) (hb1 : 1 ≤ b₁)
    (hsum1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hge : ∀ i (hi : i < M), ((c)[i]'(hclen.symm ▸ hi)).deg ≤ (b[i]'(hblen.symm ▸ hi)).deg) :
    sr < s5DcapAll b c := by
  have h1 := s5DcapAll_add_one_eq b c (by clear * - hM2; omega) hblen hclen hb0 hc0
  have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum = (c.map (fun it => it.deg - 2)).sum := by
    congr 1
    apply List.ext_getElem (by simp [hblen, hclen])
    intro i hi _
    simp only [List.getElem_map, List.getElem_zip]
    have h := hge i (by simp [hblen, hclen] at hi; exact hi)
    clear * - h; omega
  have hsub := list_sum_sub2_items c hc2
  clear * - h1 hzip hsub hclen hsum1 hsum2 hb1; omega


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


private lemma list_filter_sum_le {α : Type*} {L : List α} {f : α → ℕ} {p : α → Bool} :
    ((L.filter p).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; omega
    · omega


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


private lemma s5_pairC_c0_dF_mono {M hc jc diff : ℕ} (c cn : List S5Item) (op : S5Op)
    (hM4 : 4 ≤ M) (hcl : c.length = M) (hcnl : cn.length = M - 1)
    (hclex : List.Pairwise s5LexItems c) (hcnlex : List.Pairwise s5LexItems cn)
    (hhcM : hc < M) (hjcM : jc < M)
    (hhc_deg : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hhc_max : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg → i ≤ hc)
    (hjc_lt : ((c)[jc]'(by clear * - hjcM hcl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hdiff_pos : 1 ≤ diff)
    (hcn_eq : (((c)[jc]'(by clear * - hjcM hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - diff, op :: ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
    (hc0'_in : ⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - diff, op :: ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ∈ cn)
    (hcn0_le_d1 : hc = 0 → (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg - diff) :
    ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF := by
  let D := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
  let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
  let c0' : S5Item := ⟨c0.deg - diff, op :: c0.ops⟩
  have _ := hhc_max
  have hc0_deg : c0.deg = D := hhc_deg
  have hcj_lt : cj.deg < D := hjc_lt
  have hcpw := s5Lex_to_deg_pw hclex
  have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
    have hm : it ∈ (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
    rw [hcn_eq] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin
    · exact Or.inl rfl
    · exact Or.inr (Multiset.mem_coe.mp hin)
  have hcn0_le : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ D := by
    rcases hcn_mem _ (List.getElem_mem _) with h | hin
    · rw [h]; dsimp only [c0']; clear * - hc0_deg; omega
    · rcases List.getElem_of_mem hin with ⟨i, hi, heq⟩
      rw [← heq]; cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
  by_cases hhc0 : hc = 0
  · have hc0'_dF : ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≤ c0'.dF := by
      have hc0_eq : c0 = (c)[0]'(by clear * - hM4 hcl; omega) := by dsimp only [c0]; congr 1
      simp only [c0', S5Item.dF, s5OpsDF, hc0_eq]; clear * -; omega
    have hdeg_le := hcn0_le_d1 hhc0
    rcases List.getElem_of_mem hc0'_in with ⟨k0, hk0, hk0_eq⟩
    cases k0 with | zero => rw [hk0_eq]; exact hc0'_dF | succ j =>
      have hrel := List.pairwise_iff_getElem.mp hcnlex 0 (j + 1) (by clear * - hM4 hcnl; omega) hk0 (by omega)
      rw [hk0_eq] at hrel; dsimp only [s5LexItems] at hrel
      change (cn[0]'(by clear * - hM4 hcnl; omega)).deg > c0'.deg ∨
        ((cn[0]'(by clear * - hM4 hcnl; omega)).deg = c0'.deg ∧ (cn[0]'(by clear * - hM4 hcnl; omega)).dF ≥ c0'.dF) at hrel
      have hc0'_deg : c0'.deg = D - diff := by dsimp only [c0']; rw [hc0_deg]
      dsimp only [D] at hc0'_deg
      clear * - hrel hdeg_le hc0'_deg hc0'_dF; omega
  · have hmem0 : (c)[0]'(by clear * - hM4 hcl; omega) ∈ cn := by
      have hcnt := congrArg (fun ms : Multiset S5Item => ms.count ((c)[0]'(by clear * - hM4 hcl; omega))) hcn_eq
      change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) =
        (c0' ::ₘ (c : Multiset S5Item)).count ((c)[0]'(by clear * - hM4 hcl; omega)) at hcnt
      have hne_cj : (c)[0]'(by clear * - hM4 hcl; omega) ≠ cj := fun h => by
        have := congrArg S5Item.deg h; dsimp only [D] at hcj_lt; clear * - this hcj_lt; omega
      have hne_c0' : (c)[0]'(by clear * - hM4 hcl; omega) ≠ c0' := fun h => by
        have := congrArg S5Item.deg h; dsimp only [c0'] at this
        have hpos_D : 0 < D := by clear * - hcj_lt; omega
        dsimp only [D] at hc0_deg hpos_D; clear * - this hc0_deg hdiff_pos hpos_D; omega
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



private lemma s5_drain_clean_k5_ge2 {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hball : ∀ it ∈ b, it.valid true) (hcall : ∀ it ∈ c, it.valid false)
    (hb0 : (b[0]'(by clear * - hM4 hbl; omega)).deg = 5)
    (hc0 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5)
    (hb_ge3 : ∀ it ∈ b, 3 ≤ it.deg)
    (hb_lt5_dirty : ∀ it ∈ b, it.deg < 5 → 1 ≤ it.dF)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hubb : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hover : s5DcapAll b c < sr) :
    2 ≤ (c.filter (fun z => decide (z.deg = 5))).length := by
  have _ := hball
  by_contra hlt2
  have hbpw := s5Lex_to_deg_pw hblex
  have hcpw := s5Lex_to_deg_pw hclex
  have hc_le5 : ∀ it ∈ c, it.deg ≤ 5 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hc0; omega
    | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0; omega
  have hb_le5 : ∀ it ∈ b, it.deg ≤ 5 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hb0; omega
    | succ j => have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hb0; omega
  have hk5_eq1 : (c.filter (fun z => decide (z.deg = 5))).length = 1 := by
    have hpos : 1 ≤ (c.filter (fun z => decide (z.deg = 5))).length :=
      List.length_pos_iff_exists_mem.mpr ⟨(c)[0]'(by clear * - hM4 hcl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hc0]⟩⟩
    clear * - hlt2 hpos; omega
  have hc_tail_le4 : ∀ i (hi : i < M), 0 < i → ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 4 := fun i hi hipos => by
    by_contra hgt4
    have h5 : ((c)[i]'(by clear * - hi hcl; omega)).deg = 5 := by
      have := hc_le5 _ (List.getElem_mem (l := c) (n := i) (by clear * - hi hcl; omega)); clear * - this hgt4; omega
    have hge2 : 2 ≤ (c.filter (fun z => decide (z.deg = 5))).length := by
      have hmap : c = (List.finRange M).map (fun j : Fin M => (c)[j.val]'(by clear * - j hcl; omega)) := by
        apply List.ext_getElem (by simp [hcl]); intro j hj _; simp
      conv_rhs => rw [hmap, List.filter_map]
      rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      have hsub : ({(⟨0, by clear * - hM4; omega⟩ : Fin M), ⟨i, hi⟩} : Finset (Fin M)) ⊆
          (List.filter ((fun z => decide (z.deg = 5)) ∘ fun j : Fin M => (c)[j.val]'(by clear * - j hcl; omega)) (List.finRange M)).toFinset := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp, decide_eq_true_eq]
        rcases hj with rfl | rfl; exact hc0; exact h5
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hipos; omega)] at hc; exact hc
    clear * - hge2 hk5_eq1; omega
  let a5 := (b.filter (fun z => decide (z.deg = 5))).length
  have hdirty_b : M - a5 ≤ s5ItemsDF b := by
    have hsp : a5 + (b.filter (fun z => decide (z.deg < 5))).length = M := by
      rw [← hbl]; dsimp only [a5]; clear * - hb_le5; induction b with
      | nil => simp
      | cons a tl ih =>
        have ha := hb_le5 a (by simp); have htl := ih (fun z hz => hb_le5 z (by simp [hz]))
        by_cases h5 : a.deg = 5
        · simp [h5]; clear * - htl; omega
        · have hlt : a.deg < 5 := by clear * - ha h5; omega
          simp [h5, hlt]; clear * - htl; omega
    have hsub := list_filter_sum_le (L := b) (f := S5Item.dF) (p := fun z => decide (z.deg < 5))
    have hlb := list_length_mul_le_sum (L := (b.filter (fun z => decide (z.deg < 5))).map S5Item.dF) (a := 1)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
        exact hb_lt5_dirty z hm.1 hm.2)
    simp only [List.length_map, mul_one] at hlb; dsimp only [s5ItemsDF]; clear * - hsp hsub hlb; omega
  have h3sr_le : 3 + sr ≤ a5 + b₁ := by clear * - hdirty_b hubb; omega
  let k4 := (c.filter (fun z => decide (z.deg = 4))).length
  let k3 := (c.filter (fun z => decide (z.deg = 3))).length
  have hcsum : (c.map (fun z => z.deg - 2)).sum = 3 + 2 * k4 + k3 := by
    have hsp : (c.map (fun z => z.deg - 2)).sum = 3 * (c.filter (fun z => decide (z.deg = 5))).length +
        2 * k4 + k3 := by
      dsimp only [k4, k3]; clear * - hcall hc_le5; induction c with
      | nil => simp
      | cons a tl ih =>
        have ha1 := (hcall a (by simp)).1; have ha5 := hc_le5 a (by simp)
        have htl := ih (fun z hz => hcall z (by simp [hz])) (fun z hz => hc_le5 z (by simp [hz]))
        rcases (show a.deg = 5 ∨ a.deg = 4 ∨ a.deg = 3 ∨ a.deg = 2 by clear * - ha1 ha5; omega) with h5 | h4 | h3 | h2
        · simp [h5]; clear * - htl; omega
        · simp [h4]; clear * - htl; omega
        · simp [h3]; clear * - htl; omega
        · simp [h2]; clear * - htl; omega
    rw [hsp, hk5_eq1]
  have hcs2 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
  have hsum_eq : 3 + 2 * k4 + k3 = 1 + sr + b₁ := by clear * - hcsum hcs2 hs1 hs2 hcl; omega
  have ha5_take : ∀ i (hi : i < M), i < a5 → (b[i]'(by clear * - hi hbl; omega)).deg = 5 := fun i hi hlt => by
    have htk := s5_list_deg_count_take hbpw hb_le5
    have hm : b[i]'(by clear * - hi hbl; omega) ∈ b.take a5 :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hbl]; exact ⟨hlt, hi⟩, by simp⟩
    rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
  have hc_ge4_take : ∀ i (hi : i < M), 0 < i → i < 1 + k4 → ((c)[i]'(by clear * - hi hcl; omega)).deg = 4 := fun i hi hipos hlt => by
    have h4l : (c.filter (fun z => decide (4 ≤ z.deg))).length = 1 + k4 := by
      have h1 : (c.filter (fun z => decide (4 ≤ z.deg))).length =
          (c.filter (fun z => decide (z.deg = 5))).length + k4 := by
        dsimp only [k4]; clear * - hc_le5; induction c with
        | nil => simp
        | cons a tl ih =>
          have ha := hc_le5 a (by simp); have htl := ih (fun z hz => hc_le5 z (by simp [hz]))
          by_cases h5 : a.deg = 5
          · simp [h5]; clear * - htl; omega
          · by_cases h4 : a.deg = 4 <;> (simp [h5, h4, show ¬ (4 ≤ a.deg) ↔ (a.deg ≠ 5 ∧ a.deg ≠ 4) by clear * - ha; omega]; clear * - htl; omega)
      rw [h1, hk5_eq1]
    have hge4 : 4 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := by
      by_contra hlt4
      have hsp : c = c.take i ++ c.drop i := (List.take_append_drop i c).symm
      have hdrop : (c.drop i).filter (fun z => decide (4 ≤ z.deg)) = [] :=
        List.filter_eq_nil_iff.mpr (fun z hz => by
          rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
          simp only [List.getElem_drop, decide_eq_true_eq]
          cases j with
          | zero => simp; clear * - hlt4; omega
          | succ r => have := list_pairwise_ge_getElem hcpw (i := i) (j := i + (r + 1)) (by omega) (by simp [hcl] at hj; clear * - hj hcl; omega); clear * - this hlt4; omega)
      have hle : (c.filter (fun z => decide (4 ≤ z.deg))).length ≤ i := by
        conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
        have := List.length_filter_le (fun z : S5Item => decide (4 ≤ z.deg)) (c.take i)
        rw [List.length_take] at this; clear * - this; omega
      clear * - hle h4l hlt; omega
    have hle4 := hc_tail_le4 i hi hipos
    clear * - hge4 hle4; omega
  have hc_ge3_take : ∀ i (hi : i < M), i < 1 + k4 + k3 → 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi hlt => by
    have h3l : (c.filter (fun z => decide (3 ≤ z.deg))).length = 1 + k4 + k3 := by
      have h1 : (c.filter (fun z => decide (3 ≤ z.deg))).length =
          (c.filter (fun z => decide (z.deg = 5))).length + k4 + k3 := by
        dsimp only [k4, k3]; clear * - hc_le5; induction c with
        | nil => simp
        | cons a tl ih =>
          have ha := hc_le5 a (by simp); have htl := ih (fun z hz => hc_le5 z (by simp [hz]))
          rcases (show a.deg = 5 ∨ a.deg = 4 ∨ a.deg = 3 ∨ a.deg ≤ 2 by clear * - ha; omega) with h5 | h4 | h3 | h2
          · simp [h5]; clear * - htl; omega
          · simp [h4]; clear * - htl; omega
          · simp [h3]; clear * - htl; omega
          · simp [show a.deg ≠ 5 by omega, show a.deg ≠ 4 by omega, show a.deg ≠ 3 by omega, show ¬ (3 ≤ a.deg) by omega]; clear * - htl; omega
      rw [h1, hk5_eq1]
    by_contra hlt3
    have hsp : c = c.take i ++ c.drop i := (List.take_append_drop i c).symm
    have hdrop : (c.drop i).filter (fun z => decide (3 ≤ z.deg)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq]
        cases j with
        | zero => simp; clear * - hlt3; omega
        | succ r => have := list_pairwise_ge_getElem hcpw (i := i) (j := i + (r + 1)) (by omega) (by simp [hcl] at hj; clear * - hj hcl; omega); clear * - this hlt3; omega)
    have hle : (c.filter (fun z => decide (3 ≤ z.deg))).length ≤ i := by
      conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
      have := List.length_filter_le (fun z : S5Item => decide (3 ≤ z.deg)) (c.take i)
      rw [List.length_take] at this; clear * - this; omega
    clear * - hle h3l hlt; omega
  have ha5_pos : 1 ≤ a5 := List.length_pos_iff_exists_mem.mpr ⟨b[0]'(by clear * - hM4 hbl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hb0]⟩⟩
  have h1k4k3_le : 1 + k4 + k3 ≤ M := by
    have h1 : (c.filter (fun z => decide (3 ≤ z.deg))).length ≤ M := by rw [← hcl]; exact List.length_filter_le _ _
    have h2 : (c.filter (fun z => decide (3 ≤ z.deg))).length = 1 + k4 + k3 := by
      have h3 : (c.filter (fun z => decide (3 ≤ z.deg))).length = (c.filter (fun z => decide (z.deg = 5))).length + k4 + k3 := by
        dsimp only [k4, k3]; clear * - hc_le5; induction c with
        | nil => simp
        | cons a tl ih =>
          have ha := hc_le5 a (by simp); have htl := ih (fun z hz => hc_le5 z (by simp [hz]))
          rcases (show a.deg = 5 ∨ a.deg = 4 ∨ a.deg = 3 ∨ a.deg ≤ 2 by clear * - ha; omega) with h5 | h4 | h3 | h2
          · simp [h5]; clear * - htl; omega
          · simp [h4]; clear * - htl; omega
          · simp [h3]; clear * - htl; omega
          · simp [show a.deg ≠ 5 by omega, show a.deg ≠ 4 by omega, show a.deg ≠ 3 by omega, show ¬ (3 ≤ a.deg) by omega]; clear * - htl; omega
      rw [h3, hk5_eq1]
    clear * - h1 h2; omega
  have hdcap_ge : 2 + (min a5 (1 + k4) - 1) + (k4 + k3) ≤ s5DcapAll b c := by
    dsimp only [s5DcapAll, s5DcapInt]
    have hhead : min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) = 2 := by
      cases hb : b with | nil => simp [hb] at hbl; omega | cons _ _ =>
      cases hc : c with | nil => simp [hc] at hcl; omega | cons _ _ =>
        simp [hb] at hb0; simp [hc] at hc0; simp [hb0, hc0]
    have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    rw [hhead, hzip]
    have hge : ∑ i : Fin (M - 1), ((if i.val + 1 < min a5 (1 + k4) then 1 else 0) + (if i.val + 1 < 1 + k4 + k3 then 1 else 0)) ≤
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) :=
      Finset.sum_le_sum (fun i _ => by
        have hbi3 := hb_ge3 _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
        by_cases h1 : i.val + 1 < min a5 (1 + k4)
        · have h2 : i.val + 1 < 1 + k4 + k3 := by clear * - h1; omega
          simp only [h1, h2, ↓reduceIte]
          have hbi5 := ha5_take (i.val + 1) (by clear * - i; omega) (by clear * - h1; omega)
          have hci4 := hc_ge4_take (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - h1; omega)
          clear * - hbi5 hci4; omega
        · by_cases h2 : i.val + 1 < 1 + k4 + k3
          · simp only [h1, h2, ↓reduceIte]
            have hci3 := hc_ge3_take (i.val + 1) (by clear * - i; omega) h2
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
    have hc1 := hcard_f (min a5 (1 + k4)) (by clear * - ha5_pos; omega) (by clear * - h1k4k3_le; omega)
    have hc2 := hcard_f (1 + k4 + k3) (by omega) h1k4k3_le
    clear * - hge hc1 hc2; omega
  clear * - hdcap_ge hover hsum_eq h3sr_le ha5_pos hb1; omega


private lemma s5_drain_clean_c4_contra {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hball : ∀ it ∈ b, it.valid true) (hcall : ∀ it ∈ c, it.valid false)
    (hb0 : 4 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 4)
    (hb_ge3 : ∀ it ∈ b, 3 ≤ it.deg)
    (hb_d3_dirty : ∀ it ∈ b, it.deg = 3 → 1 ≤ it.dF)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hubb : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hover : s5DcapAll b c < sr) : False := by
  have _ := hball
  have hbpw := s5Lex_to_deg_pw hblex
  have hcpw := s5Lex_to_deg_pw hclex
  have hcrng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 4 := fun it hit => by
    refine ⟨(hcall it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hc0; omega
    | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0; omega
  rcases s5_list_432_counts hcpw hcrng with ⟨hctot, hcsum2, hc4g, hc3g, _⟩
  let a4 := (b.filter (fun z => decide (4 ≤ z.deg))).length
  let k4 := (c.filter (fun z => decide (z.deg = 4))).length
  let k3 := (c.filter (fun z => decide (z.deg = 3))).length
  have hdirty_b : M - a4 ≤ s5ItemsDF b := by
    have hsp : a4 + (b.filter (fun z => decide (z.deg = 3))).length = M := by
      rw [← hbl]; dsimp only [a4]; clear * - hb_ge3; induction b with
      | nil => simp
      | cons a tl ih =>
        have ha := hb_ge3 a (by simp); have htl := ih (fun z hz => hb_ge3 z (by simp [hz]))
        by_cases h4 : 4 ≤ a.deg
        · have hn : a.deg ≠ 3 := by clear * - h4; omega
          simp [h4, hn]; clear * - htl; omega
        · have h3 : a.deg = 3 := by clear * - ha h4; omega
          simp [h3]; clear * - htl; omega
    have hsub := list_filter_sum_le (L := b) (f := S5Item.dF) (p := fun z => decide (z.deg = 3))
    have hlb := list_length_mul_le_sum (L := (b.filter (fun z => decide (z.deg = 3))).map S5Item.dF) (a := 1)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
        exact hb_d3_dirty z hm.1 hm.2)
    simp only [List.length_map, mul_one] at hlb; dsimp only [s5ItemsDF]; clear * - hsp hsub hlb; omega
  have h3sr_le : 3 + sr ≤ a4 + b₁ := by clear * - hdirty_b hubb; omega
  have hcs2 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
  have hsum_eq : 2 * k4 + k3 = 1 + sr + b₁ := by dsimp only [k4, k3]; clear * - hcsum2 hcs2 hs1 hs2 hcl; omega
  have ha4_pos : 1 ≤ a4 := List.length_pos_iff_exists_mem.mpr ⟨b[0]'(by clear * - hM4 hbl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hb0]⟩⟩
  have hk4_pos : 1 ≤ k4 := List.length_pos_iff_exists_mem.mpr ⟨(c)[0]'(by clear * - hM4 hcl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hc0]⟩⟩
  have ha4_take : ∀ i (hi : i < M), i < a4 → 4 ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi hlt => by
    by_contra hlt4
    have hsp : b = b.take i ++ b.drop i := (List.take_append_drop i b).symm
    have hdrop : (b.drop i).filter (fun z => decide (4 ≤ z.deg)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq]
        cases j with
        | zero => simp; clear * - hlt4; omega
        | succ r => have := list_pairwise_ge_getElem hbpw (i := i) (j := i + (r + 1)) (by omega) (by simp [hbl] at hj; clear * - hj hbl; omega); clear * - this hlt4; omega)
    have hle : a4 ≤ i := by
      dsimp only [a4]; conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
      have := List.length_filter_le (fun z : S5Item => decide (4 ≤ z.deg)) (b.take i)
      rw [List.length_take] at this; clear * - this; omega
    clear * - hle hlt; omega
  have hdcap_ge : min a4 k4 + k4 + k3 - 1 ≤ s5DcapAll b c := by
    dsimp only [s5DcapAll, s5DcapInt]
    have hhead : 1 ≤ min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) := by
      cases hb : b with | nil => simp [hb] at hbl; omega | cons _ _ =>
      cases hc : c with | nil => simp [hc] at hcl; omega | cons _ _ =>
        simp [hb] at hb0; simp [hc] at hc0; simp [hc0]; clear * - hb0; omega
    have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    rw [hzip]
    have hge : ∑ i : Fin (M - 1), ((if i.val + 1 < min a4 k4 then 1 else 0) + (if i.val + 1 < k4 + k3 then 1 else 0)) ≤
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) :=
      Finset.sum_le_sum (fun i _ => by
        have hbi3 := hb_ge3 _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
        by_cases h1 : i.val + 1 < min a4 k4
        · have h2 : i.val + 1 < k4 + k3 := by clear * - h1; omega
          simp only [h1, h2, ↓reduceIte]
          have hbi4 := ha4_take (i.val + 1) (by clear * - i; omega) (by clear * - h1; omega)
          have hci4 := hc4g (i.val + 1) (by clear * - i hcl; omega) (by clear * - h1; omega)
          clear * - hbi4 hci4; omega
        · by_cases h2 : i.val + 1 < k4 + k3
          · simp only [h1, h2, ↓reduceIte]
            have hci3 : 3 ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg := by
              by_cases h4 : i.val + 1 < k4
              · rw [hc4g (i.val + 1) (by clear * - i hcl; omega) h4]; omega
              · rw [hc3g (i.val + 1) (by clear * - i hcl; omega) (by clear * - h4; omega) h2]
            clear * - hbi3 hci3; omega
          · simp [h1, h2])
    rw [Finset.sum_add_distrib] at hge
    have hk4k3_le : k4 + k3 ≤ M := by dsimp only [k4, k3]; clear * - hctot hcl; omega
    have hcard_f : ∀ n, 1 ≤ n → n ≤ M → ∑ i : Fin (M - 1), (if i.val + 1 < n then 1 else 0) = n - 1 := fun n hn1 hnM => by
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < n)).card = (Finset.range (n - 1)).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi hn1; omega))
          (fun _ _ _ _ h => Fin.ext h) (fun r hr => by
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r, by clear * - hr' hnM; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hr' hn1; omega, rfl⟩)
      rw [hbij, Finset.card_range]
    have hc1 := hcard_f (min a4 k4) (by clear * - ha4_pos hk4_pos; omega) (by clear * - hk4k3_le; omega)
    have hc2 := hcard_f (k4 + k3) (by clear * - hk4_pos; omega) hk4k3_le
    clear * - hhead hge hc1 hc2 ha4_pos hk4_pos; omega
  clear * - hdcap_ge hover hsum_eq h3sr_le ha4_pos hk4_pos hb1; omega


private lemma s5_drain_clean_c5_u2_contra {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hball : ∀ it ∈ b, it.valid true) (hcall : ∀ it ∈ c, it.valid false)
    (hb0 : (b[0]'(by clear * - hM4 hbl; omega)).deg = 5)
    (hc0 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5)
    (hb_ge3 : ∀ it ∈ b, 3 ≤ it.deg)
    (hb_lt5_u2 : ∀ it ∈ b, it.deg < 5 → 2 ≤ it.dF)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hubb : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hover : s5DcapAll b c < sr) : False := by
  have _ := hc1
  have hbpw := s5Lex_to_deg_pw hblex
  have hcpw := s5Lex_to_deg_pw hclex
  have hb_le5 : ∀ it ∈ b, it.deg ≤ 5 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hb0; omega
    | succ j => have := list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hb0; omega
  have hc_le5 : ∀ it ∈ c, it.deg ≤ 5 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hc0; omega
    | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0; omega
  let a5 := (b.filter (fun z => decide (z.deg = 5))).length
  let a4 := (b.filter (fun z => decide (z.deg = 4))).length
  have hdirty_b : 2 * (M - a5) ≤ s5ItemsDF b := by
    have hsp : a5 + (b.filter (fun z => decide (z.deg < 5))).length = M := by
      rw [← hbl]; dsimp only [a5]; clear * - hb_le5; induction b with
      | nil => simp
      | cons a tl ih =>
        have ha := hb_le5 a (by simp); have htl := ih (fun z hz => hb_le5 z (by simp [hz]))
        by_cases h5 : a.deg = 5
        · simp [h5]; clear * - htl; omega
        · have hlt : a.deg < 5 := by clear * - ha h5; omega
          simp [h5, hlt]; clear * - htl; omega
    have hsub := list_filter_sum_le (L := b) (f := S5Item.dF) (p := fun z => decide (z.deg < 5))
    have hlb := list_length_mul_le_sum (L := (b.filter (fun z => decide (z.deg < 5))).map S5Item.dF) (a := 2)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
        exact hb_lt5_u2 z hm.1 hm.2)
    simp only [List.length_map] at hlb; dsimp only [s5ItemsDF]; clear * - hsp hsub hlb; omega
  have hsumB : M + 2 * a5 + a4 = 1 + sr + c₁ := by
    have h1 := list_sum_sub2_items b (fun it hit => (hball it hit).1)
    have h2 : (b.map (fun z => z.deg - 2)).sum = b.length + 2 * a5 + a4 := by
      dsimp only [a5, a4]; clear * - hb_ge3 hb_le5; induction b with
      | nil => simp
      | cons a tl ih =>
        have ha3 := hb_ge3 a (by simp); have ha5 := hb_le5 a (by simp)
        have htl := ih (fun z hz => hb_ge3 z (by simp [hz])) (fun z hz => hb_le5 z (by simp [hz]))
        rcases (show a.deg = 5 ∨ a.deg = 4 ∨ a.deg = 3 by clear * - ha3 ha5; omega) with h5 | h4 | h3
        · simp [h5]; clear * - htl; omega
        · simp [h4]; clear * - htl; omega
        · simp [h3]; clear * - htl; omega
    rw [hbl] at h2; clear * - h1 h2 hs1 hbl; omega
  let r_c := (c.filter (fun z => decide (3 ≤ z.deg))).length
  have hsumC_le : 1 + sr + b₁ ≤ 3 * r_c := by
    have h1 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
    have h2 : (c.map (fun z => z.deg - 2)).sum ≤ 3 * r_c := by
      dsimp only [r_c]; clear * - hcall hc_le5; induction c with
      | nil => simp
      | cons a tl ih =>
        have ha := (hcall a (by simp)).1; have ha5 := hc_le5 a (by simp)
        have htl := ih (fun z hz => hcall z (by simp [hz])) (fun z hz => hc_le5 z (by simp [hz]))
        by_cases h3 : 3 ≤ a.deg <;> (simp [h3]; clear * - ha ha5 htl h3; omega)
    clear * - h1 h2 hs1 hs2 hcl; omega
  have ha5_take : ∀ i (hi : i < M), i < a5 → (b[i]'(by clear * - hi hbl; omega)).deg = 5 := fun i hi hlt => by
    have htk := s5_list_deg_count_take hbpw hb_le5
    have hm : b[i]'(by clear * - hi hbl; omega) ∈ b.take a5 :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hbl]; exact ⟨hlt, hi⟩, by simp⟩
    rw [← htk] at hm; simpa using (List.mem_filter.mp hm).2
  have hrc_take : ∀ i (hi : i < M), i < r_c → 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi hlt => by
    by_contra hlt3
    have hsp : c = c.take i ++ c.drop i := (List.take_append_drop i c).symm
    have hdrop : (c.drop i).filter (fun z => decide (3 ≤ z.deg)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq]
        cases j with
        | zero => simp; clear * - hlt3; omega
        | succ r => have := list_pairwise_ge_getElem hcpw (i := i) (j := i + (r + 1)) (by omega) (by simp [hcl] at hj; clear * - hj hcl; omega); clear * - this hlt3; omega)
    have hle : r_c ≤ i := by
      dsimp only [r_c]; conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
      have := List.length_filter_le (fun z : S5Item => decide (3 ≤ z.deg)) (c.take i)
      rw [List.length_take] at this; clear * - this; omega
    clear * - hle hlt; omega
  have hrc_pos : 1 ≤ r_c := List.length_pos_iff_exists_mem.mpr ⟨(c)[0]'(by clear * - hM4 hcl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hc0]⟩⟩
  have hrc_leM : r_c ≤ M := by dsimp only [r_c]; rw [← hcl]; exact List.length_filter_le _ _
  have hdcap_ge : r_c + 1 ≤ s5DcapAll b c := by
    dsimp only [s5DcapAll, s5DcapInt]
    have hhead : min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) = 2 := by
      cases hb : b with | nil => simp [hb] at hbl; omega | cons _ _ =>
      cases hc : c with | nil => simp [hc] at hcl; omega | cons _ _ =>
        simp [hb] at hb0; simp [hc] at hc0; simp [hb0, hc0]
    have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    rw [hhead, hzip]
    have hge : ∑ i : Fin (M - 1), (if i.val + 1 < r_c then 1 else 0) ≤
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) :=
      Finset.sum_le_sum (fun i _ => by
        by_cases h1 : i.val + 1 < r_c
        · simp only [h1, ↓reduceIte]
          have hbi3 := hb_ge3 _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
          have hci3 := hrc_take (i.val + 1) (by clear * - i; omega) h1
          clear * - hbi3 hci3; omega
        · simp [h1])
    have hcard : ∑ i : Fin (M - 1), (if i.val + 1 < r_c then 1 else 0) = r_c - 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < r_c)).card = (Finset.range (r_c - 1)).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi hrc_pos; omega))
          (fun _ _ _ _ h => Fin.ext h) (fun r hr => by
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r, by clear * - hr' hrc_leM; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hr' hrc_pos; omega, rfl⟩)
      rw [hbij, Finset.card_range]
    clear * - hge hcard hrc_pos; omega
  -- Compare a5 <= r_c vs r_c < a5
  by_cases hle : a5 ≤ r_c
  · have hdiff_le : (c.map (fun z => z.deg - 2)).sum ≤ s5DcapAll b c + 1 + 2 * (r_c - a5) := by
      dsimp only [s5DcapAll, s5DcapInt]
      have hhead : min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) = 2 := by
        cases hb : b with | nil => simp [hb] at hbl; omega | cons _ _ =>
        cases hc : c with | nil => simp [hc] at hcl; omega | cons _ _ =>
          simp [hb] at hb0; simp [hc] at hc0; simp [hb0, hc0]
      have hcsum_of : (c.map (fun z => z.deg - 2)).sum = 3 + ∑ i : Fin (M - 1), (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
        rcases List.exists_cons_of_ne_nil (l := c) (by intro h; subst h; simp at hcl; omega) with ⟨a, tl, rfl⟩
        simp only [List.getElem_cons_zero] at hc0
        simp only [List.map_cons, List.sum_cons, hc0]
        congr 1; rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map]; simp only [List.length_cons] at hcl; clear * - hcl; omega); intro i hi _; simp
      have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
          ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
            (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
      rw [hhead, hzip, hcsum_of]
      have hle_sum : ∑ i : Fin (M - 1), (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) ≤
          ∑ i : Fin (M - 1), (min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
            (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) +
            (if a5 ≤ i.val + 1 ∧ i.val + 1 < r_c then 2 else 0)) :=
        Finset.sum_le_sum (fun i _ => by
          have hbi3 := hb_ge3 _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
          have hci5 := hc_le5 _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
          by_cases h1 : i.val + 1 < a5
          · have hbi5 := ha5_take (i.val + 1) (by clear * - i; omega) h1
            have hn : ¬ (a5 ≤ i.val + 1 ∧ i.val + 1 < r_c) := by clear * - h1; omega
            simp only [hn, ↓reduceIte]; clear * - hbi5 hci5; omega
          · by_cases h2 : i.val + 1 < r_c
            · have hcnd : a5 ≤ i.val + 1 ∧ i.val + 1 < r_c := ⟨by clear * - h1; omega, h2⟩
              simp only [hcnd, and_self, ↓reduceIte]
              have hci3 := hrc_take (i.val + 1) (by clear * - i; omega) h2
              clear * - hbi3 hci3 hci5; omega
            · have hn : ¬ (a5 ≤ i.val + 1 ∧ i.val + 1 < r_c) := by clear * - h2; omega
              simp only [hn, ↓reduceIte]
              have hci2 : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = 2 := by
                by_contra hne2
                have h3 : 3 ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg := by
                  have := (hcall _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))).1
                  clear * - this hne2; omega
                have hsp : c = c.take (i.val + 2) ++ c.drop (i.val + 2) := (List.take_append_drop (i.val + 2) c).symm
                have hflt : (c.take (i.val + 2)).filter (fun z => decide (3 ≤ z.deg)) = c.take (i.val + 2) :=
                  List.filter_eq_self.mpr (fun z hz => by
                    rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
                    simp only [List.getElem_take, decide_eq_true_eq]
                    by_cases hje : j = i.val + 1; subst hje; exact h3
                    have := list_pairwise_ge_getElem hcpw (i := j) (j := i.val + 1) (by simp [hcl] at hj; clear * - hj hje; omega) (by clear * - i hcl; omega)
                    clear * - this h3; omega)
                have hle_rc : i.val + 2 ≤ r_c := by
                  dsimp only [r_c]; conv_rhs => rw [hsp, List.filter_append, hflt]; rw [List.length_append]
                  simp [hcl, Nat.min_eq_left (show i.val + 2 ≤ M by clear * - i; omega)]
                clear * - hle_rc h2; omega
              clear * - hci2; omega)
      rw [Finset.sum_add_distrib] at hle_sum
      have hcard : ∑ i : Fin (M - 1), (if a5 ≤ i.val + 1 ∧ i.val + 1 < r_c then 2 else 0) = 2 * (r_c - a5) := by
        have h2 : ∑ i : Fin (M - 1), (if a5 ≤ i.val + 1 ∧ i.val + 1 < r_c then 2 else 0) =
            2 * ∑ i : Fin (M - 1), (if a5 ≤ i.val + 1 ∧ i.val + 1 < r_c then 1 else 0) := by
          rw [Finset.mul_sum]; congr 1; ext i; split_ifs <;> omega
        rw [h2, Finset.sum_boole, Nat.cast_id]
        have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => a5 ≤ i.val + 1 ∧ i.val + 1 < r_c)).card = (Finset.range (r_c - a5)).card :=
          Finset.card_bij (fun i _ => i.val + 1 - a5) (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi; omega))
            (fun i1 hi1 i2 hi2 h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; exact Fin.ext (by clear * - hi1 hi2 h; omega))
            (fun r hr => by
              have hr' := Finset.mem_range.mp hr
              have ha5_pos : 1 ≤ a5 := List.length_pos_iff_exists_mem.mpr ⟨b[0]'(by clear * - hM4 hbl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hb0]⟩⟩
              exact ⟨⟨a5 + r - 1, by clear * - hr' hrc_leM ha5_pos; omega⟩,
                by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hr' ha5_pos; omega,
                by dsimp only; clear * - ha5_pos; omega⟩)
        rw [hbij, Finset.card_range]
      clear * - hle_sum hcard; omega
    have hcs2 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
    have h_b1_le : b₁ + 1 ≤ 2 * (r_c - a5) := by clear * - hdiff_le hcs2 hs1 hs2 hcl hover; omega
    clear * - hdirty_b hubb h_b1_le hdcap_ge hover hrc_leM hle; omega
  · have hlt_r : r_c < a5 := by clear * - hle; omega
    have hle_pt : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi => by
      by_cases hir : i < r_c
      · have hbi5 := ha5_take i hi (by clear * - hir hlt_r; omega)
        have hci5 := hc_le5 _ (List.getElem_mem (l := c) (n := i) (by clear * - hi hcl; omega))
        clear * - hbi5 hci5; omega
      · have hbi3 := hb_ge3 _ (List.getElem_mem (l := b) (n := i) (by clear * - hi hbl; omega))
        have hci2 : ((c)[i]'(by clear * - hi hcl; omega)).deg = 2 := by
          by_contra hne2
          have h3 : 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := by
            have := (hcall _ (List.getElem_mem (l := c) (n := i) (by clear * - hi hcl; omega))).1
            clear * - this hne2; omega
          have hsp : c = c.take (i + 1) ++ c.drop (i + 1) := (List.take_append_drop (i + 1) c).symm
          have hflt : (c.take (i + 1)).filter (fun z => decide (3 ≤ z.deg)) = c.take (i + 1) :=
            List.filter_eq_self.mpr (fun z hz => by
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              simp only [List.getElem_take, decide_eq_true_eq]
              by_cases hje : j = i; subst hje; exact h3
              have := list_pairwise_ge_getElem hcpw (i := j) (j := i) (by simp [hcl] at hj; clear * - hj hje; omega) (by clear * - hi hcl; omega)
              clear * - this h3; omega)
          have hle_rc : i + 1 ≤ r_c := by
            dsimp only [r_c]; conv_rhs => rw [hsp, List.filter_append, hflt]; rw [List.length_append]
            simp [hcl, Nat.min_eq_left (show i + 1 ≤ M by clear * - hi; omega)]
          clear * - hle_rc hir; omega
        clear * - hbi3 hci2; omega
    have := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl (fun it hit => (hcall it hit).1)
      (by clear * - hb0; omega) (by clear * - hc0; omega) hb1 hs1 hs2 hle_pt
    clear * - this hover; omega


private lemma s5_drain_clean_cge5_contra {M sr b₁ c₁ D : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hD5 : 5 ≤ D) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hball : ∀ it ∈ b, it.valid true) (hcall : ∀ it ∈ c, it.valid false)
    (hb0 : D ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = D)
    (hb_lb : ∀ it ∈ b, (if D = 5 then 4 else D - 2) ≤ it.deg)
    (hb_ltD_dirty : ∀ it ∈ b, it.deg < D → 1 ≤ it.dF)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hubb : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hover : s5DcapAll b c < sr) : False := by
  have hbpw := s5Lex_to_deg_pw hblex
  have hcpw := s5Lex_to_deg_pw hclex
  have hc_leD : ∀ it ∈ c, it.deg ≤ D := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => clear * - hc0; omega
    | succ j => have := list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi; clear * - this hc0; omega
  let aD := (b.filter (fun z => decide (D ≤ z.deg))).length
  have haD_pos : 1 ≤ aD := List.length_pos_iff_exists_mem.mpr
    ⟨b[0]'(by clear * - hM4 hbl; omega), List.mem_filter.mpr ⟨List.getElem_mem _, by simp [hb0]⟩⟩
  have haD_leM : aD ≤ M := by dsimp only [aD]; rw [← hbl]; exact List.length_filter_le _ _
  have hdirty_b : M - aD ≤ s5ItemsDF b := by
    have hsp : aD + (b.filter (fun z => decide (z.deg < D))).length = M := by
      rw [← hbl]; dsimp only [aD]; clear * - ; induction b with
      | nil => simp
      | cons a tl ih =>
        by_cases hD : D ≤ a.deg
        · have hn : ¬ a.deg < D := by clear * - hD; omega
          simp [hD, hn]; clear * - ih; omega
        · have hlt : a.deg < D := by clear * - hD; omega
          simp [hD, hlt]; clear * - ih; omega
    have hsub := list_filter_sum_le (L := b) (f := S5Item.dF) (p := fun z => decide (z.deg < D))
    have hlb := list_length_mul_le_sum (L := (b.filter (fun z => decide (z.deg < D))).map S5Item.dF) (a := 1)
      (fun x hx => by
        rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩
        have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
        exact hb_ltD_dirty z hm.1 hm.2)
    simp only [List.length_map, mul_one] at hlb; dsimp only [s5ItemsDF]; clear * - hsp hsub hlb; omega
  have h3sr_le : 3 + sr ≤ aD + b₁ := by clear * - hdirty_b hubb; omega
  have haD_take : ∀ i (hi : i < M), i < aD → D ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi hlt => by
    by_contra hltD
    have hsp : b = b.take i ++ b.drop i := (List.take_append_drop i b).symm
    have hdrop : (b.drop i).filter (fun z => decide (D ≤ z.deg)) = [] :=
      List.filter_eq_nil_iff.mpr (fun z hz => by
        rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        simp only [List.getElem_drop, decide_eq_true_eq]
        cases j with
        | zero => simp; clear * - hltD; omega
        | succ r => have := list_pairwise_ge_getElem hbpw (i := i) (j := i + (r + 1)) (by omega) (by simp [hbl] at hj; clear * - hj hbl; omega); clear * - this hltD; omega)
    have hle : aD ≤ i := by
      dsimp only [aD]; conv_lhs => rw [hsp, List.filter_append, hdrop, List.append_nil]
      have := List.length_filter_le (fun z : S5Item => decide (D ≤ z.deg)) (b.take i)
      rw [List.length_take] at this; clear * - this; omega
    clear * - hle hlt; omega
  by_cases hc_all3 : ∀ i (hi : i < M), i < aD → 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg
  · have hhead : ((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2 + 1 ≤
        2 * min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) := by
      rcases List.exists_cons_of_ne_nil (l := b) (by intro h; subst h; simp at hbl; omega) with ⟨ba, btl, rfl⟩
      rcases List.exists_cons_of_ne_nil (l := c) (by intro h; subst h; simp at hcl; omega) with ⟨ca, ctl, rfl⟩
      simp only [List.getElem_cons_zero] at hb0 hc0
      simp only [List.headD_cons, List.getElem_cons_zero, hc0]; clear * - hb0 hD5; omega
    have hcsum_of : (c.map (fun z => z.deg - 2)).sum =
        (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) +
          ∑ i : Fin (M - 1), (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      rcases List.exists_cons_of_ne_nil (l := c) (by intro h; subst h; simp at hcl; omega) with ⟨a, tl, rfl⟩
      simp only [List.map_cons, List.sum_cons, List.getElem_cons_zero]
      congr 1; rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp only [List.length_ofFn, List.length_map]; simp only [List.length_cons] at hcl; clear * - hcl; omega); intro i hi _; simp
    have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    have hsum_ge : ∑ i : Fin (M - 1), ((((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) +
        (if i.val + 1 < aD then 1 else 0)) ≤
        ∑ i : Fin (M - 1), (2 * min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2)) :=
      Finset.sum_le_sum (fun i _ => by
        have hci_le := hc_leD _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
        by_cases h1 : i.val + 1 < aD
        · simp only [h1, ↓reduceIte]
          have hbiD := haD_take (i.val + 1) (by clear * - i; omega) h1
          have hci3 := hc_all3 (i.val + 1) (by clear * - i; omega) h1
          clear * - hbiD hci_le hci3; omega
        · simp only [h1, ↓reduceIte]
          have hbi_lb := hb_lb _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
          split_ifs at hbi_lb with hD5e <;> (clear * - hbi_lb hci_le hD5 hD5e; omega))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_ge
    have hcard : ∑ i : Fin (M - 1), (if i.val + 1 < aD then 1 else 0) = aD - 1 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < aD)).card = (Finset.range (aD - 1)).card :=
        Finset.card_bij (fun i _ => i.val) (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi haD_pos; omega))
          (fun _ _ _ _ h => Fin.ext h) (fun r hr => by
            have hr' := Finset.mem_range.mp hr
            exact ⟨⟨r, by clear * - hr' haD_leM; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hr' haD_pos; omega, rfl⟩)
      rw [hbij, Finset.card_range]
    have hcs2 := list_sum_sub2_items c (fun it hit => (hcall it hit).1)
    have h2dcap : (1 + sr + b₁) + aD ≤ 2 * s5DcapAll b c := by
      dsimp only [s5DcapAll, s5DcapInt]; rw [hzip]
      clear * - hhead hsum_ge hcard hcsum_of hcs2 hs1 hs2 hcl haD_pos; omega
    clear * - h2dcap hover h3sr_le; omega
  · push Not at hc_all3; rcases hc_all3 with ⟨i0, hi0M, hi0aD, hci0_lt3⟩
    have hci0_eq2 : ((c)[i0]'(by clear * - hi0M hcl; omega)).deg = 2 := by
      have := (hcall _ (List.getElem_mem (l := c) (n := i0) (by clear * - hi0M hcl; omega))).1
      clear * - this hci0_lt3; omega
    have hpt : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg ≤ (b[j]'(by clear * - hj hbl; omega)).deg := fun j hj => by
      by_cases hlt : j < i0
      · have hbj := haD_take j hj (by clear * - hlt hi0aD; omega)
        have hcj := hc_leD _ (List.getElem_mem (l := c) (n := j) (by clear * - hj hcl; omega))
        clear * - hbj hcj; omega
      · have hcj2 : ((c)[j]'(by clear * - hj hcl; omega)).deg ≤ 2 := by
          by_cases he : j = i0; subst he; exact le_of_eq hci0_eq2
          have := list_pairwise_ge_getElem hcpw (i := i0) (j := j) (by clear * - hlt he; omega) (by clear * - hj hcl; omega)
          clear * - this hci0_eq2; omega
        have hbj2 := (hball _ (List.getElem_mem (l := b) (n := j) (by clear * - hj hbl; omega))).1
        clear * - hcj2 hbj2; omega
    have := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl (fun it hit => (hcall it hit).1)
      (by clear * - hb0 hD5; omega) (by clear * - hc0 hD5; omega) hb1 hs1 hs2 hpt
    clear * - this hover; omega


private lemma s5_pairC_hna3_contra {M sr : ℕ} (b c bn cn : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hcall : ∀ it ∈ c, it.valid false) (hb_ge3 : ∀ it ∈ b, 3 ≤ it.deg)
    {jb hc jc : ℕ} (hjbM : jb < M) (hhcM : hc < M) (hjcM : jc < M)
    (hc0_deg : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hcj_deg : ((c)[jc]'(by clear * - hjcM hcl; omega)).deg = 2)
    (hbj_le_c0 : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hbj_sr : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr)
    (hover : s5DcapAll b c < sr)
    {c0' : S5Item} (hc0'_deg : c0'.deg = ((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2))
    (hc0'_in : c0' ∈ cn)
    (hbn_eq : (b[jb]'(by clear * - hjbM hbl; omega) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hcn_eq : (((c)[jc]'(by clear * - hjcM hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)))
    (hbn3 : ∀ it ∈ bn, it.deg = 3) (hcn3 : ∀ it ∈ cn, it.deg = 3)
    (hsr3 : sr - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2) = M - 1 - 2) : False := by
  have _ := hcnl
  let bj := b[jb]'(by clear * - hjbM hbl; omega)
  let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
  let cj := (c)[jc]'(by clear * - hjcM hcl; omega)
  change c0.deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg at hc0_deg
  change cj.deg = 2 at hcj_deg
  change bj.deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg at hbj_le_c0
  change bj.deg - 2 ≤ sr at hbj_sr
  change c0'.deg = c0.deg - (bj.deg - 2) at hc0'_deg
  change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_eq
  change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) at hcn_eq
  change sr - (bj.deg - 2) = M - 1 - 2 at hsr3
  have hbj_ge3 : 3 ≤ bj.deg := hb_ge3 _ (List.getElem_mem _)
  have hc0'_eq3 : c0'.deg = 3 := hcn3 c0' hc0'_in
  have hD_eq : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = bj.deg + 1 := by
    clear * - hc0'_eq3 hc0'_deg hc0_deg hbj_le_c0 hbj_ge3; omega
  have hb_dom : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := fun i hi => by
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hbl; omega)
  have hb_deg_all : (b[0]'(by clear * - hM4 hbl; omega)).deg = bj.deg ∧
      ∀ i (hi : i < M), 0 < i → (b[i]'(by clear * - hi hbl; omega)).deg = 3 := by
    have hms := congrArg (fun m : Multiset S5Item => m.map S5Item.deg) hbn_eq
    simp only [Multiset.map_cons, Multiset.map_coe] at hms
    have hbn_map : bn.map S5Item.deg = List.replicate (M - 1) 3 :=
      List.eq_replicate_iff.mpr ⟨by clear * - hbnl; simp [hbnl], fun x hx => by rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hbn3 a ha⟩
    rw [hbn_map] at hms
    have hsum_b : (b.map S5Item.deg).sum = bj.deg + 3 * (M - 1) := by
      have hs := congrArg Multiset.sum hms
      simp only [Multiset.sum_cons, Multiset.sum_coe, List.sum_replicate, smul_eq_mul] at hs
      clear * - hs; omega
    have hb0_ge : bj.deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := hb_dom jb hjbM
    have htail_ge : ∀ i (hi : i < M), 3 ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi =>
      hb_ge3 _ (List.getElem_mem (l := b) (n := i) (by clear * - hi hbl; omega))
    have hof : (b.map S5Item.deg).sum = (b[0]'(by clear * - hM4 hbl; omega)).deg +
        ∑ i : Fin (M - 1), (b[i.val + 1]'(by clear * - i hbl; omega)).deg := by
      have h1 : (b.map S5Item.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hbl; simp [hbl]); intro i hi _; simp
      rw [h1]
      have hsp := (Finset.add_sum_erase Finset.univ (fun i : Fin M => (b[i.val]'(by clear * - i hbl; omega)).deg)
        (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M))).symm
      rw [hsp]; congr 1
      refine Finset.sum_bij (fun i _ => (⟨i.val - 1, by clear * - i hM4; omega⟩ : Fin (M - 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun i1 hi1 i2 hi2 h => by
          have h1n : i1.val ≠ 0 := fun hz => (Finset.mem_erase.mp hi1).1 (Fin.ext hz)
          have h2n : i2.val ≠ 0 := fun hz => (Finset.mem_erase.mp hi2).1 (Fin.ext hz)
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by clear * - h1n h2n hv; omega))
        (fun j _ => ⟨⟨j.val + 1, by clear * - j; omega⟩, Finset.mem_erase.mpr ⟨by intro h; simp at h, Finset.mem_univ _⟩, Fin.ext (by simp)⟩)
        (fun i hi => by
          have hin : i.val ≠ 0 := fun hz => (Finset.mem_erase.mp hi).1 (Fin.ext hz)
          have hsub : i.val - 1 + 1 = i.val := by clear * - hin; omega
          simp only [hsub])
    have htail_sum : 3 * (M - 1) ≤ ∑ i : Fin (M - 1), (b[i.val + 1]'(by clear * - i hbl; omega)).deg := by
      calc 3 * (M - 1) = ∑ _ : Fin (M - 1), 3 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun i _ => htail_ge (i.val + 1) (by clear * - i; omega))
    have hb0_eq : (b[0]'(by clear * - hM4 hbl; omega)).deg = bj.deg := by clear * - hsum_b hof hb0_ge htail_sum; omega
    refine ⟨hb0_eq, fun i hi hipos => ?_⟩
    have heq_sum : ∑ j : Fin (M - 1), (b[j.val + 1]'(by clear * - j hbl; omega)).deg = 3 * (M - 1) := by
      clear * - hsum_b hof hb0_eq; omega
    by_contra hne3
    have hge4 : 4 ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by have := htail_ge i hi; clear * - this hne3; omega
    let idx : Fin (M - 1) := ⟨i - 1, by clear * - hi hipos; omega⟩
    have hsp := (Finset.add_sum_erase _ (fun j : Fin (M - 1) => (b[j.val + 1]'(by clear * - j hbl; omega)).deg) (Finset.mem_univ idx)).symm
    have her : 3 * (M - 2) ≤ ∑ j ∈ Finset.univ.erase idx, (b[j.val + 1]'(by clear * - j hbl; omega)).deg := by
      calc 3 * (M - 2) = ∑ _ ∈ Finset.univ.erase idx, 3 := by simp [Finset.card_erase_of_mem (Finset.mem_univ idx), mul_comm]; clear * - hM4; omega
        _ ≤ _ := Finset.sum_le_sum (fun j _ => htail_ge (j.val + 1) (by clear * - j; omega))
    have hidx_eq : idx.val + 1 = i := by dsimp only [idx]; clear * - hipos; omega
    simp only [hidx_eq] at hsp; clear * - hsp her hge4 heq_sum hM4; omega
  have hc_ge3_m2 : ∀ i (hi : i < M - 1), 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
    have hc_cnt2 : (c.filter (fun z => decide (z.deg = 2))).length = 1 := by
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => z.deg = 2)).card) hcn_eq
      change (Multiset.filter (fun z : S5Item => z.deg = 2) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
        (Multiset.filter (fun z : S5Item => z.deg = 2) (c0' ::ₘ (c : Multiset S5Item))).card at h1
      have hcn_no2 : (cn.filter (fun z => decide (z.deg = 2))).length = 0 :=
        List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr (fun z hz => by
          have := hcn3 z hz; simp; clear * - this; omega))
      have hc0'_ne2 : c0'.deg ≠ 2 := by clear * - hc0'_eq3; omega
      have hc0_ne2 : c0.deg ≠ 2 := by clear * - hc0_deg hD_eq hbj_ge3; omega
      have hcj_eq2 : cj.deg = 2 := hcj_deg
      simp only [Multiset.filter_cons, hc0'_ne2, hc0_ne2, hcj_eq2, ↓reduceIte,
        Multiset.card_add, Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card, hcn_no2] at h1
      clear * - h1; omega
    by_contra hlt3
    have hci2 : ((c)[i]'(by clear * - hi hcl; omega)).deg = 2 := by
      have := (hcall _ (List.getElem_mem (l := c) (n := i) (by clear * - hi hcl; omega))).1; clear * - this hlt3; omega
    have hcl2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
      have hle := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi; omega) (by clear * - hM4 hcl; omega)
      have hge := (hcall _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))).1
      clear * - hle hge hci2; omega
    have hmap : c = (List.finRange M).map (fun j : Fin M => (c)[j.val]'(by clear * - j hcl; omega)) := by
      apply List.ext_getElem (by clear * - hcl; simp [hcl]); intro j hj _; simp
    have hge2 : 2 ≤ (c.filter (fun z => decide (z.deg = 2))).length := by
      conv_rhs => rw [hmap, List.filter_map]
      rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
      have hsub : ({(⟨i, by clear * - hi; omega⟩ : Fin M), ⟨M - 1, by clear * - hM4; omega⟩} : Finset (Fin M)) ⊆
          (List.filter ((fun z => decide (z.deg = 2)) ∘ fun j : Fin M => (c)[j.val]'(by clear * - j hcl; omega)) (List.finRange M)).toFinset := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp, decide_eq_true_eq]
        rcases hj with rfl | rfl; exact hci2; exact hcl2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hi; omega)] at hc; exact hc
    clear * - hge2 hc_cnt2; omega
  have hdcap_ge : (bj.deg - 3) + (M - 2) ≤ s5DcapAll b c := by
    dsimp only [s5DcapAll, s5DcapInt]
    have hhead : min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) = bj.deg - 3 := by
      have hb0e := hb_deg_all.1
      rw [s5g2_headD_eq_getElem0 b (by clear * - hM4; omega) hbl, s5g2_headD_eq_getElem0 c (by clear * - hM4; omega) hcl]
      clear * - hb0e hD_eq; omega
    have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
        ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by clear * - hbl hcl; simp [hbl, hcl]); intro i hi _; simp
    rw [hhead, hzip]
    have hsum_lb : M - 2 ≤ ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
        (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
      have hle := Finset.sum_le_sum (f := fun i : Fin (M - 1) => if i.val + 1 < M - 1 then 1 else 0)
        (g := fun i : Fin (M - 1) => min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
          (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2))
        (s := Finset.univ) (fun i _ => by
          by_cases h1 : i.val + 1 < M - 1
          · simp only [h1, ↓reduceIte]
            have hbi := hb_deg_all.2 (i.val + 1) (by clear * - i; omega) (by omega)
            have hci := hc_ge3_m2 (i.val + 1) h1
            clear * - hbi hci; omega
          · simp [h1])
      have hcard : ∑ i : Fin (M - 1), (if i.val + 1 < M - 1 then 1 else 0) = M - 2 := by
        rw [Finset.sum_boole, Nat.cast_id]
        have hbij : (Finset.univ.filter (fun i : Fin (M - 1) => i.val + 1 < M - 1)).card = (Finset.range (M - 2)).card :=
          Finset.card_bij (fun i _ => i.val) (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr (by clear * - hi; omega))
            (fun _ _ _ _ h => Fin.ext h) (fun r hr => by
              have hr' := Finset.mem_range.mp hr
              exact ⟨⟨r, by clear * - hr' hM4; omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; clear * - hr'; omega, rfl⟩)
        rw [hbij, Finset.card_range]
      clear * - hle hcard; omega
    clear * - hsum_lb; omega
  clear * - hdcap_ge hover hsr3 hbj_ge3 hbj_sr hM4; omega


private lemma s5_drain_clean_step_b0_ge {M b₁ c₁ sr : ℕ} (b c bn : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hbl : b.length = M) (hcl : c.length = M) (hbnl : bn.length = M - 1)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c) (hbnlex : List.Pairwise s5LexItems bn)
    (hball : ∀ it ∈ b, it.valid true) (hcall : ∀ it ∈ c, it.valid false)
    (hb_ge3 : ∀ it ∈ b, 3 ≤ it.deg)
    (hb1op : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbgap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ it.deg + 2)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hubb : 3 + sr + s5ItemsDF b ≤ M + b₁) (hover : s5DcapAll b c < sr)
    (hc0_gt3 : 3 < ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    {jb : ℕ} (hjbM : jb < M)
    (hjb_pos : 1 ≤ (b[jb]'(by clear * - hjbM hbl; omega)).u1)
    (hjb_lt_or_sp : (b[jb]'(by clear * - hjbM hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∨
      ((b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 ∧ jb = 0))
    (hjb_min_lt : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg →
      (b[i]'(by clear * - hi hbl; omega)).deg - 2 ≤ sr →
      (b[jb]'(by clear * - hjbM hbl; omega)).u1 ≤ (b[i]'(by clear * - hi hbl; omega)).u1)
    (hjb_min_sp : (b[0]'(by clear * - hM4 hbl; omega)).deg = 5 → ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5 →
      (b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 →
      (∀ it ∈ b, it.deg < 5 → 1 ≤ it.dF) → 3 ≤ sr →
      (b[jb]'(by clear * - hjbM hbl; omega)).u1 ≤ (b[0]'(by clear * - hM4 hbl; omega)).u1)
    (hbn_sub : ∀ it ∈ bn, it ∈ b)
    (hbn_eq : (b[jb]'(by clear * - hjbM hbl; omega) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item)) :
    (b[jb]'(by clear * - hjbM hbl; omega)).u1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
  let bj := b[jb]'(by clear * - hjbM hbl; omega)
  let B0d := (b[0]'(by clear * - hM4 hbl; omega)).deg
  let D := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
  change bj.u1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF
  change 1 ≤ bj.u1 at hjb_pos
  change bj.deg < D ∨ ((b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 ∧ jb = 0) at hjb_lt_or_sp
  change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_eq
  have hbpw := s5Lex_to_deg_pw hblex
  have hb_dom : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ B0d := fun i hi => by
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hbl; omega)
  by_contra hlt_bn0
  rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨k0, hk0, hk0_eq⟩
  have hk0M : k0 < M := by clear * - hk0 hbl; omega
  have hk0_u1 : (b[k0]'hk0).u1 < bj.u1 := by
    have h1 := (s5Item_u1_only_O0 (b[k0]'hk0) (hb1op _ (List.getElem_mem _))).2.symm
    have h2 := congrArg S5Item.dF hk0_eq
    clear * - h1 h2 hlt_bn0; omega
  have hnot_ltD : ¬ ((b[k0]'hk0).deg < D ∧ (b[k0]'hk0).deg - 2 ≤ sr) := fun h => by
    have := hjb_min_lt k0 hk0M h.1 h.2
    change bj.u1 ≤ (b[k0]'hk0).u1 at this; clear * - this hk0_u1; omega
  have hk0_geD : D ≤ (b[k0]'hk0).deg := by
    by_contra hltD
    have hsr_lt : sr < (b[k0]'hk0).deg - 2 := by clear * - hltD hnot_ltD; omega
    have hle_b0 : (b[k0]'hk0).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := hb_dom k0 hk0M
    have hhead : (b[k0]'hk0).deg - 3 ≤ s5DcapAll b c := by
      dsimp only [s5DcapAll, s5DcapInt]
      rw [s5g2_headD_eq_getElem0 b (by clear * - hM4; omega) hbl, s5g2_headD_eq_getElem0 c (by clear * - hM4; omega) hcl]
      dsimp only [D] at hltD; clear * - hle_b0 hltD; omega
    clear * - hhead hover hsr_lt; omega
  have hb0_geD : D ≤ B0d := le_trans hk0_geD (hb_dom k0 hk0M)
  have hD4 : 4 ≤ D := by dsimp only [D]; clear * - hc0_gt3; omega
  have hall_ltD_dirty : ∀ z ∈ b, z.deg < D → bj.u1 ≤ z.dF := fun z hz hltD => by
    rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
    have hsr_k : (b[k]'hk).deg - 2 ≤ sr := by
      have hhead : D - 3 ≤ s5DcapAll b c := by
        dsimp only [s5DcapAll, s5DcapInt]
        rw [s5g2_headD_eq_getElem0 b (by clear * - hM4; omega) hbl, s5g2_headD_eq_getElem0 c (by clear * - hM4; omega) hcl]
        dsimp only [B0d, D] at hb0_geD ⊢; clear * - hb0_geD; omega
      clear * - hhead hover hltD; omega
    have hu := hjb_min_lt k (by clear * - hk hbl; omega) hltD hsr_k
    change bj.u1 ≤ (b[k]'hk).u1 at hu
    have h1 := (s5Item_u1_only_O0 (b[k]'hk) (hb1op _ (List.getElem_mem _))).2.symm
    clear * - hu h1; omega
  by_cases hD_eq4 : D = 4
  · exact s5_drain_clean_c4_contra b c hM4 hb1 hbl hcl hblex hclex hball hcall
      (by clear * - hb0_geD hD_eq4; omega) hD_eq4 hb_ge3
      (fun it hit h3 => by have := hall_ltD_dirty it hit (by clear * - h3 hD_eq4; omega); clear * - this hjb_pos; omega)
      hs1 hs2 hubb hover
  · by_cases hD_eq5 : D = 5
    · by_cases hb0_ge6 : 6 ≤ B0d
      · exact s5_drain_clean_cge5_contra b c hM4 hb1 (by omega) hbl hcl hblex hclex hball hcall
          (by clear * - hb0_geD hD_eq5; omega) hD_eq5
          (fun it hit => by
            simp only [↓reduceIte]; by_contra hlt4
            have hlt5 : it.deg < D := by clear * - hlt4 hD_eq5; omega
            have hdf1 := hall_ltD_dirty it hit hlt5
            have hne : it.ops ≠ [] := fun hnil => by simp [S5Item.dF, hnil, s5OpsDF] at hdf1; clear * - hdf1 hjb_pos; omega
            have hgp := hbgap it hit hne; clear * - hgp hb0_ge6 hlt4; omega)
          (fun it hit hlt => by have := hall_ltD_dirty it hit (by clear * - hlt hD_eq5; omega); clear * - this hjb_pos; omega)
          hs1 hs2 hubb hover
      · have hb0_eq5 : B0d = 5 := by clear * - hb0_geD hD_eq5 hb0_ge6; omega
        by_cases hbj2 : 2 ≤ bj.u1
        · exact s5_drain_clean_c5_u2_contra b c hM4 hb1 hc1 hbl hcl hblex hclex hball hcall
            hb0_eq5 hD_eq5 hb_ge3
            (fun it hit hlt => by have := hall_ltD_dirty it hit (by clear * - hlt hD_eq5; omega); clear * - this hbj2; omega)
            hs1 hs2 hubb hover
        · have hbj1 : bj.u1 = 1 := by clear * - hjb_pos hbj2; omega
          have hk0_df0 : (b[k0]'hk0).dF = 0 := by
            have h1 := (s5Item_u1_only_O0 (b[k0]'hk0) (hb1op _ (List.getElem_mem _))).2.symm
            clear * - h1 hk0_u1 hbj1; omega
          have hb0_df0 : (b[0]'(by clear * - hM4 hbl; omega)).dF = 0 := by
            have hb0_ne_bj : b[0]'(by clear * - hM4 hbl; omega) ≠ bj := fun h => by
              rcases hjb_lt_or_sp with hlt | ⟨hu0, _⟩
              · have hd := congrArg S5Item.deg h
                change (b[0]'(by clear * - hM4 hbl; omega)).deg = bj.deg at hd
                change bj.deg < D at hlt
                dsimp only [B0d] at hb0_eq5; clear * - hd hlt hb0_eq5 hD_eq5; omega
              · have hu := congrArg S5Item.u1 h; clear * - hu hu0 hbj1; omega
            have hb0_in_bn : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
              have hcnt := congrArg (fun ms : Multiset S5Item => ms.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_eq
              change (bj ::ₘ (bn : Multiset S5Item)).count (b[0]'(by clear * - hM4 hbl; omega)) =
                (b : Multiset S5Item).count (b[0]'(by clear * - hM4 hbl; omega)) at hcnt
              simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
              rw [if_neg hb0_ne_bj] at hcnt
              have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
              exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
            rcases List.getElem_of_mem hb0_in_bn with ⟨j, hj, hj_eq⟩
            have hbn0_d5 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 5 := by
              have h1 := congrArg S5Item.deg hk0_eq
              have h2 := hb_dom k0 hk0M
              clear * - h1 h2 hk0_geD hD_eq5 hb0_eq5; omega
            have hbn0_df0 : (bn[0]'(by clear * - hM4 hbnl; omega)).dF = 0 := by
              have h1 := congrArg S5Item.dF hk0_eq; clear * - h1 hk0_df0; omega
            by_cases hjz : j = 0
            · subst hjz; rw [← hj_eq, hbn0_df0]
            · have hrel := List.pairwise_iff_getElem.mp hbnlex 0 j (by clear * - hM4 hbnl; omega) hj (by clear * - hjz; omega)
              dsimp only [s5LexItems] at hrel; rw [hj_eq] at hrel
              dsimp only [B0d] at hb0_eq5; clear * - hrel hbn0_d5 hb0_eq5 hbn0_df0; omega
          have hb0_u0 : (b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 := by
            have h1 := (s5Item_u1_only_O0 (b[0]'(by clear * - hM4 hbl; omega)) (hb1op _ (List.getElem_mem _))).2.symm
            clear * - h1 hb0_df0; omega
          have hsr3 : 3 ≤ sr := by
            have hhead : 2 ≤ s5DcapAll b c := by
              dsimp only [s5DcapAll, s5DcapInt]
              rw [s5g2_headD_eq_getElem0 b (by clear * - hM4; omega) hbl, s5g2_headD_eq_getElem0 c (by clear * - hM4; omega) hcl]
              dsimp only [B0d, D] at hb0_eq5 hD_eq5; clear * - hb0_eq5 hD_eq5; omega
            clear * - hhead hover; omega
          have := hjb_min_sp hb0_eq5 hD_eq5 hb0_u0
            (fun it hit hlt => by have := hall_ltD_dirty it hit (by clear * - hlt hD_eq5; omega); clear * - this hjb_pos; omega) hsr3
          change bj.u1 ≤ (b[0]'(by clear * - hM4 hbl; omega)).u1 at this
          clear * - this hb0_u0 hbj1; omega
    · have hD6 : 6 ≤ D := by clear * - hD4 hD_eq4 hD_eq5; omega
      exact s5_drain_clean_cge5_contra b c hM4 hb1 (by clear * - hD6; omega) hbl hcl hblex hclex hball hcall
        hb0_geD rfl
        (fun it hit => by
          have hne5 : D ≠ 5 := by clear * - hD6; omega
          simp only [hne5, ↓reduceIte]; by_contra hlt
          have hdf1 := hall_ltD_dirty it hit (by clear * - hlt hD6; omega)
          have hne : it.ops ≠ [] := fun hnil => by simp [S5Item.dF, hnil, s5OpsDF] at hdf1; clear * - hdf1 hjb_pos; omega
          have hgp := hbgap it hit hne; clear * - hgp hb0_geD hlt; omega)
        (fun it hit hlt => by have := hall_ltD_dirty it hit hlt; clear * - this hjb_pos; omega)
        hs1 hs2 hubb hover


private lemma s5_F3A_drain_clean_loop :
    ∀ (steps : ℕ) {M b₁ c₁ sr xb yc Dm B_hi : ℕ} (b c : List S5Item),
      M ≤ steps → (hM3 : 3 ≤ M) → 1 ≤ b₁ → 1 ≤ c₁ → 2 ≤ yc → yc < xb → 1 ≤ Dm →
      (hbl : b.length = M) → (hcl : c.length = M) →
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, xb ≤ it.deg) → (∀ it ∈ c, yc ≤ it.deg) →
      (3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ b, it.ops ≠ [] → (b[0]'(by clear * - hM3 hbl; omega)).deg ≤ it.deg + yc) →
      (∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg → ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (∀ it ∈ c, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg → ((c)[0]'(by clear * - hM3 hcl; omega)).deg ≤ it.deg + (b[M - 1]'(by clear * - hM3 hbl; omega)).deg) →
      (∀ z ∈ c, z.deg = 2 → z.dF ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).dF + 2 ∨
        (∃ w ∈ c, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨ (s5ItemO z = 0 ∧ 2 * z.u1 ≤ s5ItemsU1 c + 1)) →
      1 + sr + (c.filter (fun z => decide (z.deg = yc ∧ z.ops ≠ []))).length ≤
        M * (yc - 1) + (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length * (xb - yc - 1) →
      Dm ≤ 2 + B_hi →
      (1 ≤ B_hi → 2 + 2 * B_hi ≤ b₁ + c₁ ∧
        (B_hi ≤ (b[0]'(by clear * - hM3 hbl; omega)).dF ∨ (4 ≤ xb ∧ ∃ w ∈ b, B_hi ≤ w.dF))) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      ¬ ((∀ it ∈ b, it.deg = 3) ∧ (∀ it ∈ c, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      ∃ (bf cf : List S5Item) (M' srf Dm' B_hi' : ℕ)
        (hM3' : 3 ≤ M') (_ : M' ≤ M) (hbfl' : bf.length = M') (hcfl' : cf.length = M'), 1 ≤ Dm' ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, xb ≤ it.deg) ∧ (∀ it ∈ cf, yc ≤ it.deg) ∧
        (3 ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm') ∧
        (∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM3' hbfl'; omega)).deg ≤ it.deg + yc) ∧
        (∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg → (cf[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + (bf[M' - 1]'(by clear * - hM3' hbfl'; omega)).deg) ∧
        (∀ it ∈ cf, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg → (cf[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + (bf[M' - 1]'(by clear * - hM3' hbfl'; omega)).deg) ∧
        (∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(by clear * - hM3' hcfl'; omega)).dF + 2 ∨
          (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨ (s5ItemO z = 0 ∧ 2 * z.u1 ≤ s5ItemsU1 cf + 1)) ∧
        Dm' ≤ 2 + B_hi' ∧
        (1 ≤ B_hi' → 2 + 2 * B_hi' ≤ b₁ + c₁ ∧
          (B_hi' ≤ (bf[0]'(by clear * - hM3' hbfl'; omega)).dF ∨ (4 ≤ xb ∧ ∃ w ∈ bf, B_hi' ≤ w.dF))) ∧
        (3 ≤ Dm' → ∃ y ∈ cf, Dm' ≤ s5ItemO y) ∧
        ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ srf = M' - 2 ∧ b₁ = 1 ∧ c₁ = 1) ∧
        (s5DcapAll b c < sr → 4 ≤ M → 2 ≤ s5ItemsDF cf) ∧
        s5ItemsDF bf ≤ s5ItemsDF b ∧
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
  | zero => intro M _ _ _ _ _ _ _ _ _ hle hM3; omega
  | succ steps ih =>
    intro M b₁ c₁ sr xb yc Dm B_hi b c hMle hM3 hb1 hc1 hyc2 hyc_xb hDm1 hbl hcl hblex hclex
      hball hcall hb_ge hc_ge hc0 hb1op hcops hbgap hcOgap hc0gap hc2inv hdrain_bud hDm_le hBhi_pos hDm3 hna3
      hs1 hs2 hsrc hsrb hubb
    by_cases hdone : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, M, sr, Dm, B_hi, hM3, le_rfl, hbl, hcl, hDm1, hblex, hclex, hball, hcall,
        hb_ge, hc_ge, hc0, hb1op, hcops, hbgap, hcOgap, hc0gap, hc2inv, hDm_le, hBhi_pos, hDm3, hna3,
        fun h1 h2 => by rcases hdone with h | h <;> (clear * - h h1 h2; omega), le_rfl,
        hs1, hs2, rfl, rfl, rfl, rfl, hsrc, hsrb, hubb, hdone⟩
    · push Not at hdone
      rcases hdone with ⟨hover, hMne3⟩
      have hM4 : 4 ≤ M := by clear * - hM3 hMne3; omega
      have hbpw := s5Lex_to_deg_pw hblex
      have hcpw := s5Lex_to_deg_pw hclex
      have hxb3 : 3 ≤ xb := by clear * - hyc2 hyc_xb; omega
      have hc0_gt_xb : xb < ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        by_contra hle
        have hpt : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi => by
          have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i) (by clear * - hi hbl; omega))
          have hci : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hcl; omega)
          clear * - hbi hci hle; omega
        have := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl (fun it hit => (hcall it hit).1)
          (le_trans hxb3 (hb_ge _ (List.getElem_mem _))) hc0 hb1 hs1 hs2 hpt
        clear * - this hover; omega
      have hsr_ge_xb : xb - 2 ≤ sr := by
        have hhead : xb - 3 ≤ s5DcapAll b c := by
          dsimp only [s5DcapAll, s5DcapInt]
          have hb0_ge := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))
          cases hb : b with | nil => simp [hb] at hbl; omega | cons _ _ =>
          cases hc : c with | nil => simp [hc] at hcl; omega | cons _ _ =>
            simp [hb] at hb0_ge; simp [hc] at hc0_gt_xb; simp; clear * - hb0_ge hc0_gt_xb; omega
        clear * - hhead hover hxb3; omega
      have hcl_yc_pos : 0 < (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length := by
        by_contra hz
        have hcl0 : (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length = 0 := by clear * - hz; omega
        rw [hcl0, Nat.zero_mul, add_zero] at hdrain_bud
        have hdcap_lb : M * (yc - 1) - 1 - (c.filter (fun z => decide (z.deg = yc ∧ z.ops ≠ []))).length ≤ s5DcapAll b c := by
          dsimp only [s5DcapAll, s5DcapInt]
          have hb0_ge := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))
          have hhead : yc - 2 ≤ min ((b.headD ⟨3, []⟩).deg - 3) ((c.headD ⟨3, []⟩).deg - 3) := by
            cases hb : b with | nil => simp [hb] at hbl; omega | cons _ _ =>
            cases hc : c with | nil => simp [hc] at hcl; omega | cons _ _ =>
              simp [hb] at hb0_ge; simp [hc] at hc0_gt_xb; simp; clear * - hb0_ge hc0_gt_xb hyc_xb; omega
          have hzip : ((b.tail.zip c.tail).map (fun x : S5Item × S5Item => min (x.1.deg - 2) (x.2.deg - 2))).sum =
              ∑ i : Fin (M - 1), min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
                (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
          have hsum_lb : (M - 1) * (yc - 1) ≤
              ∑ i : Fin (M - 1), (min ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - 2)
                (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - 2) +
                (if ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = yc ∧ ((c)[i.val + 1]'(by clear * - i hcl; omega)).ops ≠ [] then 1 else 0)) := by
            calc (M - 1) * (yc - 1) = ∑ _ : Fin (M - 1), (yc - 1) := by simp
              _ ≤ _ := Finset.sum_le_sum (fun i _ => by
                have hbi := hb_ge _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
                have hci := hc_ge _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
                by_cases he : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = yc
                · have hne : ((c)[i.val + 1]'(by clear * - i hcl; omega)).ops ≠ [] := by
                    intro hnil
                    have hmem : (c)[i.val + 1]'(by clear * - i hcl; omega) ∈ c.filter (fun z => decide (z.deg = yc ∧ z.ops = [])) :=
                      List.mem_filter.mpr ⟨List.getElem_mem _, by simp [he, hnil]⟩
                    have hpos := List.length_pos_iff_exists_mem.mpr ⟨_, hmem⟩
                    clear * - hpos hcl0; omega
                  have hcnd : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = yc ∧
                      ((c)[i.val + 1]'(by clear * - i hcl; omega)).ops ≠ [] := ⟨he, hne⟩
                  rw [if_pos hcnd]; clear * - hbi he hyc_xb hyc2; omega
                · simp only [he, false_and, ↓reduceIte]; clear * - hbi hci he hyc_xb; omega)
          rw [Finset.sum_add_distrib] at hsum_lb
          have hdyc_ge : ∑ i : Fin (M - 1), (if ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = yc ∧ ((c)[i.val + 1]'(by clear * - i hcl; omega)).ops ≠ [] then 1 else 0) ≤
              (c.filter (fun z => decide (z.deg = yc ∧ z.ops ≠ []))).length := by
            rw [Finset.sum_boole, Nat.cast_id]
            have hmap : c = (List.finRange M).map (fun j : Fin M => (c)[j.val]'(by clear * - j hcl; omega)) := by
              apply List.ext_getElem (by simp [hcl]); intro j hj _; simp
            conv_rhs => rw [hmap, List.filter_map]
            rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            refine Finset.card_le_card_of_injOn (fun i : Fin (M - 1) => (⟨i.val + 1, by clear * - i; omega⟩ : Fin M))
              (fun i hi => by
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Function.comp_apply, decide_eq_true_eq]
                exact hi)
              (fun i1 _ i2 _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          rw [hzip]
          have hmul : M * (yc - 1) = (yc - 1) + (M - 1) * (yc - 1) := by
            have : M = 1 + (M - 1) := by clear * - hM4; omega
            conv_lhs => rw [this, Nat.add_mul, one_mul]
          clear * - hhead hsum_lb hdyc_ge hmul hyc2; omega
        clear * - hdcap_lb hdrain_bud hover; omega
      have hbm2_lt : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
          (b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2 ≤ sr := by
        constructor
        · by_contra hge
          have hpt : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi => by
            by_cases hlast : i = M - 1
            · subst hlast
              have h1 := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
              have h2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = yc := by
                rcases List.length_pos_iff_exists_mem.mp hcl_yc_pos with ⟨z, hz⟩
                have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
                rcases List.getElem_of_mem hm.1 with ⟨k, hk, rfl⟩
                have hle : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[k]'hk).deg := by
                  by_cases he : k = M - 1; subst he; exact le_rfl
                  exact list_pairwise_ge_getElem hcpw (i := k) (j := M - 1) (by clear * - hk he hcl; omega) (by clear * - hM4 hcl; omega)
                have hge_yc := hc_ge _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
                clear * - hle hge_yc hm; omega
              clear * - h1 h2 hyc_xb; omega
            · have hbi : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
                by_cases he : i = M - 2; subst he; exact le_rfl
                exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 2) (by clear * - hi hlast he; omega) (by clear * - hM4 hbl; omega)
              have hci : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hcl; omega)
              clear * - hbi hci hge; omega
          have := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl (fun it hit => (hcall it hit).1)
            (le_trans hxb3 (hb_ge _ (List.getElem_mem _))) hc0 hb1 hs1 hs2 hpt
          clear * - this hover; omega
        · by_contra hgt
          have hhead_ge : sr ≤ s5DcapAll b c := by
            have hlt_c0 : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
              by_contra hge
              have hpt : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := fun i hi => by
                by_cases hlast : i = M - 1
                · subst hlast
                  have h1 := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
                  rcases List.length_pos_iff_exists_mem.mp hcl_yc_pos with ⟨z, hz⟩
                  have hm := List.mem_filter.mp hz; simp only [decide_eq_true_eq] at hm
                  rcases List.getElem_of_mem hm.1 with ⟨k, hk, rfl⟩
                  have hle : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[k]'hk).deg := by
                    by_cases he : k = M - 1; subst he; exact le_rfl
                    exact list_pairwise_ge_getElem hcpw (i := k) (j := M - 1) (by clear * - hk he hcl; omega) (by clear * - hM4 hcl; omega)
                  clear * - h1 hle hm hyc_xb; omega
                · have hbi : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
                    by_cases he : i = M - 2; subst he; exact le_rfl
                    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 2) (by clear * - hi hlast he; omega) (by clear * - hM4 hbl; omega)
                  have hci : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hcl; omega)
                  clear * - hbi hci hge; omega
              have := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl (fun it hit => (hcall it hit).1)
                (le_trans hxb3 (hb_ge _ (List.getElem_mem _))) hc0 hb1 hs1 hs2 hpt
              clear * - this hover; omega
            have hb0_ge := list_pairwise_ge_getElem hbpw (i := 0) (j := M - 2) (by clear * - hM4; omega) (by clear * - hM4 hbl; omega)
            dsimp only [s5DcapAll, s5DcapInt]
            rw [s5g2_headD_eq_getElem0 b (by clear * - hM4; omega) hbl, s5g2_headD_eq_getElem0 c (by clear * - hM4; omega) hcl]
            clear * - hb0_ge hlt_c0 hgt; omega
          clear * - hhead_ge hover; omega
      have hbm1_lt : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
          (b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2 ≤ sr := by
        have hle := list_pairwise_ge_getElem hbpw (i := M - 2) (j := M - 1) (by clear * - hM4; omega) (by clear * - hM4 hbl; omega)
        clear * - hle hbm2_lt; omega
      let special5 : Bool := decide (xb = 3 ∧ yc = 2 ∧ (b[0]'(by clear * - hM4 hbl; omega)).deg = 5 ∧
        ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5 ∧ (b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 ∧
        (∀ it ∈ b, it.deg < 5 → 1 ≤ it.dF) ∧ 3 ≤ sr)
      let cands_b : Finset (Fin M) := Finset.univ.filter (fun i : Fin M =>
        ((b[i.val]'(by clear * - i hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∧
          (b[i.val]'(by clear * - i hbl; omega)).deg - 2 ≤ sr) ∨
        (special5 = true ∧ i.val = 0))
      have hcands_ge2 : 2 ≤ cands_b.card := by
        have hsub : ({(⟨M - 2, by clear * - hM4; omega⟩ : Fin M), ⟨M - 1, by clear * - hM4; omega⟩} : Finset (Fin M)) ⊆ cands_b := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [cands_b, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl; exact Or.inl hbm2_lt; exact Or.inl hbm1_lt
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM4; omega)] at hcard; exact hcard
      have hcands_ne : cands_b.Nonempty := Finset.card_pos.mp (by clear * - hcands_ge2; omega)
      let B0d := (b[0]'(by clear * - hM4 hbl; omega)).deg
      rcases Finset.exists_min_image cands_b
          (fun i : Fin M => (B0d + 1) * (b[i.val]'(by clear * - i hbl; omega)).u1 +
            (b[i.val]'(by clear * - i hbl; omega)).deg) hcands_ne with
        ⟨jb_fin, hjb_mem, hjb_min_key⟩
      let jb := jb_fin.val
      have hjbM : jb < M := jb_fin.isLt
      let bj := b[jb]'(by clear * - hjbM hbl; omega)
      have hb_dom : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ B0d := fun i hi => by
        cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi hbl; omega)
      have hjb_min : ∀ i ∈ cands_b, bj.u1 ≤ (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i hi => by
        have hk := hjb_min_key i hi
        change (B0d + 1) * bj.u1 + bj.deg ≤ _ at hk
        have hdi := hb_dom i.val i.isLt
        by_contra hlt
        have hstep1 : (b[i.val]'(by clear * - i hbl; omega)).u1 + 1 ≤ bj.u1 := by clear * - hlt; omega
        have hmul := Nat.mul_le_mul_left (B0d + 1) hstep1
        rw [Nat.mul_add, mul_one] at hmul; clear * - hk hdi hmul; omega
      have hjb_p := (Finset.mem_filter.mp hjb_mem).2
      have hbj_eq0 : jb_fin.val = 0 → bj = b[0]'(by clear * - hM4 hbl; omega) := fun h0 => by
        dsimp only [bj, jb]; simp only [h0]
      have hbj_ge_xb : xb ≤ bj.deg := hb_ge _ (List.getElem_mem _)
      have hbj_sr : bj.deg - 2 ≤ sr := by
        rcases hjb_p with ⟨_, h⟩ | ⟨hsp, h0⟩
        · exact h
        · simp only [special5, decide_eq_true_eq] at hsp
          have : bj.deg = 5 := by rw [hbj_eq0 h0]; exact hsp.2.2.1
          clear * - this hsp; omega
      have hbj_le_c0 : bj.deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        rcases hjb_p with ⟨h, _⟩ | ⟨hsp, h0⟩
        · change bj.deg < _ at h; clear * - h; omega
        · simp only [special5, decide_eq_true_eq] at hsp
          rw [hbj_eq0 h0, hsp.2.2.1, hsp.2.2.2.1]
      have hbj_le_gap : bj.deg ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg + yc := by
        by_cases hnil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = []
        · have hu0 : (b[M - 1]'(by clear * - hM4 hbl; omega)).u1 = 0 := by simp [S5Item.u1, s5ItemU1, hnil]
          have hmem_last : (⟨M - 1, by clear * - hM4; omega⟩ : Fin M) ∈ cands_b :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hbm1_lt⟩
          have hk := hjb_min_key ⟨M - 1, by clear * - hM4; omega⟩ hmem_last
          change (B0d + 1) * bj.u1 + bj.deg ≤ (B0d + 1) * (b[M - 1]'(by clear * - hM4 hbl; omega)).u1 + (b[M - 1]'(by clear * - hM4 hbl; omega)).deg at hk
          rw [hu0, Nat.mul_zero, zero_add] at hk; clear * - hk; omega
        · have h0le := hbgap _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega)) hnil
          have hbjle : bj.deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := hb_dom jb hjbM
          clear * - h0le hbjle; omega
      have hbj_u1_eq : bj.dF = bj.u1 :=
        (s5Item_u1_only_O0 bj (hb1op _ (List.getElem_mem _))).2.symm
      have hex_oth : ∃ w_fin : Fin M, w_fin ∈ cands_b ∧ w_fin ≠ jb_fin := by
        have hpos : 0 < (cands_b.erase jb_fin).card := by rw [Finset.card_erase_of_mem hjb_mem]; clear * - hcands_ge2; omega
        rcases Finset.card_pos.mp hpos with ⟨w, hw⟩; exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
      rcases hex_oth with ⟨w_fin, hw_mem, hw_ne⟩
      have hw_u1_ge : bj.u1 ≤ (b[w_fin.val]'(by clear * - w_fin hbl; omega)).u1 := hjb_min w_fin hw_mem
      have h2B_step : 2 + 2 * bj.u1 ≤ b₁ + c₁ := by
        have h2u : 2 * bj.u1 ≤ s5ItemsDF b := by
          have h1 : (b.map S5Item.dF).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => (b[i.val]'(by clear * - i hbl; omega)).dF)
            (Finset.subset_univ ({jb_fin, w_fin} : Finset (Fin M)))
          rw [Finset.sum_pair hw_ne.symm] at hsub
          have hw_df : (b[w_fin.val]'(by clear * - w_fin hbl; omega)).dF = (b[w_fin.val]'(by clear * - w_fin hbl; omega)).u1 :=
            (s5Item_u1_only_O0 _ (hb1op _ (List.getElem_mem _))).2.symm
          change bj.dF + (b[w_fin.val]'(by clear * - w_fin hbl; omega)).dF ≤ _ at hsub
          clear * - hsub hw_df hw_u1_ge hbj_u1_eq; omega
        have hM_le_sB : M ≤ 1 + sr + c₁ := by
          have h1 := list_sum_sub2_items b (fun it hit => (hball it hit).1)
          have h2 := list_length_mul_le_sum (L := b.map (fun z => z.deg - 2)) (a := 1)
            (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; have := hb_ge z hz; clear * - this hxb3; omega)
          simp [hbl] at h2; clear * - h1 h2 hs1 hbl; omega
        clear * - h2u hM_le_sB hubb; omega
      let D := ((c)[0]'(by clear * - hM4 hcl; omega)).deg
      let sD := Finset.univ.filter (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg = D)
      have hsD_ne : sD.Nonempty := ⟨⟨0, by clear * - hM4; omega⟩, by simp [sD, D]⟩
      let hc_fin := sD.max' hsD_ne
      let hc := hc_fin.val
      have hhcM : hc < M := hc_fin.isLt
      have hhc_deg : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = D := (Finset.mem_filter.mp (Finset.max'_mem sD hsD_ne)).2
      have hhc_max : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg = D → i ≤ hc := fun i hi hdi =>
        Finset.le_max' sD ⟨i, hi⟩ (by simp [sD, hdi])
      rcases List.length_pos_iff_exists_mem.mp hcl_yc_pos with ⟨z_cl, hz_cl⟩
      have hz_p := List.mem_filter.mp hz_cl; simp only [decide_eq_true_eq] at hz_p
      rcases List.getElem_of_mem hz_p.1 with ⟨jc, hjc, rfl⟩
      have hjcM : jc < M := by clear * - hjc hcl; omega
      have hjc_deg : ((c)[jc]'hjc).deg = yc := hz_p.2.1
      have hjc_nil : ((c)[jc]'hjc).ops = [] := hz_p.2.2
      have hjc_ne : jc ≠ hc := fun h => by subst h; clear * - hjc_deg hhc_deg hc0_gt_xb hyc_xb; omega
      have hsp_k5 : special5 = true → 0 < hc := fun hsp => by
        simp only [special5, decide_eq_true_eq] at hsp
        have hk5 := s5_drain_clean_k5_ge2 b c hM4 hb1 hbl hcl hblex hclex hball hcall hsp.2.2.1 hsp.2.2.2.1
          (fun it hit => by have := hb_ge it hit; clear * - this hsp; omega) hsp.2.2.2.2.2.1 hs1 hs2 hubb hover
        have hsD_ge2 : 2 ≤ sD.card := by
          have hmap : c = (List.finRange M).map (fun i : Fin M => (c)[i.val]'(by clear * - i hcl; omega)) := by
            apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
          have heq : (c.filter (fun z => decide (z.deg = 5))).length = sD.card := by
            conv_lhs => rw [hmap, List.filter_map]
            rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
            congr 1; ext i; simp [sD, D, hsp.2.2.2.1, Function.comp]
          rw [← heq]; exact hk5
        by_contra hz; have h0 : hc = 0 := by clear * - hz; omega
        have hsub : sD ⊆ {⟨0, by clear * - hM4; omega⟩} := fun i hi => by
          have hle : i ≤ hc_fin := Finset.le_max' sD i hi
          change i.val ≤ hc at hle; simp [Fin.ext_iff]; clear * - hle h0; omega
        have := Finset.card_le_card hsub; simp at this; clear * - this hsD_ge2; omega
      have hbj_ge_xb' : xb ≤ (b[jb]'(by clear * - hjbM hbl; omega)).deg := hbj_ge_xb
      have hbj_le_c0' : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := hbj_le_c0
      have hbj_sr' : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr := hbj_sr
      have hc_keep3 : 3 ≤ ((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[jc]'hjc).deg) ∨
          ∃ kc, ∃ hkcM : kc < M, kc ≠ hc ∧ kc ≠ jc ∧ 3 ≤ ((c)[kc]'(by clear * - hkcM hcl; omega)).deg := by
        rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp, _⟩
        · left; dsimp only [D] at hhc_deg
          change (b[jb]'(by clear * - hjbM hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg at hlt
          clear * - hlt hbj_ge_xb' hhc_deg hjc_deg hyc2 hyc_xb; omega
        · right; have hhc_pos := hsp_k5 hsp
          exact ⟨0, by clear * - hM4; omega, hhc_pos.ne, fun h => by subst h; clear * - hjc_deg hc0_gt_xb hyc_xb; omega, hc0⟩
      rcases s5_pk_step_pairC_host b c hM4 hbl hcl hball hcall hjbM hhcM hjcM hjc_ne
          ⟨w_fin.val, w_fin.isLt, fun h => hw_ne (Fin.ext h), by have := hb_ge _ (List.getElem_mem (l := b) (n := w_fin.val) (by clear * - w_fin hbl; omega)); clear * - this hxb3; omega⟩
          hc_keep3 (by clear * - hbj_ge_xb' hjc_deg hyc_xb; omega)
          (by dsimp only [D] at hhc_deg; clear * - hbj_le_c0' hhc_deg hjc_deg hyc2; omega) hbj_sr' hs1 hs2 hsrc hsrb with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
         hbn_eq, hcn_eq, hs1', hs2', hwm', hcm', hds', hdf', hsrc', hsrb'⟩
      have hw_in_bn : b[w_fin.val]'(by clear * - w_fin hbl; omega) ∈ bn := by
        have hcnt := congrArg (fun ms : Multiset S5Item => ms.count (b[w_fin.val]'(by clear * - w_fin hbl; omega))) hbn_eq
        change (bj ::ₘ (bn : Multiset S5Item)).count (b[w_fin.val]'(by clear * - w_fin hbl; omega)) =
          (b : Multiset S5Item).count (b[w_fin.val]'(by clear * - w_fin hbl; omega)) at hcnt
        simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
        by_cases he : b[w_fin.val]'(by clear * - w_fin hbl; omega) = bj
        · have hge2 : 2 ≤ b.count (b[w_fin.val]'(by clear * - w_fin hbl; omega)) := by
            have hmap : b = (List.finRange M).map (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega)) := by
              apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
            have h1 : b.count (b[w_fin.val]'(by clear * - w_fin hbl; omega)) =
                (Finset.univ.filter (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega) = b[w_fin.val]'(by clear * - w_fin hbl; omega))).card := by
              generalize hx : b[w_fin.val]'(by clear * - w_fin hbl; omega) = x
              conv_lhs => rw [hmap]
              rw [List.count_eq_length_filter, List.filter_map, List.length_map,
                ← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
              congr 1; ext i; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_univ, Function.comp_apply, beq_iff_eq]
            rw [h1]
            have hsub : ({w_fin, jb_fin} : Finset (Fin M)) ⊆
                Finset.univ.filter (fun i : Fin M => b[i.val]'(by clear * - i hbl; omega) = b[w_fin.val]'(by clear * - w_fin hbl; omega)) := by
              intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl; exact rfl; exact he.symm
            have hc := Finset.card_le_card hsub; rw [Finset.card_pair hw_ne] at hc; exact hc
          exact List.count_pos_iff.mp (by rw [if_pos he] at hcnt; clear * - hcnt hge2; omega)
        · have hpos : 0 < b.count (b[w_fin.val]'(by clear * - w_fin hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
          rw [if_neg he] at hcnt; exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
      have hw_df_ge : bj.dF ≤ (b[w_fin.val]'(by clear * - w_fin hbl; omega)).dF := by
        have h1 := (s5Item_u1_only_O0 (b[w_fin.val]'(by clear * - w_fin hbl; omega)) (hb1op _ (List.getElem_mem _))).2.symm
        clear * - h1 hw_u1_ge hbj_u1_eq; omega
      have hstep := s5_F3A_pairC_step_inv b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
        hjbM hhcM hjcM (by clear * - hbj_ge_xb' hxb3; omega) hbj_sr' hDm1 hb1op hcops
        (fun q hq => by simp [hjc_nil] at hq) (fun z hz hd2 => by have := hb_ge z hz; clear * - this hd2 hxb3; omega)
        ⟨b[w_fin.val]'(by clear * - w_fin hbl; omega), hw_in_bn,
          by have := hb_ge _ (List.getElem_mem (l := b) (n := w_fin.val) (by clear * - w_fin hbl; omega)); clear * - this hxb3; omega,
          hw_df_ge⟩
        hubb hDm3 hbn_eq hcn_eq hc0'_in
      rcases hstep with ⟨hbn_sub, hcn_mem, hop_df, hc0'_O, hc0'_u1, hbn_op1, hcn_ops, _, hhubb', hbn_last_ge, hcn0_le, hDm3_O⟩
      let cj := (c)[jc]'hjc
      let c0 := (c)[hc]'(by clear * - hhcM hcl; omega)
      have hcj_deg : cj.deg = yc := hjc_deg
      have hc0_deg : c0.deg = D := hhc_deg
      let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
      let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
      change ∀ it ∈ cn, it = c0' ∨ it ∈ c at hcn_mem
      change s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 at hc0'_O
      change c0'.u1 = c0.u1 at hc0'_u1
      change ∀ it ∈ cn, ∀ q ∈ it.ops, 1 ≤ s5OpDF q ∧ s5OpDF q ≤ max Dm (2 + bj.u1 + cj.u1) at hcn_ops
      change 3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ at hhubb'
      change 3 ≤ max Dm (2 + bj.u1 + cj.u1) → ∃ y ∈ cn, max Dm (2 + bj.u1 + cj.u1) ≤ s5ItemO y at hDm3_O
      change c0' ∈ cn at hc0'_in
      change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_eq
      change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) at hcn_eq
      change (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ at hs1'
      change (sr - (bj.deg - 2)) + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c at hds'
      change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ at hsrc'
      change (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ at hsrb'
      have hcj_u1_0 : cj.u1 = 0 := by simp [cj, S5Item.u1, s5ItemU1, hjc_nil]
      have hop_df2 : s5OpDF op = 2 + bj.u1 := by
        change s5OpDF op = 2 + bj.u1 + cj.u1 at hop_df; clear * - hop_df hcj_u1_0; omega
      let Dm1 := max Dm (2 + bj.u1)
      let B_hi1 := max B_hi bj.u1
      have hcn_ge_yc : ∀ it ∈ cn, yc ≤ it.deg := fun it hit => by
        rcases hcn_mem it hit with rfl | hin
        · dsimp only [c0']; dsimp only [D] at hc0_deg; clear * - hbj_le_c0 hbj_ge_xb hyc_xb hc0_deg hcj_deg; omega
        · exact hc_ge it hin
      have hdrain_bud' : 1 + (sr - (bj.deg - 2)) + (cn.filter (fun z => decide (z.deg = yc ∧ z.ops ≠ []))).length ≤
          (M - 1) * (yc - 1) + (cn.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length * (xb - yc - 1) := by
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = yc ∧ z.ops = [])).card) hcn_eq
        have h2 := congrArg (fun ms : Multiset S5Item => (ms.filter (fun z => z.deg = yc ∧ z.ops ≠ [])).card) hcn_eq
        change (Multiset.filter (fun z : S5Item => z.deg = yc ∧ z.ops = []) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => z.deg = yc ∧ z.ops = []) (c0' ::ₘ (c : Multiset S5Item))).card at h1
        change (Multiset.filter (fun z : S5Item => z.deg = yc ∧ z.ops ≠ []) (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item))).card =
          (Multiset.filter (fun z : S5Item => z.deg = yc ∧ z.ops ≠ []) (c0' ::ₘ (c : Multiset S5Item))).card at h2
        have hcj_cl : cj.deg = yc ∧ cj.ops = [] := ⟨hcj_deg, hjc_nil⟩
        have hcj_nd : ¬ (cj.deg = yc ∧ cj.ops ≠ []) := fun h => h.2 hjc_nil
        have hc0_ny : c0.deg ≠ yc := by dsimp only [D] at hc0_deg; clear * - hc0_deg hc0_gt_xb hyc_xb; omega
        have hc0'_ncl : ¬ (c0'.deg = yc ∧ c0'.ops = []) := by simp [c0']
        simp only [Multiset.filter_cons, hcj_cl, hc0_ny, false_and, hc0'_ncl, and_self, ↓reduceIte,
          Multiset.card_add, Multiset.card_singleton, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h1
        simp only [Multiset.filter_cons, hcj_nd, hc0_ny, false_and, ↓reduceIte,
          Multiset.card_add, Multiset.card_zero, Multiset.filter_coe, Multiset.coe_card] at h2
        have hmul : M * (yc - 1) = (yc - 1) + (M - 1) * (yc - 1) := by
          have : M = 1 + (M - 1) := by clear * - hM4; omega
          conv_lhs => rw [this, Nat.add_mul, one_mul]
        have hcl_ge1 : 1 ≤ (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length := hcl_yc_pos
        have hmul2 : (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length * (xb - yc - 1) =
            (xb - yc - 1) + ((c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length - 1) * (xb - yc - 1) := by
          have : (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length =
              1 + ((c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length - 1) := by clear * - hcl_ge1; omega
          conv_lhs => rw [this, Nat.add_mul, one_mul]
        have hcl_sub : (cn.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length =
            (c.filter (fun z => decide (z.deg = yc ∧ z.ops = []))).length - 1 := by clear * - h1; omega
        rw [hcl_sub]
        rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp, h0⟩
        · have hc0'_gt : yc < c0'.deg := by dsimp only [c0']; dsimp only [D] at hc0_deg; change bj.deg < _ at hlt; clear * - hlt hbj_ge_xb hyc_xb hc0_deg hcj_deg; omega
          have hn2 : ¬ (c0'.deg = yc ∧ c0'.ops ≠ []) := fun h => by clear * - h hc0'_gt; omega
          simp only [hn2, ↓reduceIte, Multiset.card_zero] at h2
          clear * - h2 hdrain_bud hmul hmul2 hbj_ge_xb hbj_sr hyc2 hyc_xb; omega
        · simp only [special5, decide_eq_true_eq] at hsp
          have hbj5 : bj.deg = 5 := by rw [hbj_eq0 h0]; exact hsp.2.2.1
          split_ifs at h2
          · simp only [Multiset.card_singleton] at h2; clear * - h2 hdrain_bud hmul hmul2 hbj5 hbj_sr hsp; omega
          · simp only [Multiset.card_zero] at h2; clear * - h2 hdrain_bud hmul hmul2 hbj5 hbj_sr hsp; omega
      have hbn0_le : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
        rw [← heq]; exact hb_dom i (by clear * - hi hbl; omega)
      have hbgap' : ∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + yc := fun it hit hne =>
        le_trans hbn0_le (hbgap it (hbn_sub it hit) hne)
      have hcOgap' : ∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg →
          (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := fun it hit hOp h3 => by
        rcases hcn_mem it hit with rfl | hin
        · dsimp only [c0']; dsimp only [D] at hc0_deg; clear * - hcn0_le hc0_deg hcj_deg hbj_ge_xb hbj_le_c0 hyc_xb hbj_le_gap hbn_last_ge; omega
        · have h1 := hcOgap it hin hOp h3; clear * - h1 hcn0_le hbn_last_ge; omega
      have hc0gap' : ∀ it ∈ cn, it.ops ≠ [] → s5ItemO it = 0 → 3 ≤ it.deg →
          (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + (bn[M - 1 - 1]'(by clear * - hM4 hbnl; omega)).deg := fun it hit hne hO0 h3 => by
        rcases hcn_mem it hit with rfl | hin
        · exfalso; clear * - hc0'_O hO0; omega
        · have h1 := hc0gap it hin hne hO0 h3; clear * - h1 hcn0_le hbn_last_ge; omega
      have hcn_u1_eq : s5ItemsU1 cn = s5ItemsU1 c := by
        have hcn_eq' : (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) := hcn_eq
        have h1 := congrArg (fun ms : Multiset S5Item => (ms.map s5ItemU1).sum) hcn_eq'
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        have hc0'_u1' : s5ItemU1 c0' = s5ItemU1 c0 := hc0'_u1
        have hcj_u1' : s5ItemU1 cj = 0 := hcj_u1_0
        dsimp only [s5ItemsU1]; clear * - h1 hcj_u1' hc0'_u1'; omega
      have hc2inv' : ∀ z ∈ cn, z.deg = 2 →
          z.dF ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).dF + 2 ∨
          (∃ w ∈ cn, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨ (s5ItemO z = 0 ∧ 2 * z.u1 ≤ s5ItemsU1 cn + 1) := fun z hz hzd2 => by
        rcases hcn_mem z hz with rfl | hin
        · have hsp : special5 = true := by
            rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp, _⟩
            · exfalso; dsimp only [c0'] at hzd2; dsimp only [D] at hc0_deg; change bj.deg < _ at hlt; clear * - hlt hbj_ge_xb hyc_xb hc0_deg hcj_deg hzd2 hyc2; omega
            · exact hsp
          have hhc_pos := hsp_k5 hsp
          have hbj_u0 : bj.u1 = 0 := by
            rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp', h0⟩
            · exfalso; dsimp only [c0'] at hzd2; dsimp only [D] at hc0_deg; change bj.deg < _ at hlt; clear * - hlt hbj_ge_xb hyc_xb hc0_deg hcj_deg hzd2 hyc2; omega
            · simp only [special5, decide_eq_true_eq] at hsp'; rw [hbj_eq0 h0]; exact hsp'.2.2.2.2.1
          have hcn_df_ge := s5_pairC_c0_dF_mono c cn op hM4 hcl hcnl hclex hcnlex hhcM hjcM hhc_deg hhc_max
            (by clear * - hjc_deg hc0_gt_xb hyc_xb; omega) (by clear * - hbj_ge_xb hcj_deg hyc_xb; omega)
            hcn_eq hc0'_in (fun h0 => absurd h0 hhc_pos.ne')
          have hc0_le_top : c0.dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF := by
            have hrel := List.pairwise_iff_getElem.mp hclex 0 hc (by clear * - hM4 hcl; omega) (by clear * - hhcM hcl; omega) hhc_pos
            dsimp only [s5LexItems] at hrel
            change ((c)[0]'(by clear * - hM4 hcl; omega)).deg > c0.deg ∨
              (((c)[0]'(by clear * - hM4 hcl; omega)).deg = c0.deg ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≥ c0.dF) at hrel
            dsimp only [D] at hc0_deg; clear * - hrel hc0_deg; omega
          have hc0'_df : c0'.dF = c0.dF + 2 := by
            simp only [c0', S5Item.dF, s5OpsDF, hop_df2, hbj_u0]; clear * -; omega
          exact Or.inl (by clear * - hc0'_df hc0_le_top hcn_df_ge; omega)
        · rcases hc2inv z hin hzd2 with hle0 | ⟨w, hw_in, hw3, hzw⟩ | ⟨hO0, h2u1⟩
          · by_cases hhc0 : hc = 0
            · have hc0'_ge3 : 3 ≤ c0'.deg := by
                rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp, _⟩
                · dsimp only [c0']; dsimp only [D] at hc0_deg; change bj.deg < _ at hlt; clear * - hlt hbj_ge_xb hyc_xb hc0_deg hcj_deg hyc2; omega
                · exfalso; have := hsp_k5 hsp; clear * - this hhc0; omega
              have hc0_eq : c0 = (c)[0]'(by clear * - hM4 hcl; omega) := by dsimp only [c0]; congr 1
              have hc0'_df : c0'.dF = ((c)[0]'(by clear * - hM4 hcl; omega)).dF + (2 + bj.u1) := by
                simp only [c0', S5Item.dF, s5OpsDF, hop_df2, hc0_eq]; clear * -; omega
              exact Or.inr (Or.inl ⟨c0', hc0'_in, hc0'_ge3, by clear * - hle0 hc0'_df; omega⟩)
            · have hcn_df_ge := s5_pairC_c0_dF_mono c cn op hM4 hcl hcnl hclex hcnlex hhcM hjcM hhc_deg hhc_max
                (by clear * - hjc_deg hc0_gt_xb hyc_xb; omega) (by clear * - hbj_ge_xb hcj_deg hyc_xb; omega)
                hcn_eq hc0'_in (fun h0 => absurd h0 hhc0)
              exact Or.inl (by clear * - hle0 hcn_df_ge; omega)
          · by_cases hw_c0 : w = c0
            · subst hw_c0
              by_cases hc0'_ge3 : 3 ≤ c0'.deg
              · have hc0'_df : c0'.dF = c0.dF + (2 + bj.u1) := by
                  simp only [c0', S5Item.dF, s5OpsDF, hop_df2]; clear * -; omega
                exact Or.inr (Or.inl ⟨c0', hc0'_in, hc0'_ge3, by clear * - hzw hc0'_df; omega⟩)
              · have hsp : special5 = true := by
                  rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp, _⟩
                  · exfalso; dsimp only [c0'] at hc0'_ge3; dsimp only [D] at hc0_deg; change bj.deg < _ at hlt; clear * - hlt hbj_ge_xb hyc_xb hc0_deg hcj_deg hc0'_ge3 hyc2; omega
                  · exact hsp
                have hhc_pos := hsp_k5 hsp
                have hcn_df_ge := s5_pairC_c0_dF_mono c cn op hM4 hcl hcnl hclex hcnlex hhcM hjcM hhc_deg hhc_max
                  (by clear * - hjc_deg hc0_gt_xb hyc_xb; omega) (by clear * - hbj_ge_xb hcj_deg hyc_xb; omega)
                  hcn_eq hc0'_in (fun h0 => absurd h0 hhc_pos.ne')
                have hc0_le_top : c0.dF ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).dF := by
                  have hrel := List.pairwise_iff_getElem.mp hclex 0 hc (by clear * - hM4 hcl; omega) (by clear * - hhcM hcl; omega) hhc_pos
                  dsimp only [s5LexItems] at hrel
                  change ((c)[0]'(by clear * - hM4 hcl; omega)).deg > c0.deg ∨
                    (((c)[0]'(by clear * - hM4 hcl; omega)).deg = c0.deg ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).dF ≥ c0.dF) at hrel
                  dsimp only [D] at hc0_deg; clear * - hrel hc0_deg; omega
                exact Or.inl (by clear * - hzw hc0_le_top hcn_df_ge; omega)
            · have hyc_eq2 : yc = 2 := by have := hc_ge z hin; clear * - this hzd2 hyc2; omega
              have hw_ne_cj : w ≠ cj := fun h => by
                have := congrArg S5Item.deg h; rw [hcj_deg] at this
                clear * - this hw3 hyc_eq2; omega
              have hw_in_cn : w ∈ cn := by
                have hcnt := congrArg (fun ms : Multiset S5Item => ms.count w) hcn_eq
                change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)).count w =
                  (c0' ::ₘ (c : Multiset S5Item)).count w at hcnt
                simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
                rw [if_neg hw_ne_cj, if_neg hw_c0] at hcnt
                have hpos : 0 < c.count w := List.count_pos_iff.mpr hw_in
                exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
              exact Or.inr (Or.inl ⟨w, hw_in_cn, hw3, hzw⟩)
          · exact Or.inr (Or.inr ⟨hO0, by rw [hcn_u1_eq]; exact h2u1⟩)
      have hBhi_pos' : 1 ≤ B_hi1 → 2 + 2 * B_hi1 ≤ b₁ + c₁ ∧
          (B_hi1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF ∨ (4 ≤ xb ∧ ∃ w ∈ bn, B_hi1 ≤ w.dF)) := fun hBpos => by
        by_cases hle : B_hi ≤ bj.u1
        · have hB_eq : B_hi1 = bj.u1 := Nat.max_eq_right hle
          rw [hB_eq] at hBpos ⊢
          refine ⟨h2B_step, ?_⟩
          by_cases hxb4 : 4 ≤ xb
          · exact Or.inr ⟨hxb4, b[w_fin.val]'(by clear * - w_fin hbl; omega), hw_in_bn, by clear * - hw_df_ge hbj_u1_eq; omega⟩
          · left; have hxb_eq3 : xb = 3 := by clear * - hxb3 hxb4; omega
            have hyc_eq2 : yc = 2 := by clear * - hyc2 hyc_xb hxb_eq3; omega
            exact s5_drain_clean_step_b0_ge b c bn hM4 hb1 hc1 hbl hcl hbnl hblex hclex hbnlex hball hcall
              (fun it hit => by have := hb_ge it hit; clear * - this hxb_eq3; omega) hb1op
              (fun it hit hne => by have := hbgap it hit hne; clear * - this hyc_eq2; omega)
              hs1 hs2 hubb hover (by clear * - hc0_gt_xb hxb_eq3; omega) hjbM hBpos
              (by rcases hjb_p with ⟨hlt, _⟩ | ⟨hsp, h0⟩
                  · exact Or.inl hlt
                  · simp only [special5, decide_eq_true_eq] at hsp; exact Or.inr ⟨hsp.2.2.2.2.1, h0⟩)
              (fun i hi hlt hsr => hjb_min ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hlt, hsr⟩⟩))
              (fun hb5 hc5 hu0 hlt5 hsr3 => by
                have hsp_t : special5 = true := by
                  dsimp only [special5]; rw [decide_eq_true_eq]
                  exact ⟨hxb_eq3, hyc_eq2, hb5, hc5, hu0, hlt5, hsr3⟩
                exact hjb_min ⟨0, by clear * - hM4; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hsp_t, rfl⟩⟩))
              hbn_sub hbn_eq
        · have hB_eq : B_hi1 = B_hi := Nat.max_eq_left (by clear * - hle; omega)
          rw [hB_eq] at hBpos ⊢
          rcases hBhi_pos hBpos with ⟨hcapB, hB0_or⟩
          refine ⟨hcapB, ?_⟩
          rcases hB0_or with hB0 | ⟨hxb4, w, hw_in, hwB⟩
          · left
            have hb0_ne_bj : b[0]'(by clear * - hM4 hbl; omega) ≠ bj := fun h => by
              have := congrArg S5Item.dF h; clear * - this hB0 hbj_u1_eq hle; omega
            have hb0_in_bn : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
              have hcnt := congrArg (fun ms : Multiset S5Item => ms.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_eq
              simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
              rw [if_neg hb0_ne_bj] at hcnt
              have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
              exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
            have hbn0_le_b0 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg :=
              hbn0_le
            rcases List.getElem_of_mem hb0_in_bn with ⟨k, hk, hk_eq⟩
            have hb0_df_le : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
              by_cases hkz : k = 0
              · subst hkz; rw [hk_eq]
              · have hrel := List.pairwise_iff_getElem.mp hbnlex 0 k (by clear * - hM4 hbnl; omega) hk (by clear * - hkz; omega)
                dsimp only [s5LexItems] at hrel; rw [hk_eq] at hrel; clear * - hrel hbn0_le_b0; omega
            clear * - hB0 hb0_df_le; omega
          · right; refine ⟨hxb4, w, ?_, hwB⟩
            have hw_ne_bj : w ≠ bj := fun h => by
              have := congrArg S5Item.dF h; clear * - this hwB hbj_u1_eq hle; omega
            have hcnt := congrArg (fun ms : Multiset S5Item => ms.count w) hbn_eq
            simp only [Multiset.count_cons, Multiset.coe_count] at hcnt
            rw [if_neg hw_ne_bj] at hcnt
            have hpos : 0 < b.count w := List.count_pos_iff.mpr hw_in
            exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
      have hna3' : ¬ ((∀ it ∈ bn, it.deg = 3) ∧ (∀ it ∈ cn, it.deg = 3) ∧ sr - (bj.deg - 2) = M - 1 - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
        rintro ⟨hbn3, hcn3, hsr3, _, _⟩
        have hyc_eq2 : yc = 2 := by
          have := hbn3 _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))
          have h2 := hb_ge _ (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)))
          clear * - this h2 hyc2 hyc_xb; omega
        exact s5_pairC_hna3_contra b c bn cn hM4 hbl hcl hbnl hcnl hbpw hcpw hcall
          (fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega) hjbM hhcM hjcM
          hhc_deg (by change cj.deg = 2; clear * - hcj_deg hyc_eq2; omega) hbj_le_c0 hbj_sr hover
          (by change c0.deg - (bj.deg - cj.deg) = c0.deg - (bj.deg - 2); clear * - hcj_deg hyc_eq2; omega) hc0'_in hbn_eq hcn_eq hbn3 hcn3 hsr3
      have hcn_df2 : 2 ≤ s5ItemsDF cn := by
        have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hc0'_in)
        have hc0'_df : c0'.dF = c0.dF + (2 + bj.u1) := by
          simp only [c0', S5Item.dF, s5OpsDF, hop_df2]; clear * -; omega
        dsimp only [s5ItemsDF]; clear * - hle hc0'_df; omega
      rcases ih (M := M - 1) (b₁ := b₁) (c₁ := c₁) (sr := sr - (bj.deg - 2)) (xb := xb) (yc := yc)
          (Dm := Dm1) (B_hi := B_hi1) bn cn
          (by clear * - hMle hM4; omega) (by clear * - hM4; omega) hb1 hc1 hyc2 hyc_xb
          (by dsimp only [Dm1]; clear * - hDm1; omega) hbnl hcnl hbnlex hcnlex
          hbn_all hcn_all (fun it hit => hb_ge it (hbn_sub it hit)) hcn_ge_yc hcn0
          hbn_op1 (fun it hit q hq => by
            have h := hcn_ops it hit q hq
            exact ⟨h.1, le_trans h.2 (by dsimp only [Dm1]; clear * - hcj_u1_0; omega)⟩)
          hbgap' hcOgap' hc0gap' hc2inv' hdrain_bud'
          (by dsimp only [Dm1, B_hi1]; clear * - hDm_le; omega) hBhi_pos'
          (fun h3 => by
            have h := hDm3_O (by dsimp only [Dm1] at h3; clear * - h3 hcj_u1_0; omega)
            rcases h with ⟨y, hy_in, hy_O⟩
            exact ⟨y, hy_in, by dsimp only [Dm1]; clear * - hy_O hcj_u1_0; omega⟩)
          hna3' hs1' hs2' hsrc' hsrb' hhubb' with
        ⟨bf, cf, M', srf, Dm', B_hi', hM3', hM'le, hbfl', hcfl', hDm'1, hbflex', hcflex',
         hbfall', hcfall', hbf_ge', hcf_ge', hcf0', hbf1', hcfops', hbfgap', hcfOgap', hcf0gap',
         hcf2inv', hDm'le, hBhi_pos_f, hDm'3, hna3_f, _, hbf_df_le, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
         hsrcf, hsrbf, hhubbf, hdonef⟩
      have hbn_df_le : s5ItemsDF bn ≤ s5ItemsDF b := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_eq
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        dsimp only [s5ItemsDF]; clear * - h1; omega
      have hcf_df2 : 2 ≤ s5ItemsDF cf := by clear * - hdff hM'le hbf_df_le hcn_df2; omega
      have hM'le' : M' ≤ M := by clear * - hM'le hM4; omega
      have hwm_f := hwmf.trans hwm'
      have hcm_f := hcmf.trans hcm'
      have hds_f := hdsf.trans hds'
      have hdf_f : (2 * M' + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c := by
        clear * - hdff hdf'; omega
      exact ⟨bf, cf, M', srf, Dm', B_hi', hM3', hM'le', hbfl', hcfl', hDm'1,
        hbflex', hcflex', hbfall', hcfall', hbf_ge', hcf_ge', hcf0', hbf1', hcfops', hbfgap',
        hcfOgap', hcf0gap', hcf2inv', hDm'le, hBhi_pos_f, hDm'3, hna3_f, fun _ _ => hcf_df2,
        le_trans hbf_df_le hbn_df_le,
        hs1f, hs2f, hwm_f, hcm_f, hds_f, hdf_f, hsrcf, hsrbf, hhubbf, hdonef⟩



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


private lemma s5_F3A_drain_clean {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg)
    (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1)
    (hyc_lt_xb : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg < (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg)
    (hdrain_bud : 1 + sr + (cf.filter (fun z => decide (z.deg = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ∧ z.ops ≠ []))).length ≤
      M * ((cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg - 1) +
      (cf.filter (fun z => decide (z.deg = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ∧ z.ops = []))).length *
        ((bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg - (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg - 1))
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
  have _ := hbf0
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  let yc := (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hbf_ge : ∀ it ∈ bf, xb ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM4 hbfl; omega)
  have hcf_ge : ∀ it ∈ cf, yc ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM4 hcfl; omega)
  have hyc2 : 2 ≤ yc := (hcf_all _ (List.getElem_mem _)).1
  have hxb3 : 3 ≤ xb := by clear * - hyc2 hyc_lt_xb; omega
  have hna3_0 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨hb3, hc3, _⟩
    have h1 := hb3 _ (List.getElem_mem (l := bf) (n := M - 1) (by clear * - hM4 hbfl; omega))
    have h2 := hc3 _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM4 hcfl; omega))
    clear * - h1 h2 hyc_lt_xb; omega
  rcases s5_F3A_drain_clean_loop M (Dm := 1) (B_hi := 0) bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hyc2 hyc_lt_xb (by omega)
      hbfl hcfl hbflex hcflex hbf_all hcf_all hbf_ge hcf_ge hcf0 hbf_op1
      (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hbf_gap
      (fun it hit hO _ => by exfalso; have := (s5Item_u1_only_O0 it (hcf_op1 it hit)).1; clear * - this hO; omega)
      (fun it hit hne _ _ => hcf_gap it hit hne)
      (fun z hz hd2 => Or.inr (Or.inr ⟨(s5Item_u1_only_O0 z (hcf_op1 z hz)).1, by
        have hzu : z.dF = z.u1 := (s5Item_u1_only_O0 z (hcf_op1 z hz)).2.symm
        have hcf_u1 : s5ItemsDF cf = s5ItemsU1 cf := by
          dsimp only [s5ItemsDF, s5ItemsU1]; congr 1
          exact List.map_congr_left (fun a ha => (s5Item_u1_only_O0 a (hcf_op1 a ha)).2.symm)
        rw [← hcf_u1, ← hzu]
        rcases hcf_d2 z hz hd2 with h0 | ⟨w, hw_er, hzw⟩
        · omega
        · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr hz)
          have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
          rw [Multiset.coe_erase] at hsum
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
          have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
          dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega⟩))
      hdrain_bud (by omega) (fun h => by clear * - h; omega) (fun h => by clear * - h; omega)
      hna3_0 hs1 hs2 hsrc hsrb hub_b with
    ⟨bf', cf', M', srf, Dm', B_hi', hM3', hM'le, hbfl', hcfl', hDm'1, hbflex', hcflex',
     hbfall', hcfall', hbf_ge', hcf_ge', hcf0', hbf1', hcfops', hbfgap', hcfOgap', hcf0gap',
     hcf2inv', hDm'le, hBhi_pos', hDm'3, hna3', hcf_df2_fn, _, hs1', hs2', hwm', hcm', hds', hdf',
     hsrc', hsrb', hubb', hdone'⟩
  have hcf_df2 : 2 ≤ s5ItemsDF cf' := hcf_df2_fn hover hM4
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF bf' + s5ItemsDF cf' + b₁ + c₁ := by clear * - hsum_f hdf'; omega
  have hd' : d = p + q + t + srf + s5ItemsDS bf' + s5ItemsDS cf' := by clear * - hd hds'; omega
  have hbf0' : 3 ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).deg :=
    le_trans hxb3 (hbf_ge' _ (List.getElem_mem _))
  have hbfd2' : ∀ z ∈ bf', z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf'.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
    exfalso; have := hbf_ge' z hz; clear * - this h2 hxb3; omega
  have hsol : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS bf' + s5ItemsDS cf') 1 ∧
      fullCycleType y = s5ItemsWMs bf' + s5ItemsBExt bf' + s5ItemsBExt cf' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf' + s5ItemsCExt bf' + s5ItemsCExt cf' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hDm2 : Dm' ≤ 2
    · exact s5_F3A_terminal_Dm2_gen hM3' hp2 hpq hq3 hqt hb1 hc1 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' hbf0' hcfall' hcf0'
        (fun it hit op hop => by rw [hbf1' it hit op hop]; omega)
        (fun it hit op hop => le_trans (hcfops' it hit op hop).2 hDm2)
        hs1' hs2' hsum_f' hsrc' hsrb'
        (fun i hi h2 => by exfalso; have := hbf_ge' _ (List.getElem_mem (l := bf') (n := i) (by clear * - hi hbfl'; omega)); clear * - this h2 hxb3; omega)
        (fun i hi h2 => by
          rcases hcf2inv' _ (List.getElem_mem (l := cf') (n := i) (by clear * - hi hcfl'; omega)) h2 with hle | ⟨w, hw_in, hw3, hzw⟩ | ⟨hO0, h2u1⟩
          · have hipos : 0 < i := by
              by_contra hz; have h0 : i = 0 := by clear * - hz; omega
              subst h0; clear * - h2 hcf0'; omega
            have hsum2 : (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF + (cf'[i]'(by clear * - hi hcfl'; omega)).dF ≤ s5ItemsDF cf' := by
              have h1 : (cf'.map S5Item.dF).sum = ∑ j : Fin M', (cf'[j.val]'(by clear * - j hcfl'; omega)).dF := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl']); intro j hj _; simp
              dsimp only [s5ItemsDF]; rw [h1]
              have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cf'[j.val]'(by clear * - j hcfl'; omega)).dF)
                (Finset.subset_univ ({⟨0, by clear * - hM3'; omega⟩, ⟨i, hi⟩} : Finset (Fin M')))
              rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hipos; omega)] at hsub; exact hsub
            clear * - hle hsum2; omega
          · rcases List.getElem_of_mem hw_in with ⟨kw, hkw, rfl⟩
            have hne : kw ≠ i := fun h => by subst h; clear * - hw3 h2; omega
            have hsum2 : (cf'[kw]'hkw).dF + (cf'[i]'(by clear * - hi hcfl'; omega)).dF ≤ s5ItemsDF cf' := by
              have h1 : (cf'.map S5Item.dF).sum = ∑ j : Fin M', (cf'[j.val]'(by clear * - j hcfl'; omega)).dF := by
                rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl']); intro j hj _; simp
              dsimp only [s5ItemsDF]; rw [h1]
              have hsub := Finset.sum_le_sum_of_subset (f := fun j : Fin M' => (cf'[j.val]'(by clear * - j hcfl'; omega)).dF)
                (Finset.subset_univ ({⟨kw, by clear * - hkw hcfl'; omega⟩, ⟨i, hi⟩} : Finset (Fin M')))
              rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; exact hne this)] at hsub; exact hsub
            clear * - hzw hsum2; omega
          · have hsp := s5Item_dF_eq_u1_add_O (cf'[i]'(by clear * - hi hcfl'; omega))
              (fun op hop => (hcfops' _ (List.getElem_mem _) op hop).1)
            have hu1_le : s5ItemsU1 cf' ≤ s5ItemsDF cf' :=
              s5ItemsU1_le_dF cf' (fun it hit op hop => (hcfops' it hit op hop).1)
            clear * - hO0 h2u1 hsp hu1_le; omega)
        (Or.inl (fun it hit h2 => by exfalso; have := hbf_ge' it hit; clear * - this h2 hxb3; omega))
        (fun hD0 => by exfalso; clear * - hD0 hcf_df2; omega) hna3' hdone' hd'
    · have hDm3 : 3 ≤ Dm' := by clear * - hDm2; omega
      have hBpos : 1 ≤ B_hi' := by clear * - hDm3 hDm'le; omega
      rcases hBhi_pos' hBpos with ⟨hcapB, hBhub⟩
      rcases hDm'3 hDm3 with ⟨y_dm, hy_dm_in, hy_dm_O⟩
      have hCap0 : 2 * (Dm' - 1) ≤ b₁ + c₁ + s5ItemsDF bf' + s5ItemsU1 cf' := by clear * - hcapB hDm'le; omega
      have hDc_ge : s5ItemsU1 cf' + Dm' ≤ s5ItemsDF cf' :=
        s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hcfops' it hit op hop).1) ⟨y_dm, hy_dm_in, hy_dm_O⟩
      have hbf_gap' : ∀ it ∈ bf', 3 ≤ it.deg → (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF < it.dF →
          (bf'[0]'(by clear * - hM3' hbfl'; omega)).deg ≤ it.deg + (cf'[M' - 1]'(by clear * - hM3' hcfl'; omega)).deg :=
        fun it hit _ hgt => by
          have hne : it.ops ≠ [] := fun hnil => by simp [S5Item.dF, hnil, s5OpsDF] at hgt
          have h1 := hbfgap' it hit hne
          have h2 := hcf_ge' _ (List.getElem_mem (l := cf') (n := M' - 1) (by clear * - hM3' hcfl'; omega))
          clear * - h1 h2; omega
      have hcf_gap' : ∀ it ∈ cf', 3 ≤ it.deg → ((cf'[0]'(by clear * - hM3' hcfl'; omega)).dF + Dm' < it.dF ∨
          (¬ (Dm' - 2 ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF) ∧ (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF < it.dF)) →
          (cf'[0]'(by clear * - hM3' hcfl'; omega)).deg ≤ it.deg + (bf'[M' - 1]'(by clear * - hM3' hbfl'; omega)).deg :=
        fun it hit h3 hgt => by
          by_cases hO : 0 < s5ItemO it
          · exact hcfOgap' it hit hO h3
          · have hO0 : s5ItemO it = 0 := by clear * - hO; omega
            have hne : it.ops ≠ [] := fun hnil => by
              have h0 : it.dF = 0 := by simp [S5Item.dF, hnil, s5OpsDF]
              rcases hgt with h1 | ⟨_, h2⟩
              · clear * - h0 h1; omega
              · clear * - h0 h2; omega
            exact hcf0gap' it hit hne hO0 h3
      have hcf_dom_ex : ∀ it ∈ cf', (∃ w ∈ cf', 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm') ∨
          (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm' ≤ s5ItemsDF cf' + 1) := fun it hit => by
        by_cases h3 : 3 ≤ it.deg
        · exact Or.inl ⟨it, hit, h3, by omega⟩
        · have hd2 : it.deg = 2 := by have := (hcfall' it hit).1; clear * - this h3; omega
          rcases hcf2inv' it hit hd2 with hle | ⟨w, hw_in, hw3, hzw⟩ | ⟨hO0, h2u1⟩
          · exact Or.inl ⟨cf'[0]'(by clear * - hM3' hcfl'; omega), List.getElem_mem _, hcf0', by clear * - hle hDm3; omega⟩
          · exact Or.inl ⟨w, hw_in, hw3, by clear * - hzw; omega⟩
          · have hsp := s5Item_dF_eq_u1_add_O it (fun op hop => (hcfops' it hit op hop).1)
            exact Or.inr ⟨hd2, hO0, by clear * - hO0 h2u1 hsp hDc_ge; omega⟩
      have hcf_d2_top : ∀ z ∈ cf', z.deg = 2 → z.dF ≤ (cf'[0]'(by clear * - hM3' hcfl'; omega)).dF + Dm' ∨
          (∃ w ∈ cf', 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
          (s5ItemO z = 0 ∧ 2 * z.dF + Dm' ≤ s5ItemsDF cf' + 1) := fun z hz hd2 => by
        rcases hcf2inv' z hz hd2 with hle | hw | ⟨hO0, h2u1⟩
        · exact Or.inl (by clear * - hle hDm3; omega)
        · exact Or.inr (Or.inl hw)
        · have hsp := s5Item_dF_eq_u1_add_O z (fun op hop => (hcfops' z hz op hop).1)
          exact Or.inr (Or.inr ⟨hO0, by clear * - hO0 h2u1 hsp hDc_ge; omega⟩)
      exact s5_F3A_terminal_Dmge3_bswap hM3' hp2 hpq hq3 hqt hb1 hc1 hDm3 bf' cf' hbfl' hcfl'
        hbflex' hcflex' hbfall' hcfall' hbf0' hcf0' hbf1' hcfops' hbfd2' hbf_gap' hcf_gap'
        (by
          rcases hBhub with h0 | ⟨hxb4, w, hw_in, hwB⟩
          · exact Or.inl (show Dm' - 2 ≤ (bf'[0]'(by clear * - hM3' hbfl'; omega)).dF by clear * - h0 hDm'le; omega)
          · exact Or.inr (Or.inl ⟨w, hw_in, Or.inr (Or.inl ⟨le_trans hxb4 (hbf_ge' w hw_in), by clear * - hwB hDm'le; omega⟩)⟩))
        ⟨hCap0, fun it_b hit_b it_c hit_c => by
          have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit_b)
          have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hit_c)
          dsimp only [s5ItemsDF, s5ItemsU1, S5Item.u1] at hb hc ⊢; clear * - hcapB hDm'le hb hc; omega⟩
        (by clear * - hCap0 hDc_ge hDm3; omega) (by clear * - hDc_ge; omega) hcf_dom_ex hcf_d2_top
        hs1' hs2' hsum_f' hsrc' hsrb' hubb' hna3' hdone' hd'
  rcases hsol with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hds'], by rw [hy, hwm'], by rw [hz, hcm'], hxyz, htr⟩





end

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hbH5 hcH5 hbL3 _ _ _ hbr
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
  have hbf_att : ∀ it ∈ bf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachC x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (f3aFlatToItem_props true r).2.2.2.2.2.2.2.2 op hop
  have hcf_att : ∀ it ∈ cf, ∀ op ∈ it.ops, ∃ x, op = S5Op.attachW x [] := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩; simpa using (f3aFlatToItem_props false r).2.2.2.2.2.2.2.2 op hop
  rcases s5_items_att_u1_eq_dF bf (fun it hit op hop => Or.inl (hbf_att it hit op hop)) with
    ⟨hb_sym, hbf_op1, _, hbu1_eq, hbu1_sum⟩
  rcases s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop)) with
    ⟨hc_sym, hcf_op1, _, hcu1_eq, hcu1_sum⟩
  have hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by rw [hbH_eq] at hbH5; simpa [bf, f3aFlatToItem] using hbH5
  have hcf0_5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by rw [hcH_eq] at hcH5; simpa [cf, f3aFlatToItem] using hcH5
  have hbf0 : 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by clear * - hbf0_5; omega
  have hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by clear * - hcf0_5; omega
  have hxb3 : 3 ≤ (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := by rw [hbL_eq] at hbL3; simpa [bf, f3aFlatToItem] using hbL3
  have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, f3aFlatToItem] using h
  have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1 := fun z hz hz2 => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    rcases hokb.2.2 r hr hz2 with h0 | ⟨w, hw, hw3, hwle⟩
    · exact Or.inl (by rw [(f3aFlatToItem_props true r).2.2.1, h0]; rfl)
    · exact Or.inr ⟨f3aFlatToItem true w, List.mem_map_of_mem hw, hw3, by rw [(f3aFlatToItem_props true r).2.2.1, (f3aFlatToItem_props true w).2.2.1]; exact hwle⟩
  have hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF + 1 := fun z hz hz2 => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    rcases hokc.2.2 r hr hz2 with h0 | ⟨w, hw, hw3, hwle⟩
    · exact Or.inl (by rw [(f3aFlatToItem_props false r).2.2.1, h0]; rfl)
    · exact Or.inr ⟨f3aFlatToItem false w, List.mem_map_of_mem hw, hw3, by rw [(f3aFlatToItem_props false r).2.2.1, (f3aFlatToItem_props false w).2.2.1]; exact hwle⟩
  have hbf_d2_er : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
    rcases hbf_d2 z hz hz2 with h0 | ⟨w, hw, hw3, hwle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨w, (List.mem_erase_of_ne (fun h => by subst h; clear * - hw3 hz2; omega)).mpr hw, hwle⟩
  have hcf_d2_er : ∀ z ∈ cf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ cf.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
    rcases hcf_d2 z hz hz2 with h0 | ⟨w, hw, hw3, hwle⟩
    · exact Or.inl h0
    · exact Or.inr ⟨w, (List.mem_erase_of_ne (fun h => by subst h; clear * - hw3 hz2; omega)).mpr hw, hwle⟩
  have hdcap_eq : s5DcapAll bf cf = (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
    have hmb : bf.map (fun it => it.deg - 2) = bF.map (·.1 - 2) := by simp [bf, f3aFlatToItem]
    have hmc : cf.map (fun it => it.deg - 2) = cF.map (·.1 - 2) := by simp [cf, f3aFlatToItem]
    rw [hmb, hmc] at h1; clear * - h1; omega
  have hover' : s5DcapAll bf cf < sr := by rw [hdcap_eq]; exact hover
  have hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ := by rw [hbfdeg]; exact hs1
  have hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ := by rw [hbfdeg, hcfdeg]; exact hs2
  have hsum_f' : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁ := by rw [hbfdf, hcfdf]; exact hsumf
  have hub_b_df : 3 + sr + s5ItemsDF bf ≤ M + b₁ := by rw [hbfdf]; exact hubb
  have hub_c_df : 3 + sr + s5ItemsDF cf ≤ M + c₁ := by rw [hcfdf]; exact hubc
  have hsrc : sr + 3 ≤ M + c₁ := by clear * - hub_c_df; omega
  have hsrb : sr + 3 ≤ M + b₁ := by clear * - hub_b_df; omega
  rcases s5ItemsFlip_agg bf hb_sym with ⟨hfl_bl, hfl_bdg, hfl_bdf, hfl_bds, hfl_bu1, _, _, _, _⟩
  rcases s5ItemsFlip_agg cf hc_sym with ⟨hfl_cl, hfl_cdg, hfl_cdf, hfl_cds, hfl_cu1, _, _, _, _⟩
  have hdcap_fl : s5DcapAll (cf.map s5ItemFlip) (bf.map s5ItemFlip) = s5DcapAll bf cf := by
    have h1 := s5DcapAll_add_one_eq (M := M) (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by clear * - hM4; omega)
      (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
      (by simp only [List.getElem_map, s5ItemFlip]; exact hcf0)
      (by simp only [List.getElem_map, s5ItemFlip]; exact hbf0)
    have h2 := s5DcapAll_add_one_eq cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
    have h3 := s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl hcf0 hbf0
    have hmb : (bf.map s5ItemFlip).map (fun it => it.deg - 2) = bf.map (fun it => it.deg - 2) := by
      rw [List.map_map]; exact List.map_congr_left (fun _ _ => rfl)
    have hmc : (cf.map s5ItemFlip).map (fun it => it.deg - 2) = cf.map (fun it => it.deg - 2) := by
      rw [List.map_map]; exact List.map_congr_left (fun _ _ => rfl)
    rw [hmb, hmc] at h1; clear * - h1 h2 h3; omega
  have hbf_fl_valid : ∀ it ∈ bf.map s5ItemFlip, it.valid false := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.1 true (hbf_all a ha)
  have hcf_fl_valid : ∀ it ∈ cf.map s5ItemFlip, it.valid true := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; exact (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.1 false (hcf_all a ha)
  have hbf_fl_op1 : ∀ it ∈ bf.map s5ItemFlip, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    rcases (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdfq⟩
    rw [hdfq, hbf_op1 a ha q hq]
  have hcf_fl_op1 : ∀ it ∈ cf.map s5ItemFlip, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    rcases (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdfq⟩
    rw [hdfq, hcf_op1 a ha q hq]
  have hbf_fl_sym : ∀ it ∈ bf.map s5ItemFlip, s5OpsSym it.ops := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    exact (s5_att_ops_props (fun op hop => by
      rcases (s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, rfl, _⟩
      rcases hbf_att a ha q hq with ⟨x, rfl⟩; exact Or.inr ⟨x, rfl⟩)).1
  have hcf_fl_sym : ∀ it ∈ cf.map s5ItemFlip, s5OpsSym it.ops := fun it hit => by
    rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
    exact (s5_att_ops_props (fun op hop => by
      rcases (s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, rfl, _⟩
      rcases hcf_att a ha q hq with ⟨x, rfl⟩; exact Or.inl ⟨x, rfl⟩)).1
  have hcf_fl_d2_er : ∀ z ∈ cf.map s5ItemFlip, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ (cf.map s5ItemFlip).erase z, z.dF ≤ w.dF + 1 :=
    s5_flip_d2_inv cf hc_sym hcf_d2_er
  have hbf_fl_d2_er : ∀ z ∈ bf.map s5ItemFlip, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ (bf.map s5ItemFlip).erase z, z.dF ≤ w.dF + 1 :=
    s5_flip_d2_inv bf hb_sym hbf_d2_er
  have hfl_filt_d : ∀ (L : List S5Item) (D : ℕ), (∀ it ∈ L, s5OpsSym it.ops) →
      ((L.map s5ItemFlip).filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length =
      (L.filter (fun z => decide (z.deg = D ∧ z.ops ≠ []))).length := fun L D hs => by
    induction L with | nil => simp | cons a r ihr =>
      have ha := (s5ItemFlip_props a (hs a (by simp))).2.2.2.2.2.2.2.2.1
      have hr := ihr (fun x hx => hs x (by simp [hx]))
      simp only [List.map_cons, List.filter_cons, s5ItemFlip, decide_eq_true_eq]
      by_cases h1 : a.deg = D ∧ a.ops ≠ []
      · rw [if_pos ⟨h1.1, fun h => h1.2 (ha.mp h)⟩, if_pos h1]; simp only [List.length_cons, hr]
      · rw [if_neg (fun h => h1 ⟨h.1, fun h0 => h.2 (ha.mpr h0)⟩), if_neg h1, hr]
  have hfl_filt_c : ∀ (L : List S5Item) (D : ℕ), (∀ it ∈ L, s5OpsSym it.ops) →
      ((L.map s5ItemFlip).filter (fun z => decide (z.deg = D ∧ z.ops = []))).length =
      (L.filter (fun z => decide (z.deg = D ∧ z.ops = []))).length := fun L D hs => by
    induction L with | nil => simp | cons a r ihr =>
      have ha := (s5ItemFlip_props a (hs a (by simp))).2.2.2.2.2.2.2.2.1
      have hr := ihr (fun x hx => hs x (by simp [hx]))
      simp only [List.map_cons, List.filter_cons, s5ItemFlip, decide_eq_true_eq]
      by_cases h1 : a.deg = D ∧ a.ops = []
      · rw [if_pos ⟨h1.1, ha.mpr h1.2⟩, if_pos h1]; simp only [List.length_cons, hr]
      · rw [if_neg (fun h => h1 ⟨h.1, ha.mp h.2⟩), if_neg h1, hr]
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    rcases hbr with hdc1 | hdc2
    · rcases hdc1 with ⟨hlt, hbd⟩
      rw [hcL_eq, hbL_eq] at hlt hbd
      have hlt' : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg < (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg := by
        simpa [bf, cf, f3aFlatToItem] using hlt
      have hbd' : 1 + sr + (cf.filter (fun z => decide (z.deg = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ∧ z.ops ≠ []))).length ≤
          M * ((cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg - 1) +
          (cf.filter (fun z => decide (z.deg = (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg ∧ z.ops = []))).length *
            ((bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg - (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg - 1) := by
        dsimp only [bf, cf]; rw [f3a_filter_d_eq_countP, f3a_filter_c_eq_countP]; simpa [f3aFlatToItem] using hbd
      exact s5_F3A_drain_clean hM4 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
        hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_op1 hbf_gap hcf_gap hcf_d2_er
        hlt' hbd' hs1' hs2' hsum_f' hsrc hsrb hub_b_df hover' rfl
    · rcases hdc2 with ⟨hlt, hbd⟩
      rw [hcL_eq, hbL_eq] at hlt hbd
      have hlt' : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg < (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg := by
        simpa [bf, cf, f3aFlatToItem] using hlt
      have hbd' : 1 + sr + (bf.filter (fun z => decide (z.deg = (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ∧ z.ops ≠ []))).length ≤
          M * ((bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg - 1) +
          (bf.filter (fun z => decide (z.deg = (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg ∧ z.ops = []))).length *
            ((cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg - (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg - 1) := by
        dsimp only [bf, cf]; rw [f3a_filter_d_eq_countP, f3a_filter_c_eq_countP]; simpa [f3aFlatToItem] using hbd
      apply s5_F3A_flip_sol bf cf hb_sym hc_sym
      exact s5_F3A_drain_clean hM4 hp2 hpq hq3 hqt hc1 hb1
        (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
        (s5_flip_lex_pw cf hcflex hc_sym) (s5_flip_lex_pw bf hbflex hb_sym)
        hcf_fl_valid hbf_fl_valid (by simp [s5ItemFlip]; exact hcf0) (by simp [s5ItemFlip]; exact hbf0)
        hcf_fl_op1 hbf_fl_op1
        (fun it hit hne => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; simpa [s5ItemFlip] using hcf_gap a ha (fun h => hne ((s5ItemFlip_props a (hc_sym a ha)).2.2.2.2.2.2.2.2.1.mpr h)))
        (fun it hit hne => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; simpa [s5ItemFlip] using hbf_gap a ha (fun h => hne ((s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr h)))
        hbf_fl_d2_er
        (by simp [s5ItemFlip]; exact hlt')
        (by simp only [List.getElem_map, s5ItemFlip]; rw [hfl_filt_d bf _ hb_sym, hfl_filt_c bf _ hb_sym]; exact hbd')
        (by rw [hfl_cdg]; clear * - hs1' hs2'; omega) (by rw [hfl_cdg, hfl_bdg]; clear * - hs1' hs2'; omega)
        (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f'; omega) hsrb hsrc (by rw [hfl_cdf]; exact hub_c_df)
        (by rw [hdcap_fl]; exact hover') (by rw [hfl_cds, hfl_bds]; omega)
  rw [hbfds, hcfds] at hres
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, hx, by rw [hy, hbfwms, hbfbext0, hcfbext, add_zero], by rw [hz, hcfcms, hbfcext, hcfcext0, add_zero], hxyz, htr⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1
