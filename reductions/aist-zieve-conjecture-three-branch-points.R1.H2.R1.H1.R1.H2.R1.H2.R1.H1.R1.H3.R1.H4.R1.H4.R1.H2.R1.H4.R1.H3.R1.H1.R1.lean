import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H3.R1.H1 (dirty2_loop) Universal Reduction

Runs `s5_F3A_ge5_dirty2_loop` and reduces every exit state to:
- `H1`: universal `HI` leaf,
- `H2`: universal `THETA` leaf,
- `H3`: universal `DM2` leaf,
- `H4`: low-regime `dirty2` `Dm >= 3` certificate producer.
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1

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


private lemma s5g_lt0_ge2 {M n : ℕ} (h1 : n = M) (h2 : 2 ≤ M) : 0 < n := by omega

private lemma s5g_lt0_sub1_ge4 {M n : ℕ} (h1 : n = M - 1) (h2 : 4 ≤ M) : 0 < n := by omega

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


private lemma s5h_getElem_deg_le_of_le {L : List S5Item}
    (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) {i j : ℕ} (hij : i ≤ j) (hi : i < L.length) (hj : j < L.length) :
    (L[j]'hj).deg ≤ (L[i]'hi).deg := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact list_pairwise_ge_getElem hpw hlt hj


private lemma s5h_lt0_ge4 {α : Type*} {L : List α} {M : ℕ} (hL : L.length = M) (hM4 : 4 ≤ M) : 0 < L.length :=
  s5_lt0 hL (Nat.le_of_succ_le hM4)


private lemma s5h_lt_eq {α : Type*} {L : List α} {M i : ℕ} (hL : L.length = M) (hi : i < M) : i < L.length :=
  hL.symm ▸ hi


private lemma s5h_ltm1_ge4 {α : Type*} {L : List α} {M : ℕ} (hL : L.length = M) (hM4 : 4 ≤ M) : M - 1 < L.length := by
  omega


private lemma list_pairwise_getElem {α : Type*} {R : α → α → Prop} {L : List α}
    (h : List.Pairwise R L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    R (L[i]'(Nat.lt_trans hij hj)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp h i j (Nat.lt_trans hij hj) hj hij


private lemma s5h_itemU1_pairC (d d1 d2 : ℕ) (o1 o2 : List S5Op) (it : S5Item) :
    s5ItemU1 ⟨d, S5Op.pairC d1 d2 o1 o2 :: it.ops⟩ = s5ItemU1 it := by
  have hne : ¬ (2 + s5OpsDF o1 + s5OpsDF o2 = 1) := by omega
  simp [s5ItemU1, s5OpDF, hne]


private lemma s5_dcap_add_pos_diff {M : ℕ} (b c : List S5Item)
    (hM2 : 2 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
    (hb0 : 3 ≤ (b[0]'(by clear * - hM2 hbl; omega)).deg)
    (hc0 : 3 ≤ ((c)[0]'(by clear * - hM2 hcl; omega)).deg) :
    (s5DcapAll b c + 1) + (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) =
      (c.map S5Item.deg).sum - 2 * M := by
  have hd := s5DcapAll_add_one_eq b c (by clear * - hM2; omega) hbl hcl hb0 hc0
  have hzip_sum : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
      ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  have hcsum : (c.map S5Item.deg).sum - 2 * M = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    have h1 := list_sum_sub2_items c hc2
    have h2 : (c.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
    clear * - h1 h2 hcl; omega
  rw [hd, hzip_sum, hcsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
  have hc := hc2 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
  clear * - hb hc; omega


private lemma s5_band_ge_xb_impossible {M sr b₁ c₁ xb : ℕ} (b c : List S5Item)
    (hM3 : 3 ≤ M) (hxb3 : 3 ≤ xb) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hc_rng : ∀ it ∈ c, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hover : s5DcapAll b c < sr) : False := by
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := (hc_rng it hit).1; clear * - this hxb3; omega
  have hb0 : 3 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg := by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM3 hbl; omega))).1; clear * - this hxb3; omega
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg := by have := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM3 hcl; omega))).1; clear * - this hxb3; omega
  let a2 := (b.filter (fun z => decide (z.deg = xb + 2))).length
  let a1 := (b.filter (fun z => decide (z.deg = xb + 1))).length
  let k2 := (c.filter (fun z => decide (z.deg = xb + 2))).length
  let k1 := (c.filter (fun z => decide (z.deg = xb + 1))).length
  have hband_sum : ∀ (L : List S5Item), (∀ it ∈ L, xb ≤ it.deg ∧ it.deg ≤ xb + 2) →
      (L.map S5Item.deg).sum = L.length * xb + 2 * (L.filter (fun z => decide (z.deg = xb + 2))).length +
        (L.filter (fun z => decide (z.deg = xb + 1))).length ∧
      (L.filter (fun z => decide (z.deg = xb + 2))).length + (L.filter (fun z => decide (z.deg = xb + 1))).length ≤ L.length := by
    intro L hL; induction L with
    | nil => simp
    | cons x r ih =>
      have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, decide_eq_true_eq, Nat.add_mul, one_mul]
      clear * - hx ihr; split_ifs <;> (try simp only [List.length_cons]) <;> omega
  have hbs := hband_sum b hb_rng; rw [hbl] at hbs
  have hcs := hband_sum c hc_rng; rw [hcl] at hcs
  have hget_band : ∀ (L : List S5Item) (hL : L.length = M), List.Pairwise (fun a b => a.deg ≥ b.deg) L →
      (∀ it ∈ L, xb ≤ it.deg ∧ it.deg ≤ xb + 2) → ∀ i (hi : i < M),
      ((i < (L.filter (fun z => decide (z.deg = xb + 2))).length → (L[i]'(by clear * - hi hL; omega)).deg = xb + 2) ∧
       ((L.filter (fun z => decide (z.deg = xb + 2))).length ≤ i →
         i < (L.filter (fun z => decide (z.deg = xb + 2))).length + (L.filter (fun z => decide (z.deg = xb + 1))).length →
         (L[i]'(by clear * - hi hL; omega)).deg = xb + 1) ∧
       ((L.filter (fun z => decide (z.deg = xb + 2))).length + (L.filter (fun z => decide (z.deg = xb + 1))).length ≤ i →
         (L[i]'(by clear * - hi hL; omega)).deg = xb)) := by
    intro L hL hpw hR i hi
    have hge2 : (L.filter (fun z => decide (xb + 2 ≤ z.deg))).length = (L.filter (fun z => decide (z.deg = xb + 2))).length := by
      congr 1; apply List.filter_congr; intro z hz; have := hR z hz; simp; clear * - this; omega
    have hge1 : (L.filter (fun z => decide (xb + 1 ≤ z.deg))).length =
        (L.filter (fun z => decide (z.deg = xb + 2))).length + (L.filter (fun z => decide (z.deg = xb + 1))).length := by
      clear * - hR; induction L with
      | nil => simp
      | cons x r ih =>
        have hx := hR x (by simp); have ihr := ih (fun z hz => hR z (by simp [hz]))
        simp only [List.filter_cons, decide_eq_true_eq]
        clear * - hx ihr; split_ifs <;> (try simp only [List.length_cons]) <;> omega
    have htake : ∀ (D : ℕ) (k : ℕ) (hk : k < M),
        (k < (L.filter (fun z => decide (D ≤ z.deg))).length → D ≤ (L[k]'(by clear * - hk hL; omega)).deg) ∧
        ((L.filter (fun z => decide (D ≤ z.deg))).length ≤ k → (L[k]'(by clear * - hk hL; omega)).deg < D) := by
      intro D k hk
      constructor
      · intro hlt; by_contra hltD
        have hsub : (L.filter (fun z => decide (D ≤ z.deg))).length ≤ k := by
          have heq : L.filter (fun z => decide (D ≤ z.deg)) = (L.take k).filter (fun z => decide (D ≤ z.deg)) := by
            conv_lhs => rw [← List.take_append_drop k L]
            rw [List.filter_append]
            have hdrop : (L.drop k).filter (fun z => decide (D ≤ z.deg)) = [] := by
              rw [List.filter_eq_nil_iff]; intro z hz
              rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩
              rw [List.getElem_drop]
              have hle : (L[k + r]'(by simp at hr; clear * - hr hL; omega)).deg ≤ (L[k]'(by clear * - hk hL; omega)).deg := by
                cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hpw (i := k) (j := k + m + 1) (by omega) (by simp at hr; clear * - hr hL; omega)
              simp; clear * - hle hltD; omega
            rw [hdrop, List.append_nil]
          rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (D ≤ z.deg)) (L.take k)
          simp [hL, show min k M = k by clear * - hk; omega] at this; exact this
        clear * - hlt hsub; omega
      · intro hge; by_contra hgeD
        have hsub : k + 1 ≤ (L.filter (fun z => decide (D ≤ z.deg))).length := by
          have h1 : (L.take (k + 1)).filter (fun z => decide (D ≤ z.deg)) = L.take (k + 1) := by
            rw [List.filter_eq_self]; intro z hz
            rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩
            rw [List.getElem_take]
            have hge' : (L[k]'(by clear * - hk hL; omega)).deg ≤ (L[r]'(by simp at hr; clear * - hr hL; omega)).deg := by
              by_cases he : r = k; subst he; exact le_rfl
              exact list_pairwise_ge_getElem hpw (i := r) (j := k) (by simp at hr; clear * - hr he; omega) (by clear * - hk hL; omega)
            simp; clear * - hge' hgeD; omega
          have h2 : (L.take (k + 1)).length ≤ (L.filter (fun z => decide (D ≤ z.deg))).length := by
            conv_rhs => rw [← List.take_append_drop (k + 1) L]
            rw [List.filter_append, List.length_append, h1]; omega
          simp [hL, show min (k + 1) M = k + 1 by clear * - hk; omega] at h2; exact h2
        clear * - hge hsub; omega
    have hD2 := htake (xb + 2) i hi; rw [hge2] at hD2
    have hD1 := htake (xb + 1) i hi; rw [hge1] at hD1
    have hRi := hR _ (List.getElem_mem (l := L) (n := i) (by clear * - hi hL; omega))
    exact ⟨fun h => by have := hD2.1 h; clear * - this hRi; omega,
      fun h1 h2 => by have h1' := hD2.2 h1; have h2' := hD1.1 h2; clear * - h1' h2' hRi; omega,
      fun h => by have := hD1.2 h; clear * - this hRi; omega⟩
  have hgb := hget_band b hbl hbpw hb_rng
  have hgc := hget_band c hcl hcpw hc_rng
  have hdc_eq : s5DcapAll b c + 1 = M * (xb - 2) + min a2 k2 + min (a2 + a1) (k2 + k1) := by
    have hd := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hbl hcl hb0 hc0
    have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin M, ((xb - 2) + (if i.val < min a2 k2 then 1 else 0) + (if i.val < min (a2 + a1) (k2 + k1) then 1 else 0)) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _
      have hiM : i < M := by simp [hbl, hcl] at hi; exact hi
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
      have hbi := hgb i hiM; have hci := hgc i hiM
      by_cases hb_a2 : i < a2 <;> by_cases hb_a1 : i < a2 + a1 <;>
        by_cases hc_k2 : i < k2 <;> by_cases hc_k1 : i < k2 + k1
      all_goals
        try (have := hbi.1 hb_a2)
        try (have := hbi.2.1 (by omega) hb_a1)
        try (have := hbi.2.2 (by omega))
        try (have := hci.1 hc_k2)
        try (have := hci.2.1 (by omega) hc_k1)
        try (have := hci.2.2 (by omega))
        split_ifs <;> omega
    rw [hd, hzip, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_const : ∑ _i : Fin M, (xb - 2) = M * (xb - 2) := by simp
    have hsum_lt : ∀ m : ℕ, m ≤ M → (∑ i : Fin M, if i.val < m then 1 else 0) = m := fun m hm => by
      rw [Finset.sum_boole, Nat.cast_id]
      have hcard : (Finset.univ.filter (fun i : Fin M => i.val < m)).card = m := by
        have hbij : Finset.univ.filter (fun i : Fin M => i.val < m) =
            (Finset.range m).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this hm; omega⟩) := by
          ext ⟨k, hk⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.mk.injEq]
          exact ⟨fun h => ⟨⟨k, Finset.mem_range.mpr h⟩, rfl⟩, fun ⟨⟨r, hr⟩, heq⟩ => by subst heq; exact Finset.mem_range.mp hr⟩
        rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h))]
        simp
      exact hcard
    rw [hsum_const, hsum_lt (min a2 k2) (le_trans (Nat.min_le_left _ _) (by clear * - hbs; omega)),
      hsum_lt (min (a2 + a1) (k2 + k1)) (le_trans (Nat.min_le_left _ _) hbs.2)]
  have hMxb : M * (xb - 2) + 2 * M = M * xb := by
    rw [Nat.mul_comm 2 M, ← Nat.mul_add, Nat.sub_add_cancel (by clear * - hxb3; omega)]
  have hMxb3 : M * 3 ≤ M * xb := Nat.mul_le_mul_left M hxb3
  clear * - hbs hcs hdc_eq hMxb hMxb3 hs1 hs2 hsrc hsrb hover hb1 hc1 hxb3 hM3
  omega


private lemma s5_dirty2_k2_zero_clean3 {M sr b₁ c₁ xb : ℕ} (b c : List S5Item)
    (hM3 : 3 ≤ M) (hxb3 : 3 ≤ xb) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hc_rng : ∀ it ∈ c, 3 ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hover : s5DcapAll b c < sr) :
    xb = 4 ∧ M + c₁ + 1 ≤ sr + (c.filter (fun z => decide (z.deg = 3))).length := by
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := (hc_rng it hit).1; clear * - this; omega
  have hb0 : 3 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg := by have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM3 hbl; omega))).1; clear * - this hxb3; omega
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg := (hc_rng _ (List.getElem_mem _)).1
  by_cases hxb3_eq : xb = 3
  · exfalso; subst hxb3_eq
    exact s5_band_ge_xb_impossible b c hM3 le_rfl hb1 hc1 hbl hcl hbpw hcpw hb_rng hc_rng hs1 hs2 hsrc hsrb hover
  · by_cases hxb5 : 5 ≤ xb
    · exfalso
      have hpos := s5_dcap_add_pos_diff b c (by clear * - hM3; omega) hbl hcl hb2 hc2 hb0 hc0
      have hpt : ∀ i : Fin M, 1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
          min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
        have hb := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hc := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        clear * - hb hc hxb5; omega
      have hsum_pt := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_pt
      have hd := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hbl hcl hb0 hc0
      have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
          ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
      rw [← hzip, ← hd] at hsum_pt
      clear * - hpos hsum_pt hs1 hs2 hsrb hover hM3; omega
    · have hxb4 : xb = 4 := by clear * - hxb3 hxb3_eq hxb5; omega
      subst hxb4
      refine ⟨rfl, ?_⟩
      have hnot_ge4 : ¬ ∀ it ∈ c, 4 ≤ it.deg := fun hge4 =>
        s5_band_ge_xb_impossible b c hM3 (by omega) hb1 hc1 hbl hcl hbpw hcpw hb_rng
          (fun it hit => ⟨hge4 it hit, (hc_rng it hit).2⟩) hs1 hs2 hsrc hsrb hover
      have hno64 : ∀ i (hi : i < M), ¬ ((b[i]'(by clear * - hi hbl; omega)).deg = 6 ∧ ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 4) := by
        intro i hi ⟨hb6, hc4⟩
        have hcle : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg ≤ (b[j]'(by clear * - hj hbl; omega)).deg := fun j hj => by
          by_cases hji : j ≤ i
          · have hbj : (b[i]'(by clear * - hi hbl; omega)).deg ≤ (b[j]'(by clear * - hj hbl; omega)).deg := by
              by_cases he : j = i; subst he; exact le_rfl
              exact list_pairwise_ge_getElem hbpw (i := j) (j := i) (by clear * - hji he; omega) (by clear * - hi hbl; omega)
            have hcj := (hc_rng _ (List.getElem_mem (l := c) (n := j) (by clear * - hj hcl; omega))).2
            clear * - hbj hcj hb6; omega
          · have hcj : ((c)[j]'(by clear * - hj hcl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg :=
              list_pairwise_ge_getElem hcpw (i := i) (j := j) (by clear * - hji; omega) (by clear * - hj hcl; omega)
            have hbj := (hb_rng _ (List.getElem_mem (l := b) (n := j) (by clear * - hj hbl; omega))).1
            clear * - hcj hbj hc4; omega
        have := s5_sr_lt_dcap_of_ge b c (by clear * - hM3; omega) hbl hcl hc2 hb0 hc0 hb1 hs1 hs2 hcle
        clear * - this hover; omega
      have hno53 : ∀ i (hi : i < M), ¬ (5 ≤ (b[i]'(by clear * - hi hbl; omega)).deg ∧ ((c)[i]'(by clear * - hi hcl; omega)).deg = 3) := by
        intro i hi ⟨hb5, hc3⟩
        have hpos := s5_dcap_add_pos_diff b c (by clear * - hM3; omega) hbl hcl hb2 hc2 hb0 hc0
        have hpt : ∀ j : Fin M, 1 + (((c)[j.val]'(by clear * - j hcl; omega)).deg - (b[j.val]'(by clear * - j hbl; omega)).deg) ≤
            min ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) (((c)[j.val]'(by clear * - j hcl; omega)).deg - 2) := fun j => by
          have hbj := hb_rng _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega))
          have hcj := hc_rng _ (List.getElem_mem (l := c) (n := j.val) (by clear * - j hcl; omega))
          by_cases hji : j.val ≤ i
          · have hbj5 : 5 ≤ (b[j.val]'(by clear * - j hbl; omega)).deg := by
              by_cases he : j.val = i; subst he; exact hb5
              have := list_pairwise_ge_getElem hbpw (i := j.val) (j := i) (by clear * - hji he; omega) (by clear * - hi hbl; omega)
              clear * - this hb5; omega
            clear * - hbj5 hbj hcj; omega
          · have hcj3 : ((c)[j.val]'(by clear * - j hcl; omega)).deg ≤ 3 := by
              have := list_pairwise_ge_getElem hcpw (i := i) (j := j.val) (by clear * - hji; omega) (by clear * - j hcl; omega)
              clear * - this hc3; omega
            clear * - hcj3 hbj hcj; omega
        have hsum_pt := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt j)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_pt
        have hd := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hbl hcl hb0 hc0
        have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ j : Fin M, min ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) (((c)[j.val]'(by clear * - j hcl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro j hj _; simp
        rw [← hzip, ← hd] at hsum_pt
        clear * - hpos hsum_pt hs1 hs2 hsrb hover hM3; omega
      have hpt2 : ∀ j : Fin M, 1 + ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) ≤
          2 * min ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) (((c)[j.val]'(by clear * - j hcl; omega)).deg - 2) +
            (if ((c)[j.val]'(by clear * - j hcl; omega)).deg = 3 then 1 else 0) := fun j => by
        have hbj := hb_rng _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega))
        have hcj := hc_rng _ (List.getElem_mem (l := c) (n := j.val) (by clear * - j hcl; omega))
        have h1 := hno64 j.val j.isLt; have h2 := hno53 j.val j.isLt
        split_ifs with hc3 <;> (clear * - hbj hcj h1 h2 hc3; omega)
      have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt2 j)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.mul_sum] at hsum2
      have hsb : ∑ j : Fin M, ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) = 1 + sr + c₁ := by
        have h1 := list_sum_sub2_items b hb2
        have h2 : (b.map (fun it => it.deg - 2)).sum = ∑ j : Fin M, ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro j hj _; simp
        clear * - h1 h2 hs1 hbl; omega
      have hd := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hbl hcl hb0 hc0
      have hzip : ∑ j : Fin M, min ((b[j.val]'(by clear * - j hbl; omega)).deg - 2) (((c)[j.val]'(by clear * - j hcl; omega)).deg - 2) =
          s5DcapAll b c + 1 := by
        rw [hd, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro j hj _; simp
      have hn3 : (∑ j : Fin M, if ((c)[j.val]'(by clear * - j hcl; omega)).deg = 3 then 1 else 0) =
          (c.filter (fun z => decide (z.deg = 3))).length := by
        have h1 : ∀ (L : List S5Item), (L.filter (fun z => decide (z.deg = 3))).length =
            (L.map (fun z => if z.deg = 3 then 1 else 0)).sum := by
          intro L; induction L with | nil => simp | cons x r ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h3 : x.deg = 3 <;> (simp [h3]; clear * - ih; omega)
        rw [h1 c, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro j hj _; simp
      rw [hsb, hzip, hn3] at hsum2
      clear * - hsum2 hover; omega


private lemma s5_dirty2_dcap_deficit_drop {M sr b₁ c₁ xb hc : ℕ} (b c b' c' : List S5Item)
    (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (hbl : b.length = M) (hcl : c.length = M)
    (hbl' : b'.length = M - 1) (hcl' : c'.length = M - 1)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hbpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) b') (hcpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) c')
    (hb2 : ∀ it ∈ b, xb ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
    (hb2' : ∀ it ∈ b', xb ≤ it.deg) (hc2' : ∀ it ∈ c', 2 ≤ it.deg)
    (hb0' : 3 ≤ (b'[0]'(by clear * - hM4 hbl'; omega)).deg) (hc0' : 3 ≤ (c'[0]'(by clear * - hM4 hcl'; omega)).deg)
    (hhcM : hc < M) (hhc_lt : (b[hc]'(by clear * - hhcM hbl; omega)).deg < ((c)[hc]'(by clear * - hhcM hcl; omega)).deg)
    (hhc_last : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = ((c)[hc]'(by clear * - hhcM hcl; omega)).deg → j ≤ hc)
    (hbm : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b' : Multiset S5Item)) = (b : Multiset S5Item))
    (hcm : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (c' : Multiset S5Item)) =
      (⟨((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2),
        S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg 2 (b[M - 1]'(by clear * - hM4 hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops :: ((c)[hc]'(by clear * - hhcM hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
    (hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2)
    (hch'_ge2 : 2 ≤ ((c)[hc]'(by clear * - hhcM hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2))
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁) (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hs1' : (b'.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + c₁)
    (hs2' : (b'.map S5Item.deg).sum + b₁ = (c'.map S5Item.deg).sum + c₁)
    (hover : s5DcapAll b c < sr) :
    (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) - s5DcapAll b' c' + 1 ≤ sr - s5DcapAll b c := by
  have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := hb2 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb3; omega
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
    have h1 := hb2 _ (List.getElem_mem (l := b) (n := hc) (by clear * - hhcM hbl; omega))
    have h2 : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
      cases hc with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hhcM hcl; omega)
    clear * - h1 h2 hhc_lt hxb3; omega
  have hb2_ge2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb2 it hit; clear * - this hxb3; omega
  have hb2'_ge2 : ∀ it ∈ b', 2 ≤ it.deg := fun it hit => by have := hb2' it hit; clear * - this hxb3; omega
  have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2_ge2 hc2 hb0 hc0
  have hpos' := s5_dcap_add_pos_diff b' c' (by clear * - hM4; omega) hbl' hcl' hb2'_ge2 hc2' hb0' hc0'
  -- b'.map deg = (b.take (M-1)).map deg (since b[M-1] is min and both are sorted decreasing!)
  have hb'_deg : ∀ i (hi : i < M - 1), (b'[i]'(by clear * - hi hbl'; omega)).deg = (b[i]'(by clear * - hi hbl; omega)).deg := by
    have h1 : (b'.map S5Item.deg : Multiset ℕ) = ((b.take (M - 1)).map S5Item.deg : Multiset ℕ) := by
      have htk : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b.take (M - 1) : Multiset S5Item)) = (b : Multiset S5Item) := by
        have hdrop : b.drop (M - 1) = [b[M - 1]'(by clear * - hM4 hbl; omega)] := by
          apply List.ext_getElem (by simp [hbl]; clear * - hM4; omega)
          intro k hk _; simp at hk; have hk0 : k = 0 := by clear * - hk hbl hM4; omega
          subst hk0; simp
        conv_rhs => rw [← List.take_append_drop (M - 1) b, hdrop]
        rw [← Multiset.coe_add]; simp [← Multiset.singleton_add, add_comm]
      have h2 := congrArg (Multiset.map S5Item.deg) (hbm.trans htk.symm)
      simpa [Multiset.map_cons] using h2
    have hsort_eq : ∀ (L1 L2 : List ℕ), List.Pairwise (· ≥ ·) L1 → List.Pairwise (· ≥ ·) L2 →
        (L1 : Multiset ℕ) = (L2 : Multiset ℕ) → L1 = L2 := by
      intro L1; induction L1 with
      | nil => intro L2 _ _ hm; exact (List.eq_nil_of_length_eq_zero (by have := congrArg Multiset.card hm; simpa using this.symm)).symm
      | cons x r ih =>
        intro L2 hp1 hp2 hm
        cases L2 with
        | nil => exfalso; have := congrArg Multiset.card hm; simp at this
        | cons y s =>
          have hxy : x = y := by
            have hx : x ∈ (y :: s : List ℕ) := Multiset.mem_coe.mp (by rw [← hm]; simp)
            have hy : y ∈ (x :: r : List ℕ) := Multiset.mem_coe.mp (by rw [hm]; simp)
            have h1 : x ≤ y := by rcases List.mem_cons.mp hx with rfl | hs; exact le_rfl; exact (List.pairwise_cons.mp hp2).1 x hs
            have h2 : y ≤ x := by rcases List.mem_cons.mp hy with rfl | hr; exact le_rfl; exact (List.pairwise_cons.mp hp1).1 y hr
            clear * - h1 h2; omega
          subst hxy; congr 1
          exact ih s (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2 ((Multiset.cons_inj_right x).mp (by simpa using hm))
    have hpw1 : List.Pairwise (· ≥ ·) (b'.map S5Item.deg) := List.pairwise_map.mpr hbpw'
    have hpw2 : List.Pairwise (· ≥ ·) ((b.take (M - 1)).map S5Item.deg) :=
      List.pairwise_map.mpr (hbpw.sublist (List.take_sublist _ _))
    have heq := hsort_eq _ _ hpw1 hpw2 h1
    intro i hi
    have hget := congrArg (fun L => L[i]?) heq
    have hi1 : i < (b'.map S5Item.deg).length := by simp [hbl']; clear * - hi; omega
    have hi2 : i < ((b.take (M - 1)).map S5Item.deg).length := by simp [hbl]; clear * - hi hM4; omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
    simpa using hget
  -- Pointwise: c'[i].deg ≤ c[i].deg for all i < M-1, AND c'[hc].deg < c[hc].deg (since c' has strictly fewer items ≥ c[hc].deg)!
  have hc'_le : ∀ i (hi : i < M - 1), (c'[i]'(by clear * - hi hcl'; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg ∧
      (i = hc → (c'[i]'(by clear * - hi hcl'; omega)).deg < ((c)[hc]'(by clear * - hhcM hcl; omega)).deg) := by
    let D_ch := ((c)[hc]'(by clear * - hhcM hcl; omega)).deg
    let D_ch' := D_ch - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)
    have hD_lt : D_ch' < D_ch := by
      have h1 := hb2 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have h2 := hb2 _ (List.getElem_mem (l := b) (n := hc) (by clear * - hhcM hbl; omega))
      clear * - h1 h2 hhc_lt hxb3; omega
    have hcnt_le : ∀ (T : ℕ), (c'.filter (fun z => decide (T ≤ z.deg))).length + (if T ≤ D_ch ∧ D_ch' < T then 1 else 0) ≤
        (c.filter (fun z => decide (T ≤ z.deg))).length := fun T => by
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (T ≤ z.deg))).card) hcm
      simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq] at h1
      have h2 : ¬ (T ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ∧ D_ch' < T) := by
        rw [hc_last]; clear * - hch'_ge2; omega
      dsimp only [D_ch, D_ch'] at hD_lt h2 ⊢
      rw [hc_last] at h1
      clear * - h1 hD_lt h2 hch'_ge2
      split_ifs at h1 ⊢ <;>
        simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;>
        omega
    have hge_of_cnt : ∀ {N : ℕ} (L : List S5Item) (hL : L.length = N) (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
        (k T : ℕ) (hk : k < N), T ≤ (L[k]'(by clear * - hk hL; omega)).deg → k + 1 ≤ (L.filter (fun z => decide (T ≤ z.deg))).length := by
      intro N L hL hpw k T hk hge
      have h1 : (L.take (k + 1)).filter (fun z => decide (T ≤ z.deg)) = L.take (k + 1) := by
        rw [List.filter_eq_self]; intro z hz
        rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
        have h2 : (L[k]'(by clear * - hk hL; omega)).deg ≤ (L[r]'(by simp at hr; clear * - hr hL; omega)).deg := by
          by_cases he : r = k; subst he; exact le_rfl
          exact list_pairwise_ge_getElem hpw (i := r) (j := k) (by simp at hr; clear * - hr he; omega) (by clear * - hk hL; omega)
        simp; clear * - h2 hge; omega
      have h2 : (L.take (k + 1)).length ≤ (L.filter (fun z => decide (T ≤ z.deg))).length := by
        conv_rhs => rw [← List.take_append_drop (k + 1) L]
        rw [List.filter_append, List.length_append, h1]; omega
      simp [hL, show min (k + 1) N = k + 1 by clear * - hk; omega] at h2; exact h2
    have hlt_of_cnt : ∀ {N : ℕ} (L : List S5Item) (hL : L.length = N) (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L)
        (k T : ℕ) (hk : k < N), k < (L.filter (fun z => decide (T ≤ z.deg))).length → T ≤ (L[k]'(by clear * - hk hL; omega)).deg := by
      intro N L hL hpw k T hk hlt; by_contra hltT
      have hsub : (L.filter (fun z => decide (T ≤ z.deg))).length ≤ k := by
        have heq : L.filter (fun z => decide (T ≤ z.deg)) = (L.take k).filter (fun z => decide (T ≤ z.deg)) := by
          conv_lhs => rw [← List.take_append_drop k L]; rw [List.filter_append]
          have hdrop : (L.drop k).filter (fun z => decide (T ≤ z.deg)) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
            have h1 : (L[k + r]'(by simp at hr; clear * - hr hL; omega)).deg ≤ (L[k]'(by clear * - hk hL; omega)).deg := by
              cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hpw (i := k) (j := k + m + 1) (by omega) (by simp at hr; clear * - hr hL; omega)
            simp; clear * - h1 hltT; omega
          rw [hdrop, List.append_nil]
        rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (T ≤ z.deg)) (L.take k)
        simp [hL, show min k N = k by clear * - hk; omega] at this; exact this
      clear * - hlt hsub; omega
    intro i hi
    refine ⟨?_, fun heq => ?_⟩
    · have h1 := hge_of_cnt c' hcl' hcpw' i (c'[i]'(by clear * - hi hcl'; omega)).deg hi le_rfl
      have h2 := hcnt_le (c'[i]'(by clear * - hi hcl'; omega)).deg
      exact hlt_of_cnt c hcl hcpw i _ (by clear * - hi; omega) (by clear * - h1 h2; omega)
    · subst i; by_contra hge
      have h1 := hge_of_cnt c' hcl' hcpw' hc D_ch hi (by clear * - hge; omega)
      have h2 := hcnt_le D_ch; rw [if_pos ⟨le_rfl, hD_lt⟩] at h2
      have hcnt_c : (c.filter (fun z => decide (D_ch ≤ z.deg))).length ≤ hc + 1 := by
        have heq_f : c.filter (fun z => decide (D_ch ≤ z.deg)) = (c.take (hc + 1)).filter (fun z => decide (D_ch ≤ z.deg)) := by
          conv_lhs => rw [← List.take_append_drop (hc + 1) c]
          rw [List.filter_append]
          have hdrop : (c.drop (hc + 1)).filter (fun z => decide (D_ch ≤ z.deg)) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
            have hle_c : ((c)[hc + 1 + r]'(by simp at hr; clear * - hr hcl; omega)).deg ≤ D_ch :=
              list_pairwise_ge_getElem hcpw (i := hc) (j := hc + 1 + r) (by omega) (by simp at hr; clear * - hr hcl; omega)
            have hne_c : ((c)[hc + 1 + r]'(by simp at hr; clear * - hr hcl; omega)).deg ≠ D_ch := fun heq => by
              have := hhc_last (hc + 1 + r) (by simp at hr; clear * - hr hcl; omega) heq; omega
            simp; clear * - hle_c hne_c; omega
          rw [hdrop, List.append_nil]
        rw [heq_f]; have := List.length_filter_le (fun z : S5Item => decide (D_ch ≤ z.deg)) (c.take (hc + 1))
        simp [hcl, show min (hc + 1) M = hc + 1 by clear * - hi; omega] at this; exact this
      clear * - h1 h2 hcnt_c; omega
  have hhc_ltM1 : hc < M - 1 := by
    by_contra hge
    have heq : hc = M - 1 := by clear * - hhcM hge; omega
    subst heq; have h1 := hb2 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
    clear * - hhc_lt hc_last h1 hxb3; omega
  have hsum_drop : (∑ i : Fin (M - 1), ((c'[i.val]'(by clear * - i hcl'; omega)).deg - (b'[i.val]'(by clear * - i hbl'; omega)).deg)) + 1 ≤
      ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
    have hsplit : (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) =
        (∑ i : Fin (M - 1), (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)) +
          (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg) := by
      have hM_eq : M = (M - 1) + 1 := by clear * - hM4; omega
      have h1 : ∀ (f : ℕ → ℕ), (∑ i : Fin M, f i.val) = (∑ i : Fin (M - 1), f i.val) + f (M - 1) := fun f => by
        have h2 : (∑ i : Fin M, f i.val) = ∑ k ∈ Finset.range M, f k := Fin.sum_univ_eq_sum_range f M
        have h3 : (∑ i : Fin (M - 1), f i.val) = ∑ k ∈ Finset.range (M - 1), f k := Fin.sum_univ_eq_sum_range f (M - 1)
        rw [h2, h3]; conv_lhs => rw [hM_eq, Finset.sum_range_succ]
      exact h1 (fun k => (if hk : k < M then ((c)[k]'(by clear * - hk hcl; omega)).deg - (b[k]'(by clear * - hk hbl; omega)).deg else 0)) |> fun h => by
        simpa [show ∀ i : Fin (M - 1), i.val < M by intro i; clear * - i; omega, show M - 1 < M by clear * - hM4; omega] using h
    rw [hsplit]
    let i_hc : Fin (M - 1) := ⟨hc, hhc_ltM1⟩
    have hpt_le : ∀ i : Fin (M - 1),
        ((c'[i.val]'(by clear * - i hcl'; omega)).deg - (b'[i.val]'(by clear * - i hbl'; omega)).deg) +
          (if i = i_hc then 1 else 0) ≤
        (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := fun i => by
      have hbi := hb'_deg i.val i.isLt
      have hci := hc'_le i.val i.isLt
      by_cases he : i = i_hc
      · subst he; rw [if_pos rfl]
        have hlt := hci.2 rfl
        rw [hbi]; dsimp only [i_hc] at hlt ⊢; clear * - hlt hhc_lt; omega
      · rw [if_neg he, hbi]; have hle := hci.1; clear * - hle; omega
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_le i)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i_hc)] at hsum_le
    clear * - hsum_le; omega
  have hsc : (c.map S5Item.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
  have hsc' : (c'.map S5Item.deg).sum - 2 * (M - 1) = 1 + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + b₁ := by
    clear * - hs1' hs2' hM4; omega
  rw [hsc] at hpos; rw [hsc'] at hpos'
  clear * - hpos hpos' hsum_drop hover; omega


private lemma s5_dirty2_xb3_c_le4_clean {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁)
    (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb_rng : ∀ it ∈ b, 3 ≤ it.deg ∧ it.deg ≤ 5) (hc_rng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ 4)
    (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (h5_d2c : 3 + sr + 2 * (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    (∃ z ∈ c, z.deg = 2 ∧ z.ops = []) ∧ (∃ w ∈ b, w.deg < 5 ∧ w.dF = 0) := by
  let a2 := (b.filter (fun z => decide (z.deg = 5))).length
  let a1 := (b.filter (fun z => decide (z.deg = 4))).length
  let n4 := (c.filter (fun z => decide (z.deg = 4))).length
  let n3 := (c.filter (fun z => decide (z.deg = 3))).length
  let k2 := (c.filter (fun z => decide (z.deg = 2))).length
  let d2d := (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length
  have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := (hb_rng _ (List.getElem_mem _)).1
  have hbs : (b.map S5Item.deg).sum = 3 * M + 2 * a2 + a1 ∧ a2 + a1 ≤ M := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.map S5Item.deg).sum = 3 * L.length + 2 * (L.filter (fun z => decide (z.deg = 5))).length +
          (L.filter (fun z => decide (z.deg = 4))).length ∧
        (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length ≤ L.length := by
      intro L hL; induction L with | nil => simp | cons x r ih =>
        have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        by_cases h5 : x.deg = 5
        · simp [h5]; clear * - hx h5 ihr; omega
        · by_cases h4 : x.deg = 4
          · simp [h4]; clear * - hx h4 ihr; omega
          · simp [h5, h4]; clear * - hx h5 h4 ihr; omega
    have h1 := haux b hb_rng; rw [hbl] at h1; exact h1
  have hcs : (c.map S5Item.deg).sum = 2 * M + 2 * n4 + n3 ∧ n4 + n3 + k2 = M := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg ∧ it.deg ≤ 4) →
        (L.map S5Item.deg).sum = 2 * L.length + 2 * (L.filter (fun z => decide (z.deg = 4))).length +
          (L.filter (fun z => decide (z.deg = 3))).length ∧
        (L.filter (fun z => decide (z.deg = 4))).length + (L.filter (fun z => decide (z.deg = 3))).length +
          (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
      intro L hL; induction L with | nil => simp | cons x r ih =>
        have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        by_cases h4 : x.deg = 4
        · simp [h4]; clear * - ihr; omega
        · by_cases h3 : x.deg = 3
          · simp [h3]; clear * - ihr; omega
          · have h2 : x.deg = 2 := by clear * - hx h4 h3; omega
            simp [h2]; clear * - ihr; omega
    have h1 := haux c hc_rng; rw [hcl] at h1; exact h1
  have hdc : min (a2 + a1) n4 + n4 + n3 ≤ s5DcapAll b c + 1 := by
    have hd := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 hc0
    have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [hd, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    rw [hzip]
    have htake : ∀ (L : List S5Item) (hL : L.length = M) (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) (D i : ℕ) (hi : i < M),
        i < (L.filter (fun z => decide (D ≤ z.deg))).length → D ≤ (L[i]'(by clear * - hi hL; omega)).deg := by
      intro L hL hpw D i hi hlt; by_contra hltD
      have hsub : (L.filter (fun z => decide (D ≤ z.deg))).length ≤ i := by
        have heq : L.filter (fun z => decide (D ≤ z.deg)) = (L.take i).filter (fun z => decide (D ≤ z.deg)) := by
          conv_lhs => rw [← List.take_append_drop i L]; rw [List.filter_append]
          have hdrop : (L.drop i).filter (fun z => decide (D ≤ z.deg)) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
            have h1 : (L[i + r]'(by simp at hr; clear * - hr hL; omega)).deg ≤ (L[i]'(by clear * - hi hL; omega)).deg := by
              cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hpw (i := i) (j := i + m + 1) (by omega) (by simp at hr; clear * - hr hL; omega)
            simp; clear * - h1 hltD; omega
          rw [hdrop, List.append_nil]
        rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (D ≤ z.deg)) (L.take i)
        simp [hL, show min i M = i by clear * - hi; omega] at this; exact this
      clear * - hlt hsub; omega
    have hbf4 : (b.filter (fun z => decide (4 ≤ z.deg))).length = a2 + a1 := by
      dsimp only [a2, a1]; clear * - hb_rng; induction b with | nil => simp | cons x r ih =>
        have hx := hb_rng x (by simp); have ihr := ih (fun z hz => hb_rng z (by simp [hz]))
        simp only [List.filter_cons]
        by_cases h5 : x.deg = 5
        · simp [h5]; clear * - ihr; omega
        · by_cases h4 : x.deg = 4
          · simp [h4]; clear * - ihr; omega
          · simp [h5, h4, show ¬ 4 ≤ x.deg by clear * - hx h5 h4; omega]; exact ihr
    have hcf4 : (c.filter (fun z => decide (4 ≤ z.deg))).length = n4 := by
      dsimp only [n4]; congr 1; apply List.filter_congr; intro z hz; have := hc_rng z hz; simp; clear * - this; omega
    have hcf3 : (c.filter (fun z => decide (3 ≤ z.deg))).length = n4 + n3 := by
      dsimp only [n4, n3]; clear * - hc_rng; induction c with | nil => simp | cons x r ih =>
        have hx := hc_rng x (by simp); have ihr := ih (fun z hz => hc_rng z (by simp [hz]))
        simp only [List.filter_cons]
        by_cases h4 : x.deg = 4
        · simp [h4]; clear * - ihr; omega
        · by_cases h3 : x.deg = 3
          · simp [h3]; clear * - ihr; omega
          · simp [h4, h3, show ¬ 3 ≤ x.deg by clear * - hx h4 h3; omega]; exact ihr
    have hpt : ∀ i : Fin M, (if i.val < min (a2 + a1) n4 then 1 else 0) + (if i.val < n4 + n3 then 1 else 0) ≤
        min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
      have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      by_cases h1 : i.val < min (a2 + a1) n4
      · have hb4 := htake b hbl hbpw 4 i.val i.isLt (by rw [hbf4]; clear * - h1; omega)
        have hc4 := htake c hcl hcpw 4 i.val i.isLt (by rw [hcf4]; clear * - h1; omega)
        split_ifs <;> (clear * - hb4 hc4; omega)
      · by_cases h2 : i.val < n4 + n3
        · have hc3 := htake c hcl hcpw 3 i.val i.isLt (by rw [hcf3]; clear * - h2; omega)
          split_ifs; clear * - hbi hc3 h1; omega
        · simp [h1, h2]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    rw [Finset.sum_add_distrib] at hs
    have hsum_lt : ∀ m : ℕ, m ≤ M → (∑ i : Fin M, if i.val < m then 1 else 0) = m := fun m hm => by
      rw [Finset.sum_boole, Nat.cast_id]
      have hbij : Finset.univ.filter (fun i : Fin M => i.val < m) =
          (Finset.range m).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this hm; omega⟩) := by
        ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.mk.injEq]
        exact ⟨fun h => ⟨⟨j, Finset.mem_range.mpr h⟩, rfl⟩, fun ⟨⟨r, hr⟩, heq⟩ => by subst heq; exact Finset.mem_range.mp hr⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h))]; simp
    rw [hsum_lt (min (a2 + a1) n4) (le_trans (Nat.min_le_left _ _) hbs.2),
      hsum_lt (n4 + n3) (by clear * - hcs; omega)] at hs; clear * - hs; omega
  have hcl2_cnt : d2d + (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length = k2 := by
    dsimp only [d2d, k2]; clear * -; induction c with | nil => simp | cons x r ih =>
      simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ih ⊢
      by_cases h2 : x.deg = 2 <;> by_cases ho : x.ops = [] <;>
        simp only [h2, ho, not_true_eq_false, not_false_eq_true,
          and_true, and_false, ite_true, ite_false, List.length_cons] <;>
        (clear * - ih; omega)
  have hcl2_pos : 1 ≤ (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
    clear * - hbs hcs hdc hcl2_cnt hs1 hs2 h5_d2c hover hb1; omega
  have hcl2_ex : ∃ z ∈ c, z.deg = 2 ∧ z.ops = [] := by
    have hne : c.filter (fun z => decide (z.deg = 2 ∧ z.ops = [])) ≠ [] :=
      List.ne_nil_of_length_pos (by clear * - hcl2_pos; omega)
    rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
    exact ⟨z, (List.mem_filter.mp hz).1, by simpa using (List.mem_filter.mp hz).2⟩
  refine ⟨hcl2_ex, ?_⟩
  by_contra hno_cl
  have hall_pos : ∀ it ∈ b, it.deg < 5 → 1 ≤ it.dF := fun it hit hlt => by
    by_contra h0; exact hno_cl ⟨it, hit, hlt, by clear * - h0; omega⟩
  have hdf_ge : M - a2 ≤ s5ItemsDF b := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, it.deg ≤ 5) → (∀ it ∈ L, it.deg < 5 → 1 ≤ it.dF) →
        L.length - (L.filter (fun z => decide (z.deg = 5))).length ≤ s5ItemsDF L := by
      intro L; induction L with | nil => intro _ _; simp [s5ItemsDF] | cons x r ih =>
        intro hle hpos; have hx := hle x (by simp)
        have ihr := ih (fun z hz => hle z (by simp [hz])) (fun z hz => hpos z (by simp [hz]))
        have hfl := List.length_filter_le (fun z : S5Item => decide (z.deg = 5)) r
        simp only [List.length_cons, List.filter_cons, s5ItemsDF, List.map_cons, List.sum_cons] at ihr ⊢
        by_cases h5 : x.deg = 5
        · simp [h5]; clear * - ihr hfl; omega
        · have hp := hpos x (by simp) (by clear * - hx h5; omega)
          simp [h5]; clear * - ihr hfl hp; omega
    have h1 := haux b (fun it hit => (hb_rng it hit).2) hall_pos; rw [hbl] at h1; exact h1
  clear * - hbs hcs hdc hdf_ge hub_b hs1 hs2 hover hb1; omega



private lemma s5_dirty2_xb_ge5_k2_pos {M sr b₁ c₁ xb : ℕ} (b c : List S5Item)
    (hM3 : 3 ≤ M) (hxb5 : 5 ≤ xb) (hbl : b.length = M) (hcl : c.length = M)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg) (hc_rng : ∀ it ∈ c, 3 ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrb : sr + 3 ≤ M + b₁) (hover : s5DcapAll b c < sr) : False := by
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb5; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => by have := (hc_rng it hit).1; clear * - this; omega
  have hb0 : 3 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg := by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM3 hbl; omega)); clear * - this hxb5; omega
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg := (hc_rng _ (List.getElem_mem _)).1
  have hpos := s5_dcap_add_pos_diff b c (by clear * - hM3; omega) hbl hcl hb2 hc2 hb0 hc0
  have hpt : ∀ i : Fin M, 1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
      min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
    have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
    have hc := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
    clear * - hb hc hxb5; omega
  have hsum_pt := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_pt
  have hd := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hbl hcl hb0 hc0
  have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
      ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  rw [← hzip, ← hd] at hsum_pt
  clear * - hpos hsum_pt hs1 hs2 hsrb hover hM3; omega


private lemma s5_dirty2_xb4_k2_zero_c6_n3 {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM3 : 3 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb4 : ∀ it ∈ b, 4 ≤ it.deg) (hc_rng : ∀ it ∈ c, 3 ≤ it.deg ∧ it.deg ≤ 6)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrb : sr + 3 ≤ M + b₁) (hover : s5DcapAll b c < sr) :
    ((c)[0]'(by clear * - hM3 hcl; omega)).deg = 6 ∧
    2 * M ≤ (s5DcapAll b c + 1) + (c.filter (fun z => decide (z.deg = 3))).length := by
  have hb0 : 3 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg := by have := hb4 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM3 hbl; omega)); clear * - this; omega
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg := (hc_rng _ (List.getElem_mem _)).1
  have hd := s5DcapAll_add_one_eq b c (by clear * - hM3; omega) hbl hcl hb0 hc0
  have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    rw [hd, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  have hn3_eq : (c.filter (fun z => decide (z.deg = 3))).length =
      ∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then 1 else 0 := by
    have h1 : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 3))).length =
        (L.map (fun z => if z.deg = 3 then 1 else 0)).sum := by
      intro L; induction L with | nil => simp | cons x r ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h3 : x.deg = 3 <;> (simp [h3]; clear * - ih; omega)
    rw [h1 c, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
  have h2M : 2 * M ≤ (s5DcapAll b c + 1) + (c.filter (fun z => decide (z.deg = 3))).length := by
    rw [hzip, hn3_eq, ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin M, 2 ≤ min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
        (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 then 1 else 0) := fun i => by
      have hb := hb4 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
      have hc := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
      split_ifs with h3 <;> (clear * - hb hc h3; omega)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hs
  refine ⟨?_, h2M⟩
  by_contra hne6
  have hc_le5 : ∀ it ∈ c, it.deg ≤ 5 := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨k, hk, rfl⟩
    have hle0 : ((c)[k]'hk).deg ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg := by
      cases k with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk
    have h6 := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM3 hcl; omega))).2
    clear * - hle0 h6 hne6; omega
  have hcsum : (c.map S5Item.deg).sum + (c.filter (fun z => decide (z.deg = 3))).length ≤ 5 * M := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 5) →
        (L.map S5Item.deg).sum + (L.filter (fun z => decide (z.deg = 3))).length ≤ 5 * L.length := by
      intro L hL; induction L with | nil => simp | cons x r ih =>
        have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
        simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
        by_cases h3 : x.deg = 3 <;> (simp [h3]; clear * - hx h3 ihr; omega)
    have h1 := haux c (fun it hit => ⟨(hc_rng it hit).1, hc_le5 it hit⟩); rw [hcl] at h1; exact h1
  have hpt2 : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg - 2 ≤
      min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
        (if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 then 1 else 0) := fun i => by
    have hb := hb4 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
    have hc := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
    have h5 := hc_le5 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
    split_ifs with he5 <;> (clear * - hb hc h5 he5; omega)
  have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt2 i)
  rw [Finset.sum_add_distrib, ← hzip] at hsum2
  have hc_sub : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) = 1 + sr + b₁ := by
    have h1 := list_sum_sub2_items c (fun it hit => by have := (hc_rng it hit).1; clear * - this; omega)
    have h2 : (c.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
    clear * - h1 h2 hs1 hs2 hcl; omega
  have h5_le : (∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 then 1 else 0) +
      (c.filter (fun z => decide (z.deg = 3))).length ≤ M := by
    have h1 : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 5))).length +
        (L.filter (fun z => decide (z.deg = 3))).length ≤ L.length := by
      intro L; induction L with | nil => simp | cons x r ih =>
        simp only [List.filter_cons, List.length_cons]
        by_cases h5 : x.deg = 5
        · simp [h5]; clear * - ih; omega
        · by_cases h3 : x.deg = 3 <;> (simp [h5, h3]; clear * - ih; omega)
    have h2 : (c.filter (fun z => decide (z.deg = 5))).length =
        ∑ i : Fin M, if ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 then 1 else 0 := by
      have h3 : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 5))).length =
          (L.map (fun z => if z.deg = 5 then 1 else 0)).sum := by
        intro L; induction L with | nil => simp | cons x r ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h5 : x.deg = 5 <;> (simp [h5]; clear * - ih; omega)
      rw [h3 c, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
    rw [← h2]; have := h1 c; rw [hcl] at this; exact this
  rw [hc_sub] at hsum2
  clear * - h2M hsum2 h5_le hsrb hover; omega


private lemma s5_dirty2_c_le_xb1_clean_b {M sr b₁ c₁ xb : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (hb1 : 1 ≤ b₁)
    (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg) (hc_rng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ xb + 1)
    (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsU1 b ≤ M + b₁)
    (hover : s5DcapAll b c < sr) :
    ∃ i : Fin M, 1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = xb ∧
      (b[i.val]'(by clear * - i hbl; omega)).u1 = 0 := by
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_rng it hit).1
  have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := hb_ge _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb3; omega
  let a0 := (b.filter (fun z => decide (z.deg = xb))).length
  let k2 := (c.filter (fun z => decide (z.deg = 2))).length
  have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
  have hsc_sub : (c.map S5Item.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
  rw [hsc_sub] at hpos
  have hdiff_ge : b₁ + 1 ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
    clear * - hpos hover; omega
  have hdiff_le : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤ a0 - k2 := by
    have hhi : ∀ i (hi : i < M), i < M - a0 → xb + 1 ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
      intro i hi hlt; by_contra hlt1
      have heq0 : (b[i]'(by clear * - hi hbl; omega)).deg = xb := by
        have := hb_ge _ (List.getElem_mem (l := b) (n := i) (by clear * - hi hbl; omega)); clear * - this hlt1; omega
      have hcnt : M - i ≤ a0 := by
        have hsub : b.drop i = (b.drop i).filter (fun z => decide (z.deg = xb)) := by
          symm; rw [List.filter_eq_self]; intro z hz
          rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
          have h1 := hb_ge _ (List.getElem_mem (l := b) (n := i + r) (by simp at hr; clear * - hr hbl; omega))
          have h2 : (b[i + r]'(by simp at hr; clear * - hr hbl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
            cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := i) (j := i + m + 1) (by omega) (by simp at hr; clear * - hr hbl; omega)
          simp; clear * - h1 h2 heq0; omega
        have hle : (b.drop i).length ≤ a0 := by
          dsimp only [a0]; conv_rhs => rw [← List.take_append_drop i b]
          rw [List.filter_append, List.length_append, ← hsub]; omega
        simp [hbl] at hle; clear * - hle; omega
      clear * - hlt hcnt hi; omega
    have hlow : ∀ i (hi : i < M), M - k2 ≤ i → ((c)[i]'(by clear * - hi hcl; omega)).deg = 2 := by
      intro i hi him; by_contra hne
      have hgt : 3 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := by
        have := (hc_rng _ (List.getElem_mem (l := c) (n := i) (by clear * - hi hcl; omega))).1; clear * - this hne; omega
      have hsub : k2 ≤ M - 1 - i := by
        have heq : c.filter (fun z => decide (z.deg = 2)) = (c.drop (i + 1)).filter (fun z => decide (z.deg = 2)) := by
          conv_lhs => rw [← List.take_append_drop (i + 1) c]; rw [List.filter_append]
          have htk : (c.take (i + 1)).filter (fun z => decide (z.deg = 2)) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
            have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[r]'(by simp at hr; clear * - hr hcl; omega)).deg := by
              by_cases he : r = i; subst he; exact le_rfl
              exact list_pairwise_ge_getElem hcpw (i := r) (j := i) (by simp at hr; clear * - hr he; omega) (by clear * - hi hcl; omega)
            simp; clear * - h1 hgt; omega
          rw [htk, List.nil_append]
        dsimp only [k2]; rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (z.deg = 2)) (c.drop (i + 1))
        simp [hcl] at this; clear * - this; omega
      clear * - him hsub hi; omega
    have hpt : ∀ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
        if (M - a0 ≤ i.val ∧ i.val < M - k2) then 1 else 0 := fun i => by
      by_cases h1 : i.val < M - a0
      · rw [if_neg (by clear * - h1; omega)]
        have hb := hhi i.val i.isLt h1; have hc := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - hb hc; omega
      · by_cases h2 : i.val < M - k2
        · rw [if_pos ⟨by clear * - h1; omega, h2⟩]
          have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hc := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - hb hc; omega
        · rw [if_neg (by clear * - h2; omega)]
          have hc := hlow i.val i.isLt (by clear * - h2; omega); have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); clear * - hb hc hxb3; omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    have hcard : (∑ i : Fin M, if (M - a0 ≤ i.val ∧ i.val < M - k2) then 1 else 0) = a0 - k2 := by
      rw [Finset.sum_boole, Nat.cast_id]
      have ha0M : a0 ≤ M := by rw [← hbl]; exact List.length_filter_le _ b
      have hk2M : k2 ≤ M := by rw [← hcl]; exact List.length_filter_le _ c
      have hbij : Finset.univ.filter (fun i : Fin M => M - a0 ≤ i.val ∧ i.val < M - k2) =
          (Finset.range (a0 - k2)).attach.image
            (fun x => ⟨M - a0 + x.1, by have := Finset.mem_range.mp x.2; clear * - this ha0M hk2M; omega⟩) := by
        ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.mk.injEq]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨⟨j - (M - a0), Finset.mem_range.mpr (by clear * - h1 h2 ha0M hk2M; omega)⟩, by dsimp only; clear * - h1; omega⟩
        · rintro ⟨⟨r, hr⟩, rfl⟩; have := Finset.mem_range.mp hr; exact ⟨by dsimp only; omega, by dsimp only; clear * - this ha0M hk2M; omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by have := congrArg Fin.val h; simpa using this)]; simp
    rw [hcard] at hs; exact hs
  have hdc_ge : M - k2 ≤ s5DcapAll b c + 1 := by
    have hd := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 hc0
    have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
      rw [hd, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
    rw [hzip]
    have hpt : ∀ i : Fin M, (if 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then 1 else 0) ≤
        min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
      have hb := hb_ge _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); split_ifs with h3 <;> (clear * - hb h3 hxb3; omega)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    have hn3 : (∑ i : Fin M, if 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then 1 else 0) = M - k2 := by
      have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) →
          (L.map (fun z => if 3 ≤ z.deg then 1 else 0)).sum + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
        intro L hL; induction L with | nil => simp | cons x r ih =>
          have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
          simp only [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
          by_cases h3 : 3 ≤ x.deg
          · simp [h3, show ¬ x.deg = 2 by clear * - h3; omega]; clear * - ihr; omega
          · simp [show x.deg = 2 by clear * - hx h3; omega]; clear * - ihr; omega
      have h2 := h1 c hc2; rw [hcl] at h2
      have h3 : (c.map (fun z => if 3 ≤ z.deg then 1 else 0)).sum =
          ∑ i : Fin M, if 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg then 1 else 0 := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
      clear * - h2 h3; omega
    rw [hn3] at hs; exact hs
  by_contra hno
  have hall_pos : ∀ i : Fin M, 1 ≤ i.val → (b[i.val]'(by clear * - i hbl; omega)).deg = xb →
      1 ≤ (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i hi1 hdeg => by
    by_contra h0; exact hno ⟨i, hi1, hdeg, by clear * - h0; omega⟩
  have hu1_ge : a0 - 1 ≤ s5ItemsU1 b := by
    have hu1_eq : s5ItemsU1 b = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).u1 := by
      dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
    have ha0_eq : a0 = ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = xb then 1 else 0 := by
      have h1 : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = xb))).length =
          (L.map (fun z => if z.deg = xb then 1 else 0)).sum := by
        intro L; induction L with | nil => simp | cons x r ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases he : x.deg = xb <;> (simp [he]; clear * - ih; omega)
      dsimp only [a0]; rw [h1 b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
    rw [hu1_eq, ha0_eq]
    have hpt : ∀ i : Fin M, (if (1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = xb) then 1 else 0) ≤
        (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i => by
      split_ifs with h
      · exact hall_pos i h.1 h.2
      · omega
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    have hcmp : (∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = xb then 1 else 0) ≤
        (∑ i : Fin M, if (1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = xb) then 1 else 0) + 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by clear * - hM4; omega⟩ : Fin M))]
      have htail : ∑ x ∈ Finset.univ.erase (⟨0, by clear * - hM4; omega⟩ : Fin M),
            (if (b[x.val]'(by clear * - x hbl; omega)).deg = xb then 1 else 0) =
          ∑ x ∈ Finset.univ.erase (⟨0, by clear * - hM4; omega⟩ : Fin M),
            (if (1 ≤ x.val ∧ (b[x.val]'(by clear * - x hbl; omega)).deg = xb) then 1 else 0) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hpos1 : 1 ≤ x.val := by
          have hne := Finset.ne_of_mem_erase hx; by_contra h; exact hne (Fin.ext (by dsimp only; clear * - h; omega))
        simp [hpos1]
      rw [htail]; split_ifs <;> omega
    clear * - hs hcmp; omega
  clear * - hu1_ge hdiff_ge hdiff_le hdc_ge hub_b hover hb1; omega


private lemma s5_dirty2_xb3_modeB3_cnt {M hc D : ℕ} (b c b' c' : List S5Item) (c0' : S5Item)
    (hM4 : 4 ≤ M) (hD4 : 4 ≤ D) (hbl : b.length = M) (hcl : c.length = M)
    (hbl' : b'.length = M - 1) (hcl' : c'.length = M - 1)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hbpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) b') (hcpw' : List.Pairwise (fun a b => a.deg ≥ b.deg) c')
    (hhcM : hc < M) (hhc_deg : ((c)[hc]'(by clear * - hhcM hcl; omega)).deg = D)
    (hhc_lt : (b[hc]'(by clear * - hhcM hbl; omega)).deg < D)
    (hhc_last : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = D → j ≤ hc)
    (hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2)
    (hc0'_lt : c0'.deg < D)
    (hbm : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b' : Multiset S5Item)) = (b : Multiset S5Item))
    (hcm : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc]'(by clear * - hhcM hcl; omega)) ::ₘ (c' : Multiset S5Item)) =
      (c0' ::ₘ (c : Multiset S5Item))) :
    (Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg ∧ D ≤ ((c)[p.val]'(by clear * - p hcl; omega)).deg)).card ≤
    (Finset.univ.filter (fun p : Fin (M - 1) => (b'[p.val]'(by clear * - p hbl'; omega)).deg < (c'[p.val]'(by clear * - p hcl'; omega)).deg ∧ D ≤ (c'[p.val]'(by clear * - p hcl'; omega)).deg)).card + 1 := by
  have hsort_eq : ∀ (L1 L2 : List ℕ), List.Pairwise (· ≥ ·) L1 → List.Pairwise (· ≥ ·) L2 →
      (L1 : Multiset ℕ) = (L2 : Multiset ℕ) → L1 = L2 := by
    intro L1; induction L1 with
    | nil => intro L2 _ _ hm; exact (List.eq_nil_of_length_eq_zero (by have := congrArg Multiset.card hm; simpa using this.symm)).symm
    | cons x r ih =>
      intro L2 hp1 hp2 hm; cases L2 with
      | nil => exfalso; have := congrArg Multiset.card hm; simp at this
      | cons y s =>
        have hxy : x = y := by
          have hx : x ∈ (y :: s : List ℕ) := Multiset.mem_coe.mp (by rw [← hm]; simp)
          have hy : y ∈ (x :: r : List ℕ) := Multiset.mem_coe.mp (by rw [hm]; simp)
          have h1 : x ≤ y := by rcases List.mem_cons.mp hx with rfl | hs; exact le_rfl; exact (List.pairwise_cons.mp hp2).1 x hs
          have h2 : y ≤ x := by rcases List.mem_cons.mp hy with rfl | hr; exact le_rfl; exact (List.pairwise_cons.mp hp1).1 y hr
          clear * - h1 h2; omega
        subst hxy; congr 1
        exact ih s (List.pairwise_cons.mp hp1).2 (List.pairwise_cons.mp hp2).2 ((Multiset.cons_inj_right x).mp (by simpa using hm))
  have hb'_deg : ∀ i (hi : i < M - 1), (b'[i]'(by clear * - hi hbl'; omega)).deg = (b[i]'(by clear * - hi hbl; omega)).deg := by
    have h1 : (b'.map S5Item.deg : Multiset ℕ) = ((b.take (M - 1)).map S5Item.deg : Multiset ℕ) := by
      have htk : ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (b.take (M - 1) : Multiset S5Item)) = (b : Multiset S5Item) := by
        have hdrop : b.drop (M - 1) = [b[M - 1]'(by clear * - hM4 hbl; omega)] := by
          apply List.ext_getElem (by simp [hbl]; clear * - hM4; omega)
          intro k hk _; simp at hk; have hk0 : k = 0 := by clear * - hk hbl hM4; omega
          subst hk0; simp
        conv_rhs => rw [← List.take_append_drop (M - 1) b, hdrop]
        rw [← Multiset.coe_add]; simp [← Multiset.singleton_add, add_comm]
      simpa [Multiset.map_cons] using congrArg (Multiset.map S5Item.deg) (hbm.trans htk.symm)
    have heq := hsort_eq _ _ (List.pairwise_map.mpr hbpw') (List.pairwise_map.mpr (hbpw.sublist (List.take_sublist _ _))) h1
    intro i hi; have hget := congrArg (fun L => L[i]?) heq
    have hi1 : i < (b'.map S5Item.deg).length := by simp [hbl']; clear * - hi; omega
    have hi2 : i < ((b.take (M - 1)).map S5Item.deg).length := by simp [hbl]; clear * - hi hM4; omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget; simpa using hget
  have hhc_ltM1 : hc < M - 1 := by
    by_contra hge; have heq : hc = M - 1 := by clear * - hhcM hge; omega
    subst heq; clear * - hhc_deg hc_last hD4; omega
  have hc'_geD : ∀ i (hi : i < hc), (c'[i]'(by clear * - hi hhc_ltM1 hcl'; omega)).deg = ((c)[i]'(by clear * - hi hhcM hcl; omega)).deg := by
    have hflt_eq : (c'.filter (fun z => decide (D ≤ z.deg))).map S5Item.deg =
        ((c.take hc).filter (fun z => decide (D ≤ z.deg))).map S5Item.deg := by
      apply hsort_eq
      · exact List.pairwise_map.mpr (hcpw'.sublist (List.filter_sublist))
      · exact List.pairwise_map.mpr ((hcpw.sublist (List.take_sublist _ _)).sublist (List.filter_sublist))
      · have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (D ≤ z.deg))).map S5Item.deg) hcm
        simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq,
          show ¬ D ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg by rw [hc_last]; clear * - hD4; omega,
          show D ≤ ((c)[hc]'(by clear * - hhcM hcl; omega)).deg by rw [hhc_deg],
          show ¬ D ≤ c0'.deg by clear * - hc0'_lt; omega, ↓reduceIte] at h1
        have hctk : c.filter (fun z => decide (D ≤ z.deg)) = (c.take hc).filter (fun z => decide (D ≤ z.deg)) ++ [(c)[hc]'(by clear * - hhcM hcl; omega)] := by
          conv_lhs => rw [← List.take_append_drop hc c]
          rw [List.filter_append]
          have hdrop : (c.drop hc).filter (fun z => decide (D ≤ z.deg)) = [(c)[hc]'(by clear * - hhcM hcl; omega)] := by
            have hcons : c.drop hc = ((c)[hc]'(by clear * - hhcM hcl; omega)) :: c.drop (hc + 1) := List.drop_eq_getElem_cons (by clear * - hhcM hcl; omega)
            rw [hcons, List.filter_cons, if_pos (by simp [hhc_deg])]
            have hnil : (c.drop (hc + 1)).filter (fun z => decide (D ≤ z.deg)) = [] := by
              rw [List.filter_eq_nil_iff]; intro z hz
              rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
              have hle := list_pairwise_ge_getElem hcpw (i := hc) (j := hc + 1 + r) (by omega) (by simp at hr; clear * - hr hcl; omega)
              have hne : ((c)[hc + 1 + r]'(by simp at hr; clear * - hr hcl; omega)).deg ≠ D := fun heq => by
                have := hhc_last (hc + 1 + r) (by simp at hr; clear * - hr hcl; omega) heq; omega
              simp; clear * - hle hne hhc_deg; omega
            rw [hnil]
          rw [hdrop]
        rw [hctk] at h1
        have h2 : (D ::ₘ ((c'.filter (fun z => decide (D ≤ z.deg))).map S5Item.deg : Multiset ℕ)) =
            (D ::ₘ (((c.take hc).filter (fun z => decide (D ≤ z.deg))).map S5Item.deg : Multiset ℕ)) := by
          simp only [zero_add, Multiset.map_add, Multiset.map_singleton, Multiset.map_coe, List.map_append, List.map_singleton, hhc_deg] at h1
          rw [Multiset.singleton_add, ← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add] at h1
          exact h1
        exact (Multiset.cons_inj_right D).mp h2
    have htk_all : (c.take hc).filter (fun z => decide (D ≤ z.deg)) = c.take hc := by
      rw [List.filter_eq_self]; intro z hz
      rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
      have hge := list_pairwise_ge_getElem hcpw (i := r) (j := hc) (by simp at hr; clear * - hr; omega) (by clear * - hhcM hcl; omega)
      simp; clear * - hge hhc_deg; omega
    rw [htk_all] at hflt_eq
    have hc'_pre : c'.filter (fun z => decide (D ≤ z.deg)) = c'.take hc := by
      have hlen : (c'.filter (fun z => decide (D ≤ z.deg))).length = hc := by
        have := congrArg List.length hflt_eq; simp [hcl, show min hc M = hc by clear * - hhcM; omega] at this; exact this
      have hge_pre : ∀ k (hk : k < hc), D ≤ (c'[k]'(by clear * - hk hhc_ltM1 hcl'; omega)).deg := by
        intro k hk; by_contra hltD
        have hle_k : (c'.filter (fun z => decide (D ≤ z.deg))).length ≤ k := by
          have heq : c'.filter (fun z => decide (D ≤ z.deg)) = (c'.take k).filter (fun z => decide (D ≤ z.deg)) := by
            conv_lhs => rw [← List.take_append_drop k c']; rw [List.filter_append]
            have hdrop : (c'.drop k).filter (fun z => decide (D ≤ z.deg)) = [] := by
              rw [List.filter_eq_nil_iff]; intro z hz
              rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
              have hle : (c'[k + r]'(by simp at hr; clear * - hr hcl'; omega)).deg ≤ (c'[k]'(by clear * - hk hhc_ltM1 hcl'; omega)).deg := by
                cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw' (i := k) (j := k + m + 1) (by omega) (by simp at hr; clear * - hr hcl'; omega)
              simp; clear * - hle hltD; omega
            rw [hdrop, List.append_nil]
          rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (D ≤ z.deg)) (c'.take k)
          simp [hcl', show min k (M - 1) = k by clear * - hk hhc_ltM1; omega] at this; exact this
        clear * - hlen hle_k hk; omega
      conv_lhs => rw [← List.take_append_drop hc c']; rw [List.filter_append]
      have h1 : (c'.take hc).filter (fun z => decide (D ≤ z.deg)) = c'.take hc := by
        rw [List.filter_eq_self]; intro z hz
        rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
        simp [hge_pre r (by simp at hr; clear * - hr; omega)]
      have h2 : (c'.drop hc).filter (fun z => decide (D ≤ z.deg)) = [] := by
        apply List.eq_nil_of_length_eq_zero
        have h3 : (c'.filter (fun z => decide (D ≤ z.deg))).length =
            (c'.take hc).length + ((c'.drop hc).filter (fun z => decide (D ≤ z.deg))).length := by
          conv_lhs => rw [← List.take_append_drop hc c']
          rw [List.filter_append, List.length_append, h1]
        rw [hlen, List.length_take, hcl', min_eq_left (by clear * - hhc_ltM1; omega)] at h3; clear * - h3; omega
      rw [h1, h2, List.append_nil]
    rw [hc'_pre] at hflt_eq
    intro i hi; have hget := congrArg (fun L => L[i]?) hflt_eq
    have hi1 : i < ((c'.take hc).map S5Item.deg).length := by simp [hcl']; clear * - hi hhc_ltM1; omega
    have hi2 : i < ((c.take hc).map S5Item.deg).length := by simp [hcl]; clear * - hi hhcM; omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget; simpa using hget
  -- Inject S_old \ {hc} into S_new via p ↦ ⟨p.val, ...⟩
  let S_old := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg ∧ D ≤ ((c)[p.val]'(by clear * - p hcl; omega)).deg)
  let S_new := Finset.univ.filter (fun p : Fin (M - 1) => (b'[p.val]'(by clear * - p hbl'; omega)).deg < (c'[p.val]'(by clear * - p hcl'; omega)).deg ∧ D ≤ (c'[p.val]'(by clear * - p hcl'; omega)).deg)
  have hle_hc : ∀ p ∈ S_old, p.val ≤ hc := fun p hp => by
    have hD := (Finset.mem_filter.mp hp).2.2
    by_contra hgt
    have hle := list_pairwise_ge_getElem hcpw (i := hc) (j := p.val) (by clear * - hgt; omega) (by clear * - p hcl; omega)
    have hne : ((c)[p.val]'(by clear * - p hcl; omega)).deg ≠ D := fun heq => by have := hhc_last p.val p.isLt heq; clear * - this hgt; omega
    clear * - hD hle hne hhc_deg; omega
  have hcard_erase : S_old.card ≤ (S_old.erase ⟨hc, hhcM⟩).card + 1 := by
    by_cases hm : (⟨hc, hhcM⟩ : Fin M) ∈ S_old
    · rw [Finset.card_erase_of_mem hm]; have := Finset.card_pos.mpr ⟨_, hm⟩; omega
    · rw [Finset.erase_eq_of_notMem hm]; omega
  have hinj : (S_old.erase ⟨hc, hhcM⟩).card ≤ S_new.card := by
    refine Finset.card_le_card_of_injOn (fun p : Fin M => ⟨min p.val (M - 2), by clear * - hM4; omega⟩) ?_ ?_
    · intro p hp
      have hpm := Finset.mem_of_mem_erase hp
      have hpne : p.val ≠ hc := fun heq => Finset.ne_of_mem_erase hp (Fin.ext heq)
      have hplt : p.val < hc := by have := hle_hc p hpm; clear * - this hpne; omega
      have hmin : min p.val (M - 2) = p.val := by clear * - hplt hhc_ltM1; omega
      have hp_p := (Finset.mem_filter.mp hpm).2
      simp only [S_new, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hmin]
      rw [hb'_deg p.val (by clear * - hplt hhc_ltM1; omega), hc'_geD p.val hplt]; exact hp_p
    · intro p hp q hq heq
      have hplt : p.val < hc := by have := hle_hc p (Finset.mem_of_mem_erase hp); have hne : p.val ≠ hc := fun h => Finset.ne_of_mem_erase hp (Fin.ext h); clear * - this hne; omega
      have hqlt : q.val < hc := by have := hle_hc q (Finset.mem_of_mem_erase hq); have hne : q.val ≠ hc := fun h => Finset.ne_of_mem_erase hq (Fin.ext h); clear * - this hne; omega
      have hval := congrArg Fin.val heq
      simp only [show min p.val (M - 2) = p.val by clear * - hplt hhc_ltM1; omega,
        show min q.val (M - 2) = q.val by clear * - hqlt hhc_ltM1; omega] at hval
      exact Fin.ext hval
  change S_old.card ≤ S_new.card + 1; clear * - hcard_erase hinj; omega



private lemma s5_dirty2_modeA_bj_clean {M sr b₁ c₁ xb : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (hb1 : 1 ≤ b₁)
    (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hc_rng : ∀ it ∈ c, 2 ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsU1 b ≤ M + b₁)
    (h5_d2c : xb = 3 → 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg →
      3 + sr + 2 * (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    (∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 ∧
      (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 0) ∨
    (xb = 3 ∧
      (∃ z ∈ c, z.deg = 2 ∧ z.ops = []) ∧
      (∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1) ∧
      3 ≤ (b.filter (fun z => decide (z.deg ≤ 4))).length ∧
      ∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ 4 ∧
        (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 1) := by
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_rng it hit).1
  have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := (hb_rng (b[0]'(by clear * - hM4 hbl; omega)) (List.getElem_mem _)).1; clear * - this hxb3; omega
  have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
  have hsc_sub : (c.map S5Item.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
  rw [hsc_sub] at hpos
  have hdiff_ge : b₁ + 1 ≤ ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
    clear * - hpos hover; omega
  have hd := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 hc0
  have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    rw [hd, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  have hu1_eq : s5ItemsU1 b = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).u1 := by
    dsimp only [s5ItemsU1]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
  have hno_hi_c2 : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = xb + 2 →
      3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := fun i hbi => by
    by_contra hlt3
    have hci2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 := by have := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).1; clear * - this hlt3; omega
    have hall_le : ∀ j : Fin M, ((c)[j.val]'(by clear * - j hcl; omega)).deg ≤ (b[j.val]'(by clear * - j hbl; omega)).deg := fun j => by
      by_cases hj : j.val < i.val
      · have hbj : (b[j.val]'(by clear * - j hbl; omega)).deg = xb + 2 := by
          have h1 := list_pairwise_ge_getElem hbpw (i := j.val) (j := i.val) hj (by clear * - i hbl; omega)
          have h2 := (hb_rng _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega))).2
          clear * - h1 h2 hbi; omega
        have hcj := (hc_rng _ (List.getElem_mem (l := c) (n := j.val) (by clear * - j hcl; omega))).2
        clear * - hbj hcj; omega
      · have hcj : ((c)[j.val]'(by clear * - j hcl; omega)).deg = 2 := by
          have h1 : ((c)[j.val]'(by clear * - j hcl; omega)).deg ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
            by_cases he : j.val = i.val; · have := Fin.ext he; subst this; exact le_rfl
            exact list_pairwise_ge_getElem hcpw (i := i.val) (j := j.val) (by clear * - hj he; omega) (by clear * - j hcl; omega)
          have h2 := (hc_rng _ (List.getElem_mem (l := c) (n := j.val) (by clear * - j hcl; omega))).1
          clear * - h1 h2 hci2; omega
        have hbj := (hb_rng _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega))).1
        clear * - hbj hcj hxb3; omega
    have hzero : ∑ j : Fin M, (((c)[j.val]'(by clear * - j hcl; omega)).deg - (b[j.val]'(by clear * - j hbl; omega)).deg) = 0 :=
      Finset.sum_eq_zero fun j _ => by have := hall_le j; clear * - this; omega
    clear * - hdiff_ge hzero hb1; omega
  by_cases hex : ∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 ∧
      (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 0
  · exact Or.inl hex
  · have hall_u1 : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg ≤ xb + 1 →
        1 ≤ (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i hle => by
      by_contra h0; exact hex ⟨i, hle, by clear * - h0; omega⟩
    by_cases hxb4 : 4 ≤ xb
    · exfalso
      have hpt : ∀ i : Fin M, 1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
          (b[i.val]'(by clear * - i hbl; omega)).u1 +
          min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
        have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases hhi : (b[i.val]'(by clear * - i hbl; omega)).deg = xb + 2
        · have hc3 := hno_hi_c2 i hhi; clear * - hhi hbr hcr hc3 hxb4; omega
        · have hu1 := hall_u1 i (by clear * - hbr hhi; omega); clear * - hbr hcr hu1 hxb4; omega
      have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← hu1_eq, ← hzip] at hs
      clear * - hs hdiff_ge hover hub_b; omega
    · have hxb_eq3 : xb = 3 := by clear * - hxb3 hxb4; omega
      subst hxb_eq3; right
      have hall_u1_mem : ∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1 := fun it hit hle => by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact hall_u1 ⟨i, by clear * - hi hbl; omega⟩ hle
      have hex_u1_1 : ∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ 4 ∧
          (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 1 := by
        by_contra hno1
        have hge2 : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 4 →
            2 ≤ (b[i.val]'(by clear * - i hbl; omega)).u1 := fun i hle => by
          have h1 := hall_u1 i hle; by_contra hlt2; exact hno1 ⟨i, hle, by clear * - h1 hlt2; omega⟩
        have hpt : ∀ i : Fin M, 1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
            (b[i.val]'(by clear * - i hbl; omega)).u1 +
            min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
          have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
          by_cases hhi : (b[i.val]'(by clear * - i hbl; omega)).deg = 5
          · have hc3 := hno_hi_c2 i hhi; clear * - hhi hbr hcr hc3; omega
          · have hu2 := hge2 i (by clear * - hbr hhi; omega); clear * - hbr hcr hu2; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, ← hu1_eq, ← hzip] at hs
        clear * - hs hdiff_ge hover hub_b; omega
      have hc0_eq5 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 5 := by
        by_contra hne5
        have hc_le4 : ∀ it ∈ c, it.deg ≤ 4 := fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have hle : ((c)[i]'hi).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
          have h5 := (hc_rng _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))).2
          clear * - hle h5 hne5; omega
        have hpt : ∀ i : Fin M, 1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
            (b[i.val]'(by clear * - i hbl; omega)).u1 +
            min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
          have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
          have hc4 := hc_le4 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
          by_cases hhi : (b[i.val]'(by clear * - i hbl; omega)).deg = 5
          · have hc3 := hno_hi_c2 i hhi; clear * - hhi hbr hcr hc3 hc4; omega
          · have hu1 := hall_u1 i (by clear * - hbr hhi; omega); clear * - hbr hcr hu1 hc4; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, ← hu1_eq, ← hzip] at hs
        clear * - hs hdiff_ge hover hub_b; omega
      have hcl2_ex : ∃ z ∈ c, z.deg = 2 ∧ z.ops = [] := by
        by_contra hno_cl2
        have hall_d2 : ∀ z ∈ c, z.deg = 2 → z.ops ≠ [] := fun z hz h2 ho => hno_cl2 ⟨z, hz, h2, ho⟩
        let a2 := (b.filter (fun z => decide (z.deg = 5))).length
        let a1 := (b.filter (fun z => decide (z.deg = 4))).length
        let k2 := (c.filter (fun z => decide (z.deg = 2))).length
        let k5 := (c.filter (fun z => decide (z.deg = 5))).length
        have hd2_eq : (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length = k2 := by
          dsimp only [k2]; congr 1; apply List.filter_congr; intro z hz
          by_cases h2 : z.deg = 2
          · simp [h2, hall_d2 z hz h2]
          · simp [h2]
        have h5_k2 : 3 + sr + 2 * k2 ≤ M + c₁ := by rw [← hd2_eq]; exact h5_d2c rfl (by clear * - hc0_eq5; omega)
        have hsum_b : (b.map S5Item.deg).sum = 3 * M + 2 * a2 + a1 := by
          have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 5) →
              (L.map S5Item.deg).sum = 3 * L.length + 2 * (L.filter (fun z => decide (z.deg = 5))).length +
                (L.filter (fun z => decide (z.deg = 4))).length := by
            intro L hL; induction L with | nil => simp | cons x r ih =>
              have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
              simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
              by_cases h5 : x.deg = 5
              · simp [h5]; clear * - ihr; omega
              · by_cases h4 : x.deg = 4 <;> (simp [h5, h4]; clear * - hx h5 h4 ihr; omega)
          have h1 := haux b hb_rng; rw [hbl] at h1; exact h1
        by_cases hk5_ge : a2 + a1 ≤ k5
        · have htake : ∀ (L : List S5Item) (hL : L.length = M) (hpw : List.Pairwise (fun a b => a.deg ≥ b.deg) L) (D i : ℕ) (hi : i < M),
              i < (L.filter (fun z => decide (D ≤ z.deg))).length → D ≤ (L[i]'(by clear * - hi hL; omega)).deg := by
            intro L hL hpw D i hi hlt; by_contra hltD
            have hsub : (L.filter (fun z => decide (D ≤ z.deg))).length ≤ i := by
              have heq : L.filter (fun z => decide (D ≤ z.deg)) = (L.take i).filter (fun z => decide (D ≤ z.deg)) := by
                conv_lhs => rw [← List.take_append_drop i L]; rw [List.filter_append]
                have hdrop : (L.drop i).filter (fun z => decide (D ≤ z.deg)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro z hz
                  rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
                  have h1 : (L[i + r]'(by simp at hr; clear * - hr hL; omega)).deg ≤ (L[i]'(by clear * - hi hL; omega)).deg := by
                    cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hpw (i := i) (j := i + m + 1) (by omega) (by simp at hr; clear * - hr hL; omega)
                  simp; clear * - h1 hltD; omega
                rw [hdrop, List.append_nil]
              rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (D ≤ z.deg)) (L.take i)
              simp [hL, show min i M = i by clear * - hi; omega] at this; exact this
            clear * - hlt hsub; omega
          have hbf5 : (b.filter (fun z => decide (5 ≤ z.deg))).length = a2 := by
            dsimp only [a2]; congr 1; apply List.filter_congr; intro z hz; have := hb_rng z hz; simp; clear * - this; omega
          have hbf4 : (b.filter (fun z => decide (4 ≤ z.deg))).length = a2 + a1 := by
            have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 5) →
                (L.filter (fun z => decide (4 ≤ z.deg))).length =
                  (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length := by
              intro L hL; induction L with | nil => simp | cons x r ih =>
                have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
                simp only [List.filter_cons, decide_eq_true_eq]
                clear * - hx ihr; split_ifs <;> (try simp only [List.length_cons]) <;> omega
            exact haux b hb_rng
          have hcf5 : (c.filter (fun z => decide (5 ≤ z.deg))).length = k5 := by
            dsimp only [k5]; congr 1; apply List.filter_congr; intro z hz; have := hc_rng z hz; simp; clear * - this; omega
          have hcf3 : (c.filter (fun z => decide (3 ≤ z.deg))).length = M - k2 := by
            dsimp only [k2]; have h1 : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) →
                (L.filter (fun z => decide (3 ≤ z.deg))).length + (L.filter (fun z => decide (z.deg = 2))).length = L.length := by
              intro L hL; induction L with | nil => simp | cons x r ih =>
                have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
                simp only [List.filter_cons, List.length_cons]
                by_cases h3 : 3 ≤ x.deg
                · simp [h3, show ¬ x.deg = 2 by clear * - h3; omega]; clear * - ihr; omega
                · simp [show x.deg = 2 by clear * - hx h3; omega]; clear * - ihr; omega
            have h2 := h1 c hc2; rw [hcl] at h2; clear * - h2; omega
          have hk5_le : k5 ≤ M - k2 := by
            rw [← hcf3, ← hcf5]
            have h1 : ∀ L : List S5Item, (L.filter (fun z => decide (5 ≤ z.deg))).length ≤ (L.filter (fun z => decide (3 ≤ z.deg))).length := by
              intro L; induction L with | nil => simp | cons x r ih =>
                simp only [List.filter_cons]; by_cases h5 : 5 ≤ x.deg
                · simp [h5, show 3 ≤ x.deg by clear * - h5; omega]; exact ih
                · by_cases h3 : 3 ≤ x.deg <;> (simp [h5, h3]; clear * - ih; omega)
            exact h1 c
          have hpt : ∀ i : Fin M, (if i.val < a2 then 1 else 0) + (if i.val < a2 + a1 then 1 else 0) +
              (if i.val < M - k2 then 1 else 0) ≤
              min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
            have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            by_cases h1 : i.val < a2
            · have hb5 := htake b hbl hbpw 5 i.val i.isLt (by rw [hbf5]; exact h1)
              have hc5 := htake c hcl hcpw 5 i.val i.isLt (by rw [hcf5]; clear * - h1 hk5_ge; omega)
              rw [if_pos h1, if_pos (by clear * - h1; omega), if_pos (by clear * - h1 hk5_ge hk5_le; omega)]
              clear * - hb5 hc5; omega
            · by_cases h2 : i.val < a2 + a1
              · have hb4 := htake b hbl hbpw 4 i.val i.isLt (by rw [hbf4]; exact h2)
                have hc5 := htake c hcl hcpw 5 i.val i.isLt (by rw [hcf5]; clear * - h2 hk5_ge; omega)
                rw [if_neg h1, if_pos h2, if_pos (by clear * - h2 hk5_ge hk5_le; omega)]
                clear * - hb4 hc5; omega
              · by_cases h3 : i.val < M - k2
                · have hc3 := htake c hcl hcpw 3 i.val i.isLt (by rw [hcf3]; exact h3)
                  rw [if_neg h1, if_neg h2, if_pos h3]; clear * - hbr hc3; omega
                · rw [if_neg h1, if_neg h2, if_neg h3]; omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hzip] at hs
          have hsum_lt : ∀ m : ℕ, m ≤ M → (∑ i : Fin M, if i.val < m then 1 else 0) = m := fun m hm => by
            rw [Finset.sum_boole, Nat.cast_id]
            have hbij : Finset.univ.filter (fun i : Fin M => i.val < m) =
                (Finset.range m).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this hm; omega⟩) := by
              ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.mk.injEq]
              exact ⟨fun h => ⟨⟨j, Finset.mem_range.mpr h⟩, rfl⟩, fun ⟨⟨r, hr⟩, heq⟩ => by subst heq; exact Finset.mem_range.mp hr⟩
            rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h))]; simp
          rw [hsum_lt a2 (by clear * - hk5_ge hk5_le; omega), hsum_lt (a2 + a1) (by clear * - hk5_ge hk5_le; omega),
            hsum_lt (M - k2) (by omega)] at hs
          clear * - hs h5_k2 hsum_b hs1 hover hk5_ge hk5_le; omega
        · have hno_35 : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = 3 →
              ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ 4 := fun i hbi3 => by
            by_contra hgt4
            have hci5 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 := by have := (hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))).2; clear * - this hgt4; omega
            have hi_lt : i.val < k5 := by
              have hsub : c.take (i.val + 1) = (c.take (i.val + 1)).filter (fun z => decide (z.deg = 5)) := by
                symm; rw [List.filter_eq_self]; intro z hz
                rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_take]
                have h1 : ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ ((c)[r]'(by simp at hr; clear * - hr hcl; omega)).deg := by
                  by_cases he : r = i.val; · subst he; exact le_rfl
                  exact list_pairwise_ge_getElem hcpw (i := r) (j := i.val) (by simp at hr; clear * - hr he; omega) (by clear * - i hcl; omega)
                have h2 := (hc_rng _ (List.getElem_mem (l := c) (n := r) (by simp at hr; clear * - hr hcl; omega))).2
                simp; clear * - h1 h2 hci5; omega
              have hle : (c.take (i.val + 1)).length ≤ k5 := by
                dsimp only [k5]; conv_rhs => rw [← List.take_append_drop (i.val + 1) c]
                rw [List.filter_append, List.length_append, ← hsub]; omega
              simp [hcl] at hle; clear * - hle; omega
            have hge_a : a2 + a1 ≤ i.val := by
              have hbf4 : (b.filter (fun z => decide (4 ≤ z.deg))).length = a2 + a1 := by
                have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg ∧ it.deg ≤ 5) →
                    (L.filter (fun z => decide (4 ≤ z.deg))).length =
                      (L.filter (fun z => decide (z.deg = 5))).length + (L.filter (fun z => decide (z.deg = 4))).length := by
                  intro L hL; induction L with | nil => simp | cons x r ih =>
                    have hx := hL x (by simp); have ihr := ih (fun z hz => hL z (by simp [hz]))
                    simp only [List.filter_cons, decide_eq_true_eq]
                    clear * - hx ihr; split_ifs <;> (try simp only [List.length_cons]) <;> omega
                exact haux b hb_rng
              rw [← hbf4]
              have heq : b.filter (fun z => decide (4 ≤ z.deg)) = (b.take i.val).filter (fun z => decide (4 ≤ z.deg)) := by
                conv_lhs => rw [← List.take_append_drop i.val b]; rw [List.filter_append]
                have hdrop : (b.drop i.val).filter (fun z => decide (4 ≤ z.deg)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro z hz
                  rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
                  have h1 : (b[i.val + r]'(by simp at hr; clear * - hr hbl; omega)).deg ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := by
                    cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := i.val) (j := i.val + m + 1) (by omega) (by simp at hr; clear * - hr hbl; omega)
                  simp; clear * - h1 hbi3; omega
                rw [hdrop, List.append_nil]
              rw [heq]; have := List.length_filter_le (fun z : S5Item => decide (4 ≤ z.deg)) (b.take i.val)
              simp [hbl] at this; exact this
            clear * - hk5_ge hi_lt hge_a; omega
          have hpt : ∀ i : Fin M, 1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
              (b[i.val]'(by clear * - i hbl; omega)).u1 +
              min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
            have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            by_cases h5 : (b[i.val]'(by clear * - i hbl; omega)).deg = 5
            · have hc3 := hno_hi_c2 i h5; clear * - h5 hbr hcr hc3; omega
            · have hu1 := hall_u1 i (by clear * - hbr h5; omega)
              by_cases h3 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3
              · have hc4 := hno_35 i h3; clear * - h3 hbr hcr hu1 hc4; omega
              · clear * - h5 h3 hbr hcr hu1; omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one, ← hu1_eq, ← hzip] at hs
          clear * - hs hdiff_ge hover hub_b; omega
      have hcnt_le4 : 3 ≤ (b.filter (fun z => decide (z.deg ≤ 4))).length := by
        by_contra hlt3
        let nle := (b.filter (fun z => decide (z.deg ≤ 4))).length
        have hlast_c2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
          rcases hcl2_ex with ⟨z, hz, hz2, _⟩
          rcases List.getElem_of_mem hz with ⟨i, hi, rfl⟩
          have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
            by_cases he : i = M - 1; · subst he; exact le_rfl
            exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
          have h2 := (hc_rng _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))).1
          clear * - h1 h2 hz2; omega
        have hhi_b : ∀ i (hi : i < M), i < M - nle → (b[i]'(by clear * - hi hbl; omega)).deg = 5 := by
          intro i hi hlt; by_contra hne5
          have hle4 : (b[i]'(by clear * - hi hbl; omega)).deg ≤ 4 := by have := (hb_rng _ (List.getElem_mem (l := b) (n := i) (by clear * - hi hbl; omega))).2; clear * - this hne5; omega
          have hsub : b.drop i = (b.drop i).filter (fun z => decide (z.deg ≤ 4)) := by
            symm; rw [List.filter_eq_self]; intro z hz
            rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
            have h1 : (b[i + r]'(by simp at hr; clear * - hr hbl; omega)).deg ≤ (b[i]'(by clear * - hi hbl; omega)).deg := by
              cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := i) (j := i + m + 1) (by omega) (by simp at hr; clear * - hr hbl; omega)
            simp; clear * - h1 hle4; omega
          have hle : (b.drop i).length ≤ nle := by
            dsimp only [nle]; conv_rhs => rw [← List.take_append_drop i b]
            rw [List.filter_append, List.length_append, ← hsub]; omega
          simp [hbl] at hle; clear * - hle hlt hi; omega
        have hdiff_le2 : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤ 2 := by
          have hpt : ∀ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
              if i.val = M - 2 then 2 else 0 := fun i => by
            have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            by_cases hm1 : i.val = M - 1
            · rw [if_neg (by clear * - hm1 hM4; omega)]
              have hci2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 := by simpa [hm1] using hlast_c2
              clear * - hbr hci2; omega
            · by_cases hm2 : i.val = M - 2
              · rw [if_pos hm2]; clear * - hbr hcr; omega
              · rw [if_neg hm2]
                have hb5 := hhi_b i.val i.isLt (by clear * - hm1 hm2 i hlt3; omega)
                clear * - hb5 hcr; omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          have hsum_one' : (∑ i : Fin M, if i.val = M - 2 then 2 else 0) = 2 := by
            have hcongr : (∑ i : Fin M, if i.val = M - 2 then 2 else 0) =
                (∑ i : Fin M, if (⟨M - 2, by clear * - hM4; omega⟩ : Fin M) = i then 2 else 0) :=
              Finset.sum_congr rfl (fun i _ => by simp [Fin.ext_iff, eq_comm])
            rw [hcongr, Finset.sum_ite_eq]; simp
          clear * - hs hsum_one'; omega
        have hb1_eq1 : b₁ = 1 := by clear * - hdiff_ge hdiff_le2 hb1; omega
        have hc_m2_ge3 : 3 ≤ ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg := by
          by_contra hlt; have h2 : ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg = 2 := by have := (hc_rng _ (List.getElem_mem (l := c) (n := M - 2) (by clear * - hM4 hcl; omega))).1; clear * - this hlt; omega
          have hzero : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
              by_cases hm1 : i.val = M - 1
              · have hci2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 := by simpa [hm1] using hlast_c2
                clear * - hbr hci2; omega
              · by_cases hm2 : i.val = M - 2
                · have hci2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 := by simpa [hm2] using h2
                  clear * - hbr hci2; omega
                · have hb5 := hhi_b i.val i.isLt (by clear * - hm1 hm2 i hlt3; omega); clear * - hb5 hcr; omega
          clear * - hdiff_ge hzero hb1; omega
        have hd_ge : 3 * (M - 2) + 1 ≤ s5DcapAll b c + 1 := by
          rw [hzip]
          have hpt : ∀ i : Fin M, (if i.val < M - 2 then 3 else if i.val = M - 2 then 1 else 0) ≤
              min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := fun i => by
            have hbr := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega)); have hcr := hc_rng _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            by_cases h1 : i.val < M - 2
            · rw [if_pos h1]
              have hb5 := hhi_b i.val i.isLt (by clear * - h1 hlt3; omega)
              have hc5 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 5 := by
                by_contra hne
                have hc4 : ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ 4 := by clear * - hcr hne; omega
                have hcm2_le4 : ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg ≤ 4 := by
                  have := list_pairwise_ge_getElem hcpw (i := i.val) (j := M - 2) h1 (by clear * - hM4 hcl; omega); clear * - this hc4; omega
                have hdiff_le1 : ∑ j : Fin M, (((c)[j.val]'(by clear * - j hcl; omega)).deg - (b[j.val]'(by clear * - j hbl; omega)).deg) ≤ 1 := by
                  have hpt' : ∀ j : Fin M, (((c)[j.val]'(by clear * - j hcl; omega)).deg - (b[j.val]'(by clear * - j hbl; omega)).deg) ≤
                      if (⟨M - 2, by clear * - hM4; omega⟩ : Fin M) = j then 1 else 0 := fun j => by
                    have hbr' := hb_rng _ (List.getElem_mem (l := b) (n := j.val) (by clear * - j hbl; omega)); have hcr' := hc_rng _ (List.getElem_mem (l := c) (n := j.val) (by clear * - j hcl; omega))
                    by_cases hm1 : j.val = M - 1
                    · rw [if_neg (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hm1 hM4; omega)]
                      have hcj2 : ((c)[j.val]'(by clear * - j hcl; omega)).deg = 2 := by simpa [hm1] using hlast_c2
                      clear * - hbr' hcj2; omega
                    · by_cases hm2 : j.val = M - 2
                      · rw [if_pos (Fin.ext hm2.symm)]
                        have hcj4 : ((c)[j.val]'(by clear * - j hcl; omega)).deg ≤ 4 := by simpa [hm2] using hcm2_le4
                        clear * - hbr' hcj4; omega
                      · rw [if_neg (by intro h; exact hm2 (congrArg Fin.val h).symm)]
                        have hb5' := hhi_b j.val j.isLt (by clear * - hm1 hm2 j hlt3; omega); clear * - hb5' hcr'; omega
                  have hs' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpt' j)
                  simpa [Finset.sum_ite_eq] using hs'
                clear * - hdiff_ge hdiff_le1 hb1; omega
              clear * - hb5 hc5; omega
            · by_cases h2 : i.val = M - 2
              · rw [if_neg h1, if_pos h2]
                have hci3 : 3 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := by simpa [h2] using hc_m2_ge3
                clear * - hbr hci3; omega
              · rw [if_neg h1, if_neg h2]; omega
          have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          have hsum_val : (∑ i : Fin M, if i.val < M - 2 then 3 else if i.val = M - 2 then 1 else 0) = 3 * (M - 2) + 1 := by
            have hsp : ∀ i : Fin M, (if i.val < M - 2 then 3 else if i.val = M - 2 then 1 else 0) =
                (if i.val < M - 2 then 3 else 0) + (if (⟨M - 2, by clear * - hM4; omega⟩ : Fin M) = i then 1 else 0) := fun i => by
              by_cases h1 : i.val < M - 2
              · rw [if_pos h1, if_pos h1, if_neg (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)]
              · rw [if_neg h1, if_neg h1, Nat.zero_add]
                by_cases h2 : i.val = M - 2
                · rw [if_pos h2, if_pos (Fin.ext h2.symm)]
                · rw [if_neg h2, if_neg (fun h => h2 (congrArg Fin.val h).symm)]
            simp_rw [hsp]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
            have hbij : Finset.univ.filter (fun i : Fin M => i.val < M - 2) =
                (Finset.range (M - 2)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; clear * - this; omega⟩) := by
              ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Fin.mk.injEq]
              exact ⟨fun h => ⟨⟨j, Finset.mem_range.mpr h⟩, rfl⟩, fun ⟨⟨r, hr⟩, heq⟩ => by subst heq; exact Finset.mem_range.mp hr⟩
            rw [← Finset.sum_filter, hbij, Finset.sum_const,
              Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h))]
            simp [smul_eq_mul, mul_comm]
          rw [hsum_val] at hs; exact hs
        clear * - hd_ge hover hsrb hb1_eq1 hM4; omega
      exact ⟨rfl, hcl2_ex, hall_u1_mem, hcnt_le4, hex_u1_1⟩


private lemma s5_exists_last_deg {M D : ℕ} (c : List S5Item) (hcl : c.length = M)
    (hex : ∃ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg = D) :
    ∃ hc : Fin M, ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = D ∧
      ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = D → j ≤ hc.val := by
  have hne : (Finset.univ.filter (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg = D)).Nonempty := by
    rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hne with ⟨hc, hhc_m, hhc_max⟩
  exact ⟨hc, (Finset.mem_filter.mp hhc_m).2, fun j hj hdeg =>
    hhc_max ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩)⟩


private lemma s5_dirty2_c0_gt_bm1 {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b) (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c)
    (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
    (hb0 : 3 ≤ (b[0]'(by clear * - hM3 hbl; omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hover : s5DcapAll b c < sr) :
    (b[M - 1]'(by clear * - hM3 hbl; omega)).deg < ((c)[0]'(by clear * - hM3 hcl; omega)).deg := by
  by_contra hle
  have hall : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := fun i => by
    have h1 : ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM3 hcl; omega)).deg :=
      s5h_getElem_deg_le_zero hcpw _ _
    have h2 : (b[M - 1]'(by clear * - hM3 hbl; omega)).deg ≤ (b[i.val]'(by clear * - i hbl; omega)).deg :=
      s5h_getElem_deg_le_of_le hbpw (by clear * - i; omega) _ _
    clear * - h1 h2 hle; omega
  have hpos := s5_dcap_add_pos_diff b c (by clear * - hM3; omega) hbl hcl hb2 hc2 hb0 hc0
  have hzero : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) = 0 :=
    Finset.sum_eq_zero fun i _ => by have := hall i; clear * - this; omega
  clear * - hpos hzero hs1 hs2 hover hb1 hM3; omega


private lemma s5_dirty2_step_core {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    ∀ (jb hc jc : Fin M) (_hjc_ne : jc ≠ hc)
    (_hjb_le : (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).deg ≤ xb + 1)
    (_hlt : ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).deg < (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).deg)
    (_hc0'_ge3 : 3 ≤ ((c)[hc.val]'(s5h_lt_eq hcl hc.isLt)).deg -
      ((b[jb.val]'(s5h_lt_eq hbl jb.isLt)).deg - ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).deg))
    (_hhc_last : ∀ j (hj : j < M), ((c)[j]'(s5h_lt_eq hcl hj)).deg = ((c)[hc.val]'(s5h_lt_eq hcl hc.isLt)).deg → j ≤ hc.val)
    (_hcj_op1 : ∀ op ∈ ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).ops, s5OpDF op = 1)
    (_hcj_d2_or_cl : ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).deg = 2 ∨ ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).ops = [])
    (_hO_ch : s5ItemO ((c)[hc.val]'(s5h_lt_eq hcl hc.isLt)) = 0 ∨
      (Dm ≤ 2 ∧ xb = 3 ∧ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ 4 ∧ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ 5 ∧
        (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).u1 = 0 ∧ ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).u1 = 0))
    (_hch'_deg_O : ((c)[hc.val]'(s5h_lt_eq hcl hc.isLt)).deg -
        ((b[jb.val]'(s5h_lt_eq hbl jb.isLt)).deg - ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).deg) ≤ 4 ∨
      (xb = 4 ∧ ((c)[hc.val]'(s5h_lt_eq hcl hc.isLt)).deg -
          ((b[jb.val]'(s5h_lt_eq hbl jb.isLt)).deg - ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).deg) = 5 ∧
        (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).u1 = 0 ∧ ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).u1 = 0 ∧
        s5ItemO ((c)[hc.val]'(s5h_lt_eq hcl hc.isLt)) = 0 ∧ ∀ z ∈ c, 3 ≤ z.deg))
    (_hbj_u1_ok : (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).u1 = 0 ∨
      (xb = 3 ∧ (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).u1 = 1 ∧ ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).u1 = 0 ∧
        3 ≤ (b.filter (fun z => decide (z.deg ≤ 4))).length ∧ ∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1))
    (_hb0_keep : jb.val = 0 → (∀ it ∈ b, it.deg ≤ xb + 1) →
      5 ≤ xb ∨ (xb = 4 ∧ ∀ it ∈ b, it.deg = 4 → 1 ≤ it.dF))
    (_hno_c4_dm3 : xb = 3 → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ 4 → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ 5 →
      (b[jb.val]'(s5h_lt_eq hbl jb.isLt)).u1 = 0 ∧ ((c)[jc.val]'(s5h_lt_eq hcl jc.isLt)).u1 = 0),
    let bj := b[jb.val]'(s5h_lt_eq hbl jb.isLt)
    let cj := (c)[jc.val]'(s5h_lt_eq hcl jc.isLt)
    let c0 := (c)[hc.val]'(s5h_lt_eq hcl hc.isLt)
    let op := S5Op.pairC bj.deg cj.deg bj.ops cj.ops
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cj.deg), op :: c0.ops⟩
    let srn := sr - (bj.deg - 2)
    let Dm1 := max Dm (2 + bj.u1 + cj.u1)
    ∃ (bn cn : List S5Item) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm1 ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, xb ≤ it.deg) ∧
      (4 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧
        (5 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF))) ∧
      (3 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) ∧
      (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ it.deg + 2) ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
        (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg → s5ItemO it ≤ Dm1)) ∧
      (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg → (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ xb + 1)) ∧
      (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
      (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) ∧
      (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) ∧
      c0' ∈ cn := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hb3 : ∀ it ∈ b, 3 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - hb0_inv; omega
  have hb_u1_eq_dF : ∀ it ∈ b, it.u1 = it.dF := fun it hit => by
    have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
    have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); clear * - h1 h2; omega
  have hUb_eq : s5ItemsU1 b = s5ItemsDF b := by
    dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left; exact hb_u1_eq_dF
  have hbm1_lt_c0 := s5_dirty2_c0_gt_bm1 b c (by clear * - hM4; omega) hb1 hbl hcl hbpw hcpw hb2 hc2 hb0_3 hc0 hs1 hs2 hover
  have hsr_ge_xb : ∀ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 →
      (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := fun jb hjb_le => by
    have hmin_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 3 ≤ s5DcapAll b c := by
      have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
      have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
      have h1 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 3) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 3) ≤ s5DcapAll b c := by
        simp only [s5DcapAll, hhd_b, hhd_c]; exact Nat.le_add_right _ _
      have hbm := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have hjb_le0 := s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega)
      clear * - h1 hbm hjb_le0 hjb_le hbm1_lt_c0 hxb3; omega
    clear * - hmin_ge hover; omega
  intro jb hc jc hjc_ne hjb_le hlt hc0'_ge3 hhc_last hcj_op1 hcj_d2_or_cl hO_ch hch'_deg_O hbj_u1_ok hb0_keep hno_c4_dm3 bj cj c0 op c0' srn Dm1
  have hjb_keep : ∃ kb, ∃ hkbM : kb < M, kb ≠ jb.val ∧ 3 ≤ (b[kb]'(by clear * - hkbM hbl; omega)).deg := by
    by_cases hj0 : jb.val = 0
    · exact ⟨1, by clear * - hM4; omega, by clear * - hj0; omega, hb3 _ (List.getElem_mem _)⟩
    · exact ⟨0, by clear * - hM4; omega, Ne.symm hj0, hb3 _ (List.getElem_mem _)⟩
  rcases s5_pk_step_pairC_host b c hM4 hbl hcl hb_all hc_all jb.isLt hc.isLt jc.isLt
      (fun h => hjc_ne (Fin.ext h)) hjb_keep (Or.inl hc0'_ge3) hlt
      (by clear * - hc0'_ge3; omega) (hsr_ge_xb jb hjb_le) hs1 hs2 hsrc hsrb with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
     hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
  have hbd2 : ∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1 := fun z hz h2 => by
    have := hb3 z hz; clear * - this h2; omega
  change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_ms
  change (cj ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) at hcn_ms
  change c0' ∈ cn at hc0'_in
  have hbrep : ∃ w ∈ bn, 3 ≤ w.deg ∧ bj.dF ≤ w.dF := by
    rcases hbj_u1_ok with h0 | ⟨_, hu1_1, _, hcnt3, hall1⟩
    · have hbj0 : bj.dF = 0 := by rw [← hb_u1_eq_dF _ (List.getElem_mem _)]; exact h0
      exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, hbn0_3, by omega⟩
    · have hcnt_bn : 2 ≤ (bn.filter (fun z => decide (z.deg ≤ 4))).length := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg ≤ 4))).card) hbn_ms
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq] at h1
        clear * - h1 hcnt3
        split_ifs at h1 <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;> omega
      have hne : bn.filter (fun z => decide (z.deg ≤ 4)) ≠ [] := List.ne_nil_of_length_pos (by clear * - hcnt_bn; omega)
      rcases List.exists_mem_of_ne_nil _ hne with ⟨w, hw⟩
      have hwin : w ∈ bn := (List.mem_filter.mp hw).1
      have hw4 : w.deg ≤ 4 := by simpa using (List.mem_filter.mp hw).2
      have hw_b : w ∈ b := by
        have hm : w ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hwin]
        rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
      exact ⟨w, hwin, hb3 w hw_b, by rw [← hb_u1_eq_dF _ (List.getElem_mem _), ← hb_u1_eq_dF w hw_b]; have := hall1 w hw_b hw4; clear * - this hu1_1; omega⟩
  rcases s5_F3A_pairC_step_inv b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
      jb.isLt hc.isLt jc.isLt (hb3 _ (List.getElem_mem _)) (hsr_ge_xb jb hjb_le) hDm1
      hb_op1 hc_ops hcj_op1 hbd2 hbrep hub_b hDm_O_ex hbn_ms hcn_ms hc0'_in with
    ⟨hbn_sub, hcn_mem, hop_df, hc0'_O, hc0'_u1, hbn_op1, hcn_ops, _, hub_bn, _, hcn0_le, hDm_O_exn⟩
  have hbn_ge : ∀ it ∈ bn, xb ≤ it.deg := fun it hit => hb_ge it (hbn_sub it hit)
  change ∀ it ∈ cn, it = c0' ∨ it ∈ c at hcn_mem
  change s5ItemO c0' = 2 + bj.u1 + cj.u1 + s5ItemO c0 at hc0'_O
  change c0'.u1 = c0.u1 at hc0'_u1
  have hcn_le : ∀ it ∈ cn, it.deg ≤ xb + 2 := fun it hit => by
    rcases hcn_mem it hit with rfl | hin
    · have := hc_le c0 (List.getElem_mem _); dsimp only [c0']; clear * - this; omega
    · exact hc_le it hin
  have hbn0_le_b0 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
    rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
    rw [← heq]; cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  have hbn_gap : ∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + 2 := fun it hit hne =>
    le_trans hbn0_le_b0 (hb_gap it (hbn_sub it hit) hne)
  have hbn0_inv : 4 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∧
      (5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF)) := by
    by_cases h5 : 5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg
    · exact ⟨by clear * - h5; omega, Or.inl h5⟩
    · have hbn0_in_b := hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))
      by_cases hjb0 : jb.val = 0
      · have hall_le : ∀ it ∈ b, it.deg ≤ xb + 1 := fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have h1 : (b[i]'hi).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
            cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
          have h2 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ xb + 1 := by simpa [hjb0] using hjb_le
          clear * - h1 h2; omega
        rcases hb0_keep hjb0 hall_le with hxb5 | ⟨hxb4, hall4⟩
        · exfalso; have := hbn_ge _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)); clear * - this h5 hxb5; omega
        · have hd4 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 4 := by
            have := hbn_ge _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega)); clear * - this h5 hxb4; omega
          exact ⟨by clear * - hd4; omega, Or.inr ⟨hxb4, hall4 _ hbn0_in_b hd4⟩⟩
      · have hb0_in_bn : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
          have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
          by_cases heq_it : bj = b[0]'(by clear * - hM4 hbl; omega)
          · have h2 : 2 ≤ b.count (b[0]'(by clear * - hM4 hbl; omega)) := by
              have hlen_sub : 2 ≤ (b.filter (fun z => decide (z = b[0]'(by clear * - hM4 hbl; omega)))).length := by
                have h1 : (b.filter (fun z => decide (z = b[0]'(by clear * - hM4 hbl; omega)))).length =
                    ∑ i : Fin M, if b[i.val]'(by clear * - i hbl; omega) = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0 := by
                  have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z = b[0]'(by clear * - hM4 hbl; omega)))).length =
                      (L.map (fun z => if z = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0)).sum := by
                    intro L; induction L with | nil => simp | cons x r ih =>
                      simp only [List.filter_cons, List.map_cons, List.sum_cons]
                      by_cases h : x = b[0]'(by clear * - hM4 hbl; omega) <;> (simp [h]; clear * - ih; omega)
                  rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
                rw [h1]
                have hne0 : (⟨0, by clear * - hM4; omega⟩ : Fin M) ≠ jb := fun h => hjb0 (congrArg Fin.val h).symm
                have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if b[i.val]'(by clear * - i hbl; omega) = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0)
                  (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, jb} : Finset (Fin M)))
                rw [Finset.sum_pair hne0] at hle
                have hjb0_eq : b[jb.val]'(by clear * - jb hbl; omega) = b[0]'(by clear * - hM4 hbl; omega) := heq_it
                simp only [hjb0_eq, ↓reduceIte] at hle; exact hle
              rwa [List.count_eq_length_filter]
            simp only [Multiset.count_cons_self, Multiset.coe_count, heq_it] at hcnt
            exact List.count_pos_iff.mp (by clear * - hcnt h2; omega)
          · simp only [Multiset.count_cons_of_ne (Ne.symm heq_it), Multiset.coe_count] at hcnt
            exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
        have hge_b0 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
          rcases List.getElem_of_mem hb0_in_bn with ⟨i, hi, heq⟩
          rw [← heq]; cases i with | zero => exact le_rfl | succ m =>
            exact list_pairwise_ge_getElem (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
        have hlt5 : ¬ 5 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - h5 hge_b0; omega
        rcases hb0_inv.2.resolve_left hlt5 with ⟨hxb4, hB01⟩
        have hd_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - hge_b0 hbn0_le_b0; omega
        have hdF_ge : (b[0]'(by clear * - hM4 hbl; omega)).dF ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF := by
          rcases List.getElem_of_mem hb0_in_bn with ⟨i, hi, heq⟩
          cases i with
          | zero => rw [← heq]
          | succ m =>
            have hlex := list_pairwise_getElem hbnlex (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
            rw [heq] at hlex; dsimp only [s5LexItems] at hlex; clear * - hlex hd_eq; omega
        exact ⟨by clear * - hb0_inv hge_b0; omega, Or.inr ⟨hxb4, by clear * - hB01 hdF_ge; omega⟩⟩
  have hc_On : ∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
      (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg → s5ItemO it ≤ Dm1) := fun it hit hOpos => by
    rcases hcn_mem it hit with rfl | hin
    · refine ⟨hc0'_ge3, ?_, fun hcond => ?_⟩
      · rcases hch'_deg_O with h4 | ⟨hxb4, h5, hbu0, hcu0, hO0, hall3⟩
        · exact Or.inl h4
        · right; refine ⟨hxb4, h5, by dsimp only [bj, cj, c0] at hc0'_O; clear * - hc0'_O hbu0 hcu0 hO0; omega, fun z hz => ?_⟩
          rcases hcn_mem z hz with rfl | hzin; { exact hc0'_ge3 }; { exact hall3 z hzin }
      · rcases hO_ch with hO0 | ⟨hdm2, hxb3', hc0_4, hb0_5, hbu0, hcu0⟩
        · dsimp only [Dm1, bj, cj, c0] at hc0'_O ⊢; clear * - hc0'_O hO0; omega
        · exfalso; dsimp only [Dm1] at hcond
          rcases hcond with h3 | h5 | hne3 | hb6
          · dsimp only [bj, cj] at h3; clear * - h3 hdm2 hbu0 hcu0; omega
          · clear * - h5 hcn0_le hc0_4; omega
          · exact hne3 hxb3'
          · clear * - hb6 hbn0_le_b0 hb0_5; omega
    · have h1 := hc_O it hin hOpos
      refine ⟨h1.1, ?_, fun hcond => ?_⟩
      · rcases h1.2.1 with h4 | ⟨hxb4, h5, hO2, hall3⟩
        · exact Or.inl h4
        · right; refine ⟨hxb4, h5, hO2, fun z hz => ?_⟩
          rcases hcn_mem z hz with rfl | hzin; { exact hc0'_ge3 }; { exact hall3 z hzin }
      · have hold_cond : 3 ≤ Dm ∨ 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
          rcases hcond with h3 | h5 | hne3 | hb6
          · by_cases hdm3 : 3 ≤ Dm
            · exact Or.inl hdm3
            · by_cases hxb3' : xb = 3
              · by_cases hc05 : 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
                · exact Or.inr (Or.inl hc05)
                · by_cases hb06 : 6 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg
                  · exact Or.inr (Or.inr (Or.inr hb06))
                  · exfalso; have h00 := hno_c4_dm3 hxb3' (by clear * - hc05; omega) (by clear * - hb06; omega)
                    dsimp only [Dm1, bj, cj] at h3; clear * - h3 hdm3 h00; omega
              · exact Or.inr (Or.inr (Or.inl hxb3'))
          · exact Or.inr (Or.inl (le_trans h5 hcn0_le))
          · exact Or.inr (Or.inr (Or.inl hne3))
          · exact Or.inr (Or.inr (Or.inr (le_trans hb6 hbn0_le_b0)))
        exact le_trans (h1.2.2 hold_cond) (le_max_left _ _)
  have hc_d2_u1n : ∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1 := fun z hz h2 => by
    rcases hcn_mem z hz with rfl | hin
    · dsimp only [c0', c0, bj, cj] at h2; clear * - hc0'_ge3 h2; omega
    · exact hc_d2_u1 z hin h2
  have hmax_u0n : ∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < (cn[0]'(by clear * - hM4 hcnl; omega)).deg → (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ xb + 1) := by
    rcases hmax_u0 with ⟨w, hw_in, hw3, hwu1, hw_lt⟩
    by_cases hu0z : u0 = 0
    · exact ⟨cn[0]'(by clear * - hM4 hcnl; omega), List.getElem_mem _, hcn0_3, by omega, fun h => by omega⟩
    · have hw_ne_cj : w ≠ cj := fun h => by
        rw [h] at hw3 hwu1
        rcases hcj_d2_or_cl with h2 | hnil
        · dsimp only [cj] at hw3; clear * - hw3 h2; omega
        · dsimp only [cj] at hwu1; simp [S5Item.u1, s5ItemU1, hnil] at hwu1; clear * - hwu1 hu0z; omega
      by_cases hwc0 : w = c0
      · subst hwc0
        by_cases hdeg2 : c0.deg = xb + 2 ∧ 0 < hc.val
        · -- c[0] still has deg = xb + 2, O = 0, and by s5LexItems c0.u1 <= c[0].u1, and c[0] ∈ cn!
          have hc0_deg : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = xb + 2 := by
            have h1 := list_pairwise_ge_getElem hcpw (i := 0) (j := hc.val) hdeg2.2 (by clear * - hc hcl; omega)
            have h2 := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))
            dsimp only [c0] at hdeg2; clear * - h1 h2 hdeg2; omega
          have hO0_0 : s5ItemO ((c)[0]'(by clear * - hM4 hcl; omega)) = 0 := by
            by_contra hp; have := (hc_O ((c)[0]'(by clear * - hM4 hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
            rcases this with h4 | ⟨hxb4, h5, _, _⟩
            · clear * - hc0_deg hxb3 h4; omega
            · clear * - hc0_deg hxb4 h5; omega
          have hO0_h : s5ItemO c0 = 0 := by
            by_contra hp; have := (hc_O c0 (List.getElem_mem _) (by clear * - hp; omega)).2.1
            rcases this with h4 | ⟨hxb4, h5, _, _⟩
            · clear * - hdeg2 hxb3 h4; omega
            · clear * - hdeg2 hxb4 h5; omega
          have hlex := list_pairwise_getElem hclex (i := 0) (j := hc.val) hdeg2.2 (by clear * - hc hcl; omega)
          have hsp0 := s5Item_dF_eq_u1_add_O ((c)[0]'(by clear * - hM4 hcl; omega)) (fun q hq => (hc_ops _ (List.getElem_mem _) q hq).1)
          have hsph := s5Item_dF_eq_u1_add_O c0 (fun q hq => (hc_ops c0 (List.getElem_mem _) q hq).1)
          have hu1_0 : u0 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).u1 := by
            dsimp only [s5LexItems] at hlex; dsimp only [c0] at hdeg2 hsph hO0_h hwu1; clear * - hlex hdeg2 hc0_deg hsp0 hsph hO0_0 hO0_h hwu1; omega
          have hc0_in_cn : (c)[0]'(by clear * - hM4 hcl; omega) ∈ cn := by
            have hcnt := congrArg (fun m : Multiset S5Item => m.count ((c)[0]'(by clear * - hM4 hcl; omega))) hcn_ms
            have hne_cj0 : cj ≠ (c)[0]'(by clear * - hM4 hcl; omega) := fun h => by
              have h1 := congrArg S5Item.deg h; dsimp only [cj] at h1; clear * - h1 hc0_deg hlt hjb_le; omega
            by_cases heq_h : c0 = (c)[0]'(by clear * - hM4 hcl; omega)
            · have h2 : 2 ≤ c.count ((c)[0]'(by clear * - hM4 hcl; omega)) := by
                rw [List.count_eq_length_filter]
                have haux : (c.filter (fun z => z == (c)[0]'(by clear * - hM4 hcl; omega))).length =
                    ∑ i : Fin M, if (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega) then 1 else 0 := by
                  have h1 : ∀ L : List S5Item, (L.filter (fun z => z == (c)[0]'(by clear * - hM4 hcl; omega))).length =
                      (L.map (fun z => if z = (c)[0]'(by clear * - hM4 hcl; omega) then 1 else 0)).sum := by
                    intro L; induction L with | nil => simp | cons x r ih =>
                      simp only [List.filter_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                      by_cases h : x = (c)[0]'(by clear * - hM4 hcl; omega) <;> (simp [h]; clear * - ih; omega)
                  rw [h1 c, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
                rw [haux]
                have hne0 : (⟨0, by clear * - hM4; omega⟩ : Fin M) ≠ hc := fun h => by have := congrArg Fin.val h; dsimp only at this; clear * - this hdeg2; omega
                have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin M => if (c)[i.val]'(by clear * - i hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega) then 1 else 0)
                  (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, hc} : Finset (Fin M)))
                rw [Finset.sum_pair hne0] at hle
                have hhc0_eq : (c)[hc.val]'(by clear * - hc hcl; omega) = (c)[0]'(by clear * - hM4 hcl; omega) := heq_h
                simp only [hhc0_eq, ↓reduceIte] at hle; exact hle
              simp only [Multiset.count_cons_of_ne hne_cj0.symm, Multiset.count_cons_self, Multiset.coe_count, heq_h] at hcnt
              have hne_c0' : c0' ≠ (c)[0]'(by clear * - hM4 hcl; omega) := fun h => by
                have := congrArg S5Item.deg h; dsimp only [c0', c0, bj, cj] at this hdeg2; clear * - this hc0_deg hdeg2 hlt; omega
              rw [Multiset.count_cons_of_ne hne_c0'.symm, Multiset.coe_count] at hcnt
              exact List.count_pos_iff.mp (by clear * - hcnt h2; omega)
            · simp only [Multiset.count_cons_of_ne hne_cj0.symm, Multiset.count_cons_of_ne (Ne.symm heq_h), Multiset.coe_count] at hcnt
              have hpos : 0 < c.count ((c)[0]'(by clear * - hM4 hcl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
              exact List.count_pos_iff.mp (by by_cases h' : (c)[0]'(by clear * - hM4 hcl; omega) = c0'; { rw [h', Multiset.count_cons_self, Multiset.coe_count] at hcnt; rw [h'] at hpos ⊢; clear * - hcnt hpos; omega }; { rw [Multiset.count_cons_of_ne h', Multiset.coe_count] at hcnt; clear * - hcnt hpos; omega })
          refine ⟨(c)[0]'(by clear * - hM4 hcl; omega), hc0_in_cn, by clear * - hc0_deg hxb3; omega, hu1_0, fun hlt_cn => ?_⟩
          exfalso; have := hcn_le _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)); clear * - hlt_cn hc0_deg this; omega
        · -- Either c0.deg <= xb + 1 (so c[0].deg <= xb + 1) OR hc = 0 (so all xb+2 are gone -> cn[0].deg <= xb + 1)!
          refine ⟨c0', hc0'_in, hc0'_ge3, by rw [hc0'_u1]; exact hwu1, fun _ => ?_⟩
          by_cases hc0_eq2 : c0.deg = xb + 2
          · have hhc0 : hc.val = 0 := by clear * - hdeg2 hc0_eq2; omega
            -- No other item in c has deg = xb + 2!
            rcases hcn_mem _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)) with h | hin
            · rw [h]; dsimp only [c0', c0, bj, cj] at hc0_eq2 ⊢; clear * - hc0_eq2 hlt; omega
            · by_contra hgt
              have h2 : (cn[0]'(by clear * - hM4 hcnl; omega)).deg = xb + 2 := by
                have := hcn_le _ (List.getElem_mem (l := cn) (n := 0) (by clear * - hM4 hcnl; omega)); clear * - this hgt; omega
              have hcnt := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = xb + 2))).card) hcn_ms
              have hcj_ne2 : cj.deg ≠ xb + 2 := by dsimp only [cj]; clear * - hlt hjb_le; omega
              have hc0'_ne2 : c0'.deg ≠ xb + 2 := by dsimp only [c0', c0, bj, cj] at hc0_eq2 ⊢; clear * - hc0_eq2 hlt; omega
              simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
                hcj_ne2, hc0_eq2, hc0'_ne2, ↓reduceIte,
                Multiset.card_add, Multiset.card_singleton, zero_add] at hcnt
              have hlen1 : (c.filter (fun z => decide (z.deg = xb + 2))).length ≤ 1 := by
                have heq : c.filter (fun z => decide (z.deg = xb + 2)) = (c.take 1).filter (fun z => decide (z.deg = xb + 2)) := by
                  conv_lhs => rw [← List.take_append_drop 1 c, List.filter_append]
                  have hdrop : (c.drop 1).filter (fun z => decide (z.deg = xb + 2)) = [] := by
                    rw [List.filter_eq_nil_iff]; intro z hz
                    rcases List.getElem_of_mem hz with ⟨r, hr, rfl⟩; rw [List.getElem_drop]
                    simp only [decide_eq_true_eq]; intro heq2
                    have := hhc_last (1 + r) (by simp at hr; clear * - hr hcl; omega) (by dsimp only [c0] at hc0_eq2; rw [hc0_eq2]; exact heq2)
                    clear * - this hhc0; omega
                  rw [hdrop, List.append_nil]
                rw [heq]; have hle_t := List.length_filter_le (fun z : S5Item => decide (z.deg = xb + 2)) (c.take 1)
                have htl1 : (c.take 1).length ≤ 1 := by simp [List.length_take]
                clear * - hle_t htl1; omega
              have hpos_cn : 1 ≤ (cn.filter (fun z => decide (z.deg = xb + 2))).length := by
                have hne : cn.filter (fun z => decide (z.deg = xb + 2)) ≠ [] := by
                  intro hn; have hm : cn[0]'(by clear * - hM4 hcnl; omega) ∈ cn.filter (fun z => decide (z.deg = xb + 2)) := List.mem_filter.mpr ⟨List.getElem_mem _, by simp [h2]⟩
                  rw [hn] at hm; simp at hm
                exact List.length_pos_of_ne_nil hne
              clear * - hcnt hlen1 hpos_cn; omega
          · by_cases hlt_c0 : c0.deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg
            · exact le_trans hcn0_le (hw_lt hlt_c0)
            · have h1 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ xb + 1 := by
                have := hc_le c0 (List.getElem_mem _); clear * - this hc0_eq2 hlt_c0; omega
              exact le_trans hcn0_le h1
      · -- w != c0 and w != cj -> w ∈ cn!
        have hw_cn : w ∈ cn := by
          have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hcn_ms
          simp only [Multiset.count_cons_of_ne hw_ne_cj, Multiset.count_cons_of_ne hwc0, Multiset.coe_count] at hcnt
          have hpos : 0 < c.count w := List.count_pos_iff.mpr hw_in
          exact List.count_pos_iff.mp (by by_cases h' : w = c0'; { rw [h', Multiset.count_cons_self, Multiset.coe_count] at hcnt; rw [h'] at hpos ⊢; clear * - hcnt hpos; omega }; { rw [Multiset.count_cons_of_ne h', Multiset.coe_count] at hcnt; clear * - hcnt hpos; omega })
        refine ⟨w, hw_cn, hw3, hwu1, fun hlt_cn => ?_⟩
        have hlt_c : w.deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg := lt_of_lt_of_le hlt_cn hcn0_le
        exact le_trans hcn0_le (hw_lt hlt_c)
  have hU1_cn_eq : s5ItemsU1 cn + cj.u1 = s5ItemsU1 c := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    change s5ItemU1 c0' = s5ItemU1 c0 at hc0'_u1
    rw [hc0'_u1] at h1
    dsimp only [s5ItemsU1, S5Item.u1]; clear * - h1; omega
  have hM_sr_c1 : M + 1 ≤ sr + c₁ := by
    have hsb : 3 * M + 2 ≤ (b.map S5Item.deg).sum := by
      rcases hb0_inv.2 with h5 | ⟨hxb4, _⟩
      · cases h : b with
        | nil => simp [h] at hbl; clear * - hbl hM4; omega
        | cons a tl =>
          simp only [List.map_cons, List.sum_cons]
          have htl : 3 * tl.length ≤ (tl.map S5Item.deg).sum := by
            have := list_length_mul_le_sum (L := tl.map S5Item.deg) (a := 3)
              (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; exact hb3 it (by rw [h]; simp [hit]))
            simpa [mul_comm] using this
          have ha5 : 5 ≤ a.deg := by simpa [h] using h5
          have htll : tl.length = M - 1 := by simp [h] at hbl; clear * - hbl hM4; omega
          clear * - htl ha5 htll hM4; omega
      · have h4 : 4 * b.length ≤ (b.map S5Item.deg).sum := by
          have := list_length_mul_le_sum (L := b.map S5Item.deg) (a := 4)
            (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; have := hb_ge it hit; clear * - this hxb4; omega)
          simpa [mul_comm] using this
        rw [hbl] at h4; clear * - h4 hM4; omega
    clear * - hsb hs1; omega
  have hDm_ubn : 3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF) := fun hDm1_3 => by
    dsimp only [Dm1] at hDm1_3 ⊢
    by_cases hle : Dm ≤ 2 + bj.u1 + cj.u1
    · rw [max_eq_right hle]
      rcases hbj_u1_ok with h0 | ⟨_, hu1_1, hcu0, _, _⟩
      · left
        have hcj_le : cj.u1 ≤ u0 + 1 := by
          rcases hcj_d2_or_cl with h2 | hnil
          · exact hc_d2_u1 cj (List.getElem_mem _) h2
          · dsimp only [cj]; simp [S5Item.u1, s5ItemU1, hnil]
        have hU1cn_ge : u0 ≤ s5ItemsU1 cn := by
          rcases hmax_u0n with ⟨w, hwin, _, hwu1, _⟩
          have := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hwin)
          dsimp only [s5ItemsU1, S5Item.u1] at hwu1 ⊢; clear * - this hwu1; omega
        dsimp only [bj, cj] at hcj_le hU1_cn_eq ⊢
        exact ⟨by clear * - h0 hcj_le; omega, by clear * - h0 hcj_le hU1cn_ge hU1_cn_eq hM_sr_c1 hub_c; omega⟩
      · dsimp only [bj, cj] at *
        right; refine ⟨by clear * - hu1_1 hcu0; omega, by clear * - hM_sr_c1 hsrc; omega, ?_⟩
        rcases hbrep with ⟨w, hwin, hw3, hwdf⟩
        exact ⟨w, hwin, hw3, by rw [← hb_u1_eq_dF _ (List.getElem_mem _)] at hwdf; clear * - hwdf hu1_1; omega⟩
    · have hmax : max Dm (2 + bj.u1 + cj.u1) = Dm := max_eq_left (by clear * - hle; omega)
      rw [hmax]
      rcases hDm_ub (by clear * - hDm1_3 hmax; omega) with h | ⟨h3, hc12, w, hwin, hw3, hw1⟩
      · exact Or.inl h
      · right; refine ⟨h3, hc12, ?_⟩
        by_cases hwbj : w = bj
        · subst hwbj; rcases hbrep with ⟨w', hw'in, hw'3, hw'df⟩; exact ⟨w', hw'in, hw'3, by clear * - hw1 hw'df; omega⟩
        · have hw_bn : w ∈ bn := by
            have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
            simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
            exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr hwin)
          exact ⟨w, hw_bn, hw3, hw1⟩
  have hub_cn : 3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ := by
    have hbj3 := hb3 bj (List.getElem_mem _)
    have hsr_ge := hsr_ge_xb jb hjb_le
    dsimp only [srn, bj] at hbj3 ⊢; clear * - hub_c hU1_cn_eq hbj3 hsr_ge; omega
  exact ⟨bn, cn, hbnl, hcnl, le_trans hDm1 (le_max_left _ _), hbnlex, hcnlex, hbn_all, hcn_all,
    hbn_ge, hbn0_inv, hcn0_3, hcn_le, hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n,
    hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn,
    hbn_ms, hcn_ms, hc0'_in⟩


private lemma s5_dirty2_step_last2_props {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (_hxb3 : 3 ≤ xb) (_hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (_hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (_hb_all : ∀ it ∈ b, it.valid true) (_hc_all : ∀ it ∈ c, it.valid false)
    (_hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (_hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (_hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (_hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (_hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (_hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (_hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (_hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (_hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (_hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (_hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (_hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (_hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (_hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (_hover : s5DcapAll b c < sr) :
    ((c)[M - 1]'(s5h_ltm1_ge4 hcl hM4)).deg = 2 →
    (∀ op ∈ ((c)[M - 1]'(s5h_ltm1_ge4 hcl hM4)).ops, s5OpDF op = 1) ∧
    ((∃ z ∈ c, z.deg = 2 ∧ z.ops = []) → ((c)[M - 1]'(s5h_ltm1_ge4 hcl hM4)).ops = []) ∧
    (((c)[M - 1]'(s5h_ltm1_ge4 hcl hM4)).ops ≠ [] → ∀ z ∈ c, z.deg = 2 → z.ops ≠ []) := fun h2 => by
  have hO0 : s5ItemO ((c)[M - 1]'(s5h_ltm1_ge4 hcl hM4)) = 0 := by
    by_contra hp; have := (hc_O ((c)[M - 1]'(s5h_ltm1_ge4 hcl hM4)) (List.getElem_mem _) (by clear * - hp; omega)).1; clear * - this h2; omega
  have hop1 : ∀ op ∈ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops, s5OpDF op = 1 := fun op hop => by
    have hge1 := (hc_ops _ (List.getElem_mem _) op hop).1
    by_contra hne1
    have hge2 : 2 ≤ s5OpDF op := by clear * - hge1 hne1; omega
    have hmem : op ∈ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops.filter (fun op => decide (2 ≤ s5OpDF op)) := List.mem_filter.mpr ⟨hop, decide_eq_true hge2⟩
    have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := s5OpDF) hmem)
    dsimp only [s5ItemO] at hO0; clear * - hle hge2 hO0; omega
  have hcl_last : (∃ z ∈ c, z.deg = 2 ∧ z.ops = []) → ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
    rintro ⟨z, hz_in, hz2, hznil⟩
    rcases List.getElem_of_mem hz_in with ⟨i, hi, rfl⟩
    have hle_df : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF ≤ ((c)[i]'hi).dF := by
      by_cases he : i = M - 1; · subst he; exact le_rfl
      · have hlex := list_pairwise_getElem hclex (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
        dsimp only [s5LexItems] at hlex; clear * - hlex hz2 h2; omega
    have hdf0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF = 0 := by
      have : ((c)[i]'hi).dF = 0 := by simp [S5Item.dF, s5OpsDF, hznil]
      clear * - hle_df this; omega
    cases h : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops with
    | nil => rfl
    | cons a r =>
      have h1 := hop1 a (by rw [h]; simp)
      simp [S5Item.dF, s5OpsDF, h, h1] at hdf0
  exact ⟨hop1, hcl_last, fun hne z hz hz2 hzn => hne (hcl_last ⟨z, hz, hz2, hzn⟩)⟩


private lemma s5_dirty2_step_bm1_clean {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (_hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (_hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (_hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (_hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (_hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (_hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (_hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (_hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (_hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (_hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (_hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (_hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    (b[M - 1]'(s5h_ltm1_ge4 hbl hM4)).deg = xb + 1 →
    (b[M - 1]'(s5h_ltm1_ge4 hbl hM4)).ops = [] := fun hbm1 => by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_u1_eq_dF : ∀ it ∈ b, it.u1 = it.dF := fun it hit => by
    have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
    have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); clear * - h1 h2; omega
  have hUb_eq : s5ItemsU1 b = s5ItemsDF b := by
    dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left; exact hb_u1_eq_dF
  have hb_ge1 : ∀ it ∈ b, xb + 1 ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'hi).deg :=
      s5h_getElem_deg_le_of_le hbpw (by clear * - hi hbl; omega) _ _
    clear * - h1 hbm1; omega
  rcases s5_dirty2_c_le_xb1_clean_b (xb := xb + 1) b c hM4 (by clear * - hxb3; omega) hb1 hbl hcl hbpw hcpw
      hb_ge1 (fun it hit => ⟨hc2 it hit, hc_le it hit⟩) hc0 hs1 hs2 (by rw [hUb_eq]; exact hub_b) hover with
    ⟨i, _, hi_deg, hi_u1⟩
  have hi_df0 : (b[i.val]'(by clear * - i hbl; omega)).dF = 0 := by
    rw [← hb_u1_eq_dF _ (List.getElem_mem _)]; exact hi_u1
  have hle_df : (b[M - 1]'(by clear * - hM4 hbl; omega)).dF ≤ (b[i.val]'(by clear * - i hbl; omega)).dF := by
    by_cases he : i.val = M - 1
    · have heq : b[M - 1]'(by clear * - hM4 hbl; omega) = b[i.val]'(by clear * - i hbl; omega) := by congr 1; exact he.symm
      rw [heq]
    · have hlex := list_pairwise_getElem hblex (i := i.val) (j := M - 1) (by clear * - i he; omega) (by clear * - hM4 hbl; omega)
      dsimp only [s5LexItems] at hlex; clear * - hlex hi_deg hbm1; omega
  cases h : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops with
  | nil => rfl
  | cons a r =>
    have h1 := hb_op1 _ (List.getElem_mem _) a (by rw [h]; simp)
    have h2 : (b[M - 1]'(by clear * - hM4 hbl; omega)).dF = 0 := by clear * - hle_df hi_df0; omega
    simp [S5Item.dF, s5OpsDF, h, h1] at h2


private lemma s5_dirty2_step_modeA {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hA_le : ∀ it ∈ b, it.deg ≤ xb + 2)
    (hA_4 : 4 ≤ xb → 3 + sr + (c.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 c ≤ M + c₁)
    (hA_3dm : xb = 3 → 3 ≤ Dm → (∀ z ∈ c, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1))
    (hA_5d2 : xb = 3 → 3 + sr + 2 * (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    ∃ (bn cn : List S5Item) (srn Dm1 : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm1 ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, xb ≤ it.deg) ∧
      (4 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧
        (5 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF))) ∧
      (3 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) ∧
      (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ it.deg + 2) ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
        (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg → s5ItemO it ≤ Dm1)) ∧
      (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg → (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ xb + 1)) ∧
      (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
      (((∀ it ∈ bn, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + srn + (cn.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cn ≤ M - 1 + c₁) ∧
          (xb = 3 → 3 ≤ Dm1 → (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 → 3 + srn + 2 * (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M - 1 + c₁)) ∨
        (5 ≤ xb ∧ (∀ it ∈ bn, it.deg = xb → it.ops = [])) ∨
        (xb = 4 ∧ (∀ it ∈ bn, it.deg = 4 → it.ops = []) ∧
          ((srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length) ∨
            (s5ItemsU1 cn + 1 ≤ 2 * (M - 1) - srn ∧
              ((cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ 5 ∨ (∀ it ∈ bn, 5 ≤ it.deg) ∨
                (∀ z ∈ cn, z.deg = 3 → s5ItemO z = 0))))) ∨
        (xb = 3 ∧ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧ (∀ it ∈ bn, it.deg = 3 → it.ops = []) ∧
          srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length ∧
          (((∀ z ∈ cn, z.deg = 4 → s5ItemO z = 0) ∧
              srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
                (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
                4 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card) ∨
            (srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
              (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
              5 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card)))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hb3 : ∀ it ∈ b, 3 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - hb0_inv; omega
  have hb_u1_eq_dF : ∀ it ∈ b, it.u1 = it.dF := fun it hit => by
    have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
    have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); clear * - h1 h2; omega
  have hUb_eq : s5ItemsU1 b = s5ItemsDF b := by
    dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left; exact hb_u1_eq_dF
  have hbm1_lt_c0 := s5_dirty2_c0_gt_bm1 b c (by clear * - hM4; omega) hb1 hbl hcl hbpw hcpw hb2 hc2 hb0_3 hc0 hs1 hs2 hover
  have hsr_ge_xb : ∀ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 →
      (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := fun jb hjb_le => by
    have hmin_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 3 ≤ s5DcapAll b c := by
      have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
      have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
      have h1 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 3) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 3) ≤ s5DcapAll b c := by
        simp only [s5DcapAll, hhd_b, hhd_c]; exact Nat.le_add_right _ _
      have hbm := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have hjb_le0 := s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega)
      clear * - h1 hbm hjb_le0 hjb_le hbm1_lt_c0 hxb3; omega
    clear * - hmin_ge hover; omega
  have hrun_step := s5_dirty2_step_core b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hlast2_props := s5_dirty2_step_last2_props b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hbm1_clean_of_xb1 := s5_dirty2_step_bm1_clean b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  by_cases hk2z : (c.filter (fun z => decide (z.deg = 2))).length = 0
  · -- k2 = 0: xb = 4, c[0].deg = 6, clean 3 in c!
    have hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg := fun it hit => by
      have h2 := hc2 it hit; by_contra hlt3
      have heq2 : it.deg = 2 := by clear * - h2 hlt3; omega
      have hm : it ∈ c.filter (fun z => decide (z.deg = 2)) := List.mem_filter.mpr ⟨hit, decide_eq_true heq2⟩
      have hpos := List.length_pos_of_mem hm; clear * - hpos hk2z; omega
    have hxb4 : 4 ≤ xb := by
      by_contra hlt4; have h3 : xb = 3 := by clear * - hxb3 hlt4; omega
      exact s5_band_ge_xb_impossible b c (by clear * - hM4; omega) hxb3 hb1 hc1 hbl hcl hbpw hcpw
        (fun it hit => ⟨hb_ge it hit, hA_le it hit⟩)
        (fun it hit => ⟨by have := hc_ge3 it hit; clear * - this h3; omega, hc_le it hit⟩)
        hs1 hs2 hsrc hsrb hover
    rcases s5_dirty2_k2_zero_clean3 b c (by clear * - hM4; omega) hxb3 hb1 hc1 hbl hcl hbpw hcpw
        (fun it hit => ⟨hb_ge it hit, hA_le it hit⟩) (fun it hit => ⟨hc_ge3 it hit, hc_le it hit⟩)
        hs1 hs2 hsrc hsrb hover with ⟨hxb_eq4, hMc_le⟩
    have hcl3_ex : ∃ z3 ∈ c, z3.deg = 3 ∧ z3.ops = [] := by
      by_contra hno
      have hdirty3 : ∀ z ∈ c, z.deg = 3 → 0 < s5ItemO z ∨ 1 ≤ z.u1 := fun z hz h3 => by
        have hne : z.ops ≠ [] := fun hn => hno ⟨z, hz, h3, hn⟩
        have hsp := s5Item_dF_eq_u1_add_O z (fun op hop => (hc_ops z hz op hop).1)
        cases h : z.ops with
        | nil => exact absurd h hne
        | cons a r =>
          have h1 := (hc_ops z hz a (by rw [h]; simp)).1
          have hdf1 : 1 ≤ z.dF := by simp [S5Item.dF, s5OpsDF, h]; clear * - h1; omega
          clear * - hsp hdf1; omega
      have hn3_le : (c.filter (fun z => decide (z.deg = 3))).length ≤
          (c.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 c := by
        have haux : ∀ L : List S5Item, (∀ z ∈ L, z.deg = 3 → 0 < s5ItemO z ∨ 1 ≤ z.u1) →
            (L.filter (fun z => decide (z.deg = 3))).length ≤
            (L.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 L := by
          intro L hL; induction L with
          | nil => simp [s5ItemsU1]
          | cons x r ih =>
            have ihr := ih (fun z hz => hL z (by simp [hz]))
            simp only [List.filter_cons, s5ItemsU1, List.map_cons, List.sum_cons] at ihr ⊢
            by_cases h3 : x.deg = 3
            · rcases hL x (by simp) h3 with hO | hu
              · simp [h3, hO]; clear * - ihr; omega
              · by_cases hO : 0 < s5ItemO x
                · simp [h3, hO]; clear * - ihr; omega
                · dsimp only [S5Item.u1] at hu; simp [h3, hO]; clear * - hu ihr; omega
            · by_cases hO : 0 < s5ItemO x <;> (simp [h3, hO]; clear * - ihr; omega)
        exact haux c hdirty3
      have h4 := hA_4 hxb4; clear * - hMc_le hn3_le h4; omega
    rcases hcl3_ex with ⟨z3, hz3_in, hz3_deg, hz3_nil⟩
    have hc0_eq6 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6 :=
      (s5_dirty2_xb4_k2_zero_c6_n3 b c (by clear * - hM4; omega) hbl hcl hcpw
        (fun it hit => by rw [← hxb_eq4]; exact hb_ge it hit)
        (fun it hit => ⟨hc_ge3 it hit, by have := hc_le it hit; clear * - this hxb_eq4; omega⟩)
        hs1 hs2 hsrb hover).1
    rcases s5_exists_last_deg c hcl ⟨⟨0, by clear * - hM4; omega⟩, hc0_eq6⟩ with ⟨hc, hhc_deg, hhc_last⟩
    rcases List.getElem_of_mem hz3_in with ⟨jc_v, hjc_v, rfl⟩
    let jc : Fin M := ⟨jc_v, by clear * - hjc_v hcl; omega⟩
    have hjc_ne : jc ≠ hc := fun h => by have hdeg := congrArg (fun k : Fin M => ((c)[k.val]'(by clear * - k hcl; omega)).deg) h; dsimp only [jc] at hdeg; clear * - hdeg hz3_deg hhc_deg; omega
    -- Choose jb: prefer clean 4 in b, else clean 5 (exists by s5_dirty2_modeA_bj_clean!)
    have hjb_ex : ∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ 5 ∧
        (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 0 ∧
        (jb.val = 0 → ∀ it ∈ b, it.deg = 4 → 1 ≤ it.dF) := by
      by_cases hex4 : ∃ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = 4 ∧ (b[i.val]'(by clear * - i hbl; omega)).u1 = 0
      · rcases hex4 with ⟨i, hi4, hiu0⟩
        refine ⟨i, by clear * - hi4; omega, hiu0, fun hi0 => ?_⟩
        exfalso; have h04 : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4 := by simpa [hi0] using hi4
        have hB01 : 1 ≤ (b[0]'(by clear * - hM4 hbl; omega)).dF := (hb0_inv.2.resolve_left (by clear * - h04; omega)).2
        have h0u : (b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 := by simpa [hi0] using hiu0
        rw [hb_u1_eq_dF _ (List.getElem_mem _)] at h0u; clear * - hB01 h0u; omega
      · rcases s5_dirty2_modeA_bj_clean b c hM4 hxb3 hb1 hbl hcl hbpw hcpw
            (fun it hit => ⟨hb_ge it hit, hA_le it hit⟩) (fun it hit => ⟨hc2 it hit, hc_le it hit⟩)
            hc0 hs1 hs2 hsrb (by rw [hUb_eq]; exact hub_b) (fun h3 _ => hA_5d2 h3) hover with
          ⟨jb, hjb_le, hjb_u0⟩ | ⟨h3, _⟩
        · refine ⟨jb, by clear * - hjb_le hxb_eq4; omega, hjb_u0, fun _ it hit h4 => ?_⟩
          rcases List.getElem_of_mem hit with ⟨r, hr, rfl⟩
          by_contra h0; apply hex4; refine ⟨⟨r, by clear * - hr hbl; omega⟩, h4, ?_⟩
          dsimp only; rw [hb_u1_eq_dF _ (List.getElem_mem (l := b) (n := r) hr)]; clear * - h0; omega
        · exfalso; clear * - h3 hxb_eq4; omega
    rcases hjb_ex with ⟨jb, hjb_le5, hjb_u0, hjb_keep4⟩
    have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := by
      by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
      rcases this with h4 | ⟨_, h5, _, _⟩
      · clear * - hhc_deg h4; omega
      · clear * - hhc_deg h5; omega
    have hjb_ge4 : 4 ≤ (b[jb.val]'(by clear * - jb hbl; omega)).deg := by have := hb_ge (b[jb.val]'(by clear * - jb hbl; omega)) (List.getElem_mem _); clear * - this hxb_eq4; omega
    rcases hrun_step jb hc jc hjc_ne (by clear * - hjb_le5 hxb_eq4; omega) (by dsimp only [jc]; clear * - hz3_deg hjb_ge4; omega)
        (by dsimp only [jc]; clear * - hhc_deg hjb_le5 hz3_deg; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg]))
        (fun op hop => by simp [jc, hz3_nil] at hop) (Or.inr hz3_nil) (Or.inl hhc_O0)
        (by by_cases h4 : (b[jb.val]'(by clear * - jb hbl; omega)).deg = 4
            · right; exact ⟨hxb_eq4, by dsimp only [jc]; clear * - hhc_deg h4 hz3_deg; omega, hjb_u0, by simp [jc, S5Item.u1, s5ItemU1, hz3_nil], hhc_O0, hc_ge3⟩
            · left; dsimp only [jc]; clear * - hhc_deg hjb_ge4 hjb_le5 h4 hz3_deg; omega)
        (Or.inl hjb_u0) (fun h0 _ => Or.inr ⟨hxb_eq4, hjb_keep4 h0⟩) (fun h3 _ _ => by exfalso; clear * - h3 hxb_eq4; omega) with
      ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
       hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
       hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, hc0'_in⟩
    refine ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
      hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
      hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inl ⟨?_, ?_, fun h3 => by exfalso; clear * - h3 hxb_eq4; omega, fun h3 => by exfalso; clear * - h3 hxb_eq4; omega⟩⟩
    · intro it hit; have hm : it ∈ ((b[jb.val]'(by clear * - jb hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_ms] at hm; exact hA_le it (Multiset.mem_coe.mp hm)
    · intro _
      have hO_cnt : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (c.filter (fun z => decide (0 < s5ItemO z))).length + 1 := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (0 < s5ItemO z))).card) hcn_ms
        simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq] at h1
        split_ifs at h1 <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;> clear * - h1 <;> omega
      have hU1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
        have hc0u : s5ItemU1 ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg),
            S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[jc.val]'(by clear * - jc hcl; omega)).deg
              (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[jc.val]'(by clear * - jc hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ = s5ItemU1 ((c)[hc.val]'(by clear * - hc hcl; omega)) := by exact s5h_itemU1_pairC _ _ _ _ _ _
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hc0u] at h1
        dsimp only [s5ItemsU1]; clear * - h1; omega
      have h4 := hA_4 hxb4; have hsr_g := hsr_ge_xb jb (by clear * - hjb_le5 hxb_eq4; omega)
      clear * - hO_cnt hU1_le h4 hjb_ge4 hsr_g; omega
  · -- k2 >= 1: c[M - 1].deg = 2!
    have hc_last2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
      have hne : c.filter (fun z => decide (z.deg = 2)) ≠ [] := List.ne_nil_of_length_pos (by clear * - hk2z; omega)
      rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
      have hz2 : z.deg = 2 := by simpa using (List.mem_filter.mp hz).2
      rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
      have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
        exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
      have h2 := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
      clear * - h1 h2 hz2; omega
    rcases hlast2_props hc_last2 with ⟨hjc_op1, hjc_cl, hjc_dirty⟩
    let jc : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
    rcases s5_exists_last_deg c hcl ⟨⟨0, by clear * - hM4; omega⟩, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
    dsimp only at hhc_deg hhc_last
    have hjc_ne : jc ≠ hc := fun h => by
      have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        have := congrArg Fin.val h; dsimp only [jc] at this; simpa [← this] using hhc_deg
      clear * - h1 hc_last2 hc0; omega
    -- Split on c[0].deg <= xb + 1 vs c[0].deg = xb + 2!
    by_cases hc0_le1 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ xb + 1
    · -- c[0].deg = xb + 1 (since b[M-1].deg >= xb and b[M-1].deg < c[0].deg)!
      have hc0_eq1 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = xb + 1 := by
        have := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega)); clear * - this hbm1_lt_c0 hc0_le1; omega
      rcases s5_dirty2_c_le_xb1_clean_b b c hM4 hxb3 hb1 hbl hcl hbpw hcpw hb_ge
          (fun it hit => ⟨hc2 it hit, le_trans (by rcases List.getElem_of_mem hit with ⟨r, hr, rfl⟩; cases r with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hr) hc0_le1⟩)
          hc0 hs1 hs2 (by rw [hUb_eq]; exact hub_b) hover with ⟨jb, hjb1, hjb_deg, hjb_u0⟩
      have hO_ch : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 ∨
          (Dm ≤ 2 ∧ xb = 3 ∧ ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 4 ∧ (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 5 ∧
            (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 0 ∧ ((c)[jc.val]'(by clear * - jc hcl; omega)).u1 = 0) := by
        by_cases hxb4 : 4 ≤ xb
        · left; by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
          rcases this with h4 | ⟨_, _, _, hall3⟩
          · clear * - hhc_deg hc0_eq1 hxb4 h4; omega
          · have := hall3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hc_last2; omega
        · have hxb_eq3 : xb = 3 := by clear * - hxb3 hxb4; omega
          have hclean := s5_dirty2_xb3_c_le4_clean b c hM4 hb1 hc1 hbl hcl hbpw hcpw
            (fun it hit => ⟨by have := hb_ge it hit; clear * - this hxb_eq3; omega, by have := hA_le it hit; clear * - this hxb_eq3; omega⟩)
            (fun it hit => ⟨hc2 it hit, by rcases List.getElem_of_mem hit with ⟨r, hr, rfl⟩; have hle := s5h_getElem_deg_le_zero hcpw hr (by clear * - hM4 hcl; omega); clear * - hle hc0_eq1 hxb_eq3; omega⟩)
            hc0 hs1 hs2 hub_b (hA_5d2 hxb_eq3) hover
          have hdm2 : Dm ≤ 2 := by
            by_contra hgt2
            rcases hA_3dm hxb_eq3 (by clear * - hgt2; omega) with hall_d2 | hall_b1
            · rcases hclean.1 with ⟨z, hz, hz2, hzn⟩; exact hall_d2 z hz hz2 hzn
            · rcases hclean.2 with ⟨w, hw, hw5, hw0⟩
              have := hall_b1 w hw (by clear * - hw5; omega); rw [hb_u1_eq_dF w hw] at this; clear * - this hw0; omega
          have hjc_nil := hjc_cl hclean.1
          have hb05 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 5 := by have := hA_le _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb_eq3; omega
          exact Or.inr ⟨hdm2, hxb_eq3, by clear * - hc0_eq1 hxb_eq3; omega, hb05, hjb_u0, by simp [jc, S5Item.u1, s5ItemU1, hjc_nil]⟩
      have hno_c4_dm3 : xb = 3 → ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 4 → (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 5 →
          (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 0 ∧ ((c)[jc.val]'(by clear * - jc hcl; omega)).u1 = 0 := fun hxb_eq3 hc04 _ => by
        have hclean := s5_dirty2_xb3_c_le4_clean b c hM4 hb1 hc1 hbl hcl hbpw hcpw
          (fun it hit => ⟨by have := hb_ge it hit; clear * - this hxb_eq3; omega, by have := hA_le it hit; clear * - this hxb_eq3; omega⟩)
          (fun it hit => ⟨hc2 it hit, by rcases List.getElem_of_mem hit with ⟨r, hr, rfl⟩; have hle := s5h_getElem_deg_le_zero hcpw hr (by clear * - hM4 hcl; omega); clear * - hle hc04; omega⟩)
          hc0 hs1 hs2 hub_b (hA_5d2 hxb_eq3) hover
        exact ⟨hjb_u0, by simp [jc, S5Item.u1, s5ItemU1, hjc_cl hclean.1]⟩
      rcases hrun_step jb hc jc hjc_ne (by clear * - hjb_deg; omega) (by dsimp only [jc]; clear * - hc_last2 hjb_deg hxb3; omega)
          (by dsimp only [jc]; clear * - hhc_deg hc0_eq1 hjb_deg hxb3 hc_last2; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) hjc_op1 (Or.inl hc_last2)
          hO_ch (Or.inl (by dsimp only [jc]; clear * - hhc_deg hc0_eq1 hjb_deg hc_last2; omega))
          (Or.inl hjb_u0) (fun h0 => by exfalso; clear * - h0 hjb1; omega) hno_c4_dm3 with
        ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
         hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
         hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, hc0'_in⟩
      refine ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
        hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
        hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
      · intro it hit; have hm : it ∈ ((b[jb.val]'(by clear * - jb hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_ms] at hm; exact hA_le it (Multiset.mem_coe.mp hm)
      · intro hxb4
        have hO_cnt : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (c.filter (fun z => decide (0 < s5ItemO z))).length + 1 := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (0 < s5ItemO z))).card) hcn_ms
          simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq] at h1
          split_ifs at h1 <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;> clear * - h1 <;> omega
        have hU1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
          have hc0u : s5ItemU1 ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg),
              S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[jc.val]'(by clear * - jc hcl; omega)).deg
                (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[jc.val]'(by clear * - jc hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ = s5ItemU1 ((c)[hc.val]'(by clear * - hc hcl; omega)) := by exact s5h_itemU1_pairC _ _ _ _ _ _
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hc0u] at h1
          dsimp only [s5ItemsU1]; clear * - h1; omega
        have h4 := hA_4 hxb4; have hsr_g := hsr_ge_xb jb (by clear * - hjb_deg; omega)
        clear * - hO_cnt hU1_le h4 hjb_deg hxb4 hsr_g; omega
      · intro hxb_eq3 hDm1_3; exfalso
        have hb05 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 5 := by have := hA_le _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega)); clear * - this hxb_eq3; omega
        have h00 := hno_c4_dm3 hxb_eq3 (by clear * - hc0_eq1 hxb_eq3; omega) hb05
        have hdm2 : Dm ≤ 2 := by
          rcases hO_ch with _ | ⟨h2, _⟩
          · by_contra hgt2
            have hclean := s5_dirty2_xb3_c_le4_clean b c hM4 hb1 hc1 hbl hcl hbpw hcpw
              (fun it hit => ⟨by have := hb_ge it hit; clear * - this hxb_eq3; omega, by have := hA_le it hit; clear * - this hxb_eq3; omega⟩)
              (fun it hit => ⟨hc2 it hit, by rcases List.getElem_of_mem hit with ⟨r, hr, rfl⟩; have hle := s5h_getElem_deg_le_zero hcpw hr (by clear * - hM4 hcl; omega); clear * - hle hc0_eq1 hxb_eq3; omega⟩)
              hc0 hs1 hs2 hub_b (hA_5d2 hxb_eq3) hover
            rcases hA_3dm hxb_eq3 (by clear * - hgt2; omega) with hall_d2 | hall_b1
            · rcases hclean.1 with ⟨z, hz, hz2, hzn⟩; exact hall_d2 z hz hz2 hzn
            · rcases hclean.2 with ⟨w, hw, hw5, hw0⟩; have := hall_b1 w hw (by clear * - hw5; omega); rw [hb_u1_eq_dF w hw] at this; clear * - this hw0; omega
          · exact h2
        clear * - hDm1_3 hdm2 h00; omega
      · intro hxb_eq3
        have hd2_le : (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤
            (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).card) hcn_ms
          have hc0'_ne2 : ¬ (((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 2) := by
            dsimp only [jc]; clear * - hhc_deg hc0_eq1 hjb_deg hxb3 hc_last2; omega
          simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq, hc0'_ne2, false_and, ↓reduceIte] at h1
          split_ifs at h1 <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;> clear * - h1 <;> omega
        have h5 := hA_5d2 hxb_eq3
        have hjb3 := hb3 _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
        have hsr_g := hsr_ge_xb jb (by clear * - hjb_deg; omega)
        clear * - hd2_le h5 hjb3 hsr_g; omega
    · -- c[0].deg = xb + 2!
      have hc0_eq2 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = xb + 2 := by
        have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hc0_le1; omega
      have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := by
        by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
        rcases this with h4 | ⟨hxb4, h5, _, _⟩
        · clear * - hhc_deg hc0_eq2 hxb3 h4; omega
        · clear * - hhc_deg hc0_eq2 hxb4 h5; omega
      -- Mode A, c[0].deg = xb + 2, k2 >= 1: choose jb (prefer clean xb, else clean <= xb+1, else xb=3 u1=1)!
      have hjb_modeA : (∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 ∧
          (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 0 ∧
          (jb.val = 0 → 5 ≤ xb ∨ (xb = 4 ∧ ∀ it ∈ b, it.deg = 4 → 1 ≤ it.dF))) ∨
        (xb = 3 ∧ (∃ z ∈ c, z.deg = 2 ∧ z.ops = []) ∧ (∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1) ∧
          3 ≤ (b.filter (fun z => decide (z.deg ≤ 4))).length ∧
          ∃ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ 4 ∧
            (b[jb.val]'(by clear * - jb hbl; omega)).u1 = 1) := by
        by_cases hex_xb : ∃ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg = xb ∧ (b[i.val]'(by clear * - i hbl; omega)).u1 = 0
        · rcases hex_xb with ⟨i, hi_deg, hi_u0⟩
          left; refine ⟨i, by clear * - hi_deg; omega, hi_u0, fun hi0 => ?_⟩
          by_cases h5 : 5 ≤ xb
          · exact Or.inl h5
          · exfalso
            have h0_deg : (b[0]'(by clear * - hM4 hbl; omega)).deg = xb := by simpa [hi0] using hi_deg
            have h0_u0 : (b[0]'(by clear * - hM4 hbl; omega)).u1 = 0 := by simpa [hi0] using hi_u0
            rw [hb_u1_eq_dF _ (List.getElem_mem _)] at h0_u0
            rcases hb0_inv.2 with h5' | ⟨hxb4, h1⟩
            · clear * - h0_deg h5 h5'; omega
            · clear * - h0_u0 h1; omega
        · rcases s5_dirty2_modeA_bj_clean b c hM4 hxb3 hb1 hbl hcl hbpw hcpw
              (fun it hit => ⟨hb_ge it hit, hA_le it hit⟩) (fun it hit => ⟨hc2 it hit, hc_le it hit⟩)
              hc0 hs1 hs2 hsrb (by rw [hUb_eq]; exact hub_b) (fun h3 _ => hA_5d2 h3) hover with
            ⟨jb0, hjb0_le, hjb0_u0⟩ | h3case
          · left; refine ⟨jb0, hjb0_le, hjb0_u0, fun h0 => ?_⟩
            by_cases h5 : 5 ≤ xb; · exact Or.inl h5
            · by_cases h4 : xb = 4
              · right; refine ⟨h4, fun it hit hd4 => ?_⟩
                rcases List.getElem_of_mem hit with ⟨r, hr, rfl⟩
                by_contra hd0; apply hex_xb; refine ⟨⟨r, by clear * - hr hbl; omega⟩, by dsimp only; clear * - hd4 h4; omega, ?_⟩
                dsimp only; rw [hb_u1_eq_dF _ (List.getElem_mem (l := b) (n := r) hr)]; clear * - hd0; omega
              · exfalso; have hxb3' : xb = 3 := by clear * - hxb3 h5 h4; omega
                have hb05 : 5 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
                  rcases hb0_inv.2 with h | ⟨h', _⟩; { exact h }; { clear * - h' hxb3'; omega }
                have hb0_le4 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 4 := by simpa [h0, hxb3'] using hjb0_le
                clear * - hb05 hb0_le4; omega
          · exact Or.inr h3case
      -- Helper to preserve Mode A's 4 conditions after hrun_step
      have hModeA_post : ∀ (jb : Fin M) (bn cn : List S5Item) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
          (hbn_ms : ((b[jb.val]'(by clear * - jb hbl; omega)) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
          (hcn_ms : (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
            (⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg),
              S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[jc.val]'(by clear * - jc hcl; omega)).deg
                (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[jc.val]'(by clear * - jc hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
          (hjb_le : (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1)
          (hc0'_ge3 : 3 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg))
          (hdm3_post : xb = 3 → 3 ≤ max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1 + ((c)[jc.val]'(by clear * - jc hcl; omega)).u1) →
            (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)),
          (∀ it ∈ bn, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + (sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) +
            (cn.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cn ≤ M - 1 + c₁) ∧
          (xb = 3 → 3 ≤ max Dm (2 + (b[jb.val]'(by clear * - jb hbl; omega)).u1 + ((c)[jc.val]'(by clear * - jc hcl; omega)).u1) →
            (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 →
            3 + (sr - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2)) +
            2 * (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M - 1 + c₁) := by
        intro jb bn cn hbnl hcnl hbn_ms hcn_ms hjb_le hc0'_ge3 hdm3_post
        refine ⟨fun it hit => by
            have hm : it ∈ ((b[jb.val]'(by clear * - jb hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
            rw [hbn_ms] at hm; exact hA_le it (Multiset.mem_coe.mp hm),
          fun hxb4 => ?_, hdm3_post, fun hxb_eq3 => ?_⟩
        · have hO_cnt : (cn.filter (fun z => decide (0 < s5ItemO z))).length ≤ (c.filter (fun z => decide (0 < s5ItemO z))).length + 1 := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (0 < s5ItemO z))).card) hcn_ms
            simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq] at h1
            split_ifs at h1 <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;> clear * - h1 <;> omega
          have hU1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
            have hc0u : s5ItemU1 ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg),
                S5Op.pairC (b[jb.val]'(by clear * - jb hbl; omega)).deg ((c)[jc.val]'(by clear * - jc hcl; omega)).deg
                  (b[jb.val]'(by clear * - jb hbl; omega)).ops ((c)[jc.val]'(by clear * - jc hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ = s5ItemU1 ((c)[hc.val]'(by clear * - hc hcl; omega)) := by exact s5h_itemU1_pairC _ _ _ _ _ _
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hc0u] at h1
            dsimp only [s5ItemsU1]; clear * - h1; omega
          have h4 := hA_4 hxb4; have hjb_ge := hb_ge _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
          have hsr_g := hsr_ge_xb jb hjb_le; clear * - hO_cnt hU1_le h4 hjb_ge hxb4 hsr_g; omega
        · have hd2_le : (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤
              (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
            have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).card) hcn_ms
            have hc0'_ne2 : ¬ (((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb.val]'(by clear * - jb hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg) = 2) := by
              clear * - hc0'_ge3; omega
            simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq, hc0'_ne2, false_and, ↓reduceIte] at h1
            split_ifs at h1 <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1 <;> clear * - h1 <;> omega
          have h5 := hA_5d2 hxb_eq3
          have hjb3 := hb3 _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
          have hsr_g := hsr_ge_xb jb hjb_le; clear * - hd2_le h5 hjb3 hsr_g; omega
      rcases hjb_modeA with ⟨jb, hjb_le, hjb_u0, hjb_keep⟩ | ⟨hxb_eq3, hcl2_ex, hall_b1, hcnt3, ⟨jb, hjb_le4, hjb_u1⟩⟩
      · have hjb_ge := hb_ge _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
        rcases hrun_step jb hc jc hjc_ne hjb_le (by dsimp only [jc]; clear * - hc_last2 hjb_ge hxb3; omega)
            (by dsimp only [jc]; clear * - hhc_deg hc0_eq2 hjb_le hjb_ge hxb3 hc_last2; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) hjc_op1 (Or.inl hc_last2)
            (Or.inl hhc_O0) (Or.inl (by dsimp only [jc]; clear * - hhc_deg hc0_eq2 hjb_ge hc_last2; omega))
            (Or.inl hjb_u0) (fun h0 _ => hjb_keep h0) (fun h3 hc04 _ => by exfalso; clear * - hc0_eq2 h3 hc04; omega) with
          ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
           hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
           hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, hc0'_in⟩
        refine ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
          hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
          hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inl (hModeA_post jb bn cn hbnl hcnl hbn_ms hcn_ms hjb_le
            (by dsimp only [jc]; clear * - hhc_deg hc0_eq2 hjb_le hjb_ge hxb3 hc_last2; omega) fun hxb3' hDm1_3 => ?_)⟩
        by_cases hdm3 : 3 ≤ Dm
        · rcases hA_3dm hxb3' hdm3 with hall_d2 | hall_b1
          · left; intro z hz hz2
            have hm : z ∈ (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hz]
            rw [hcn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin
            · exfalso; dsimp only [jc] at hz2; clear * - hz2 hhc_deg hc0_eq2 hjb_le hjb_ge hxb3 hc_last2; omega
            · exact hall_d2 z (Multiset.mem_coe.mp hin) hz2
          · right; intro it hit h4
            have hm : it ∈ ((b[jb.val]'(by clear * - jb hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
            rw [hbn_ms] at hm; exact hall_b1 it (Multiset.mem_coe.mp hm) h4
        · left
          have hcj_u1_pos : 1 ≤ ((c)[jc.val]'(by clear * - jc hcl; omega)).u1 := by clear * - hDm1_3 hdm3 hjb_u0; omega
          have hcj_ne : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops ≠ [] := fun h => by simp [jc, S5Item.u1, s5ItemU1, h] at hcj_u1_pos
          intro z hz hz2
          have hm : z ∈ (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hz]
          rw [hcn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin
          · exfalso; dsimp only [jc] at hz2; clear * - hz2 hhc_deg hc0_eq2 hjb_le hjb_ge hxb3 hc_last2; omega
          · exact hjc_dirty hcj_ne z (Multiset.mem_coe.mp hin) hz2
      · -- xb = 3, clean 2 in c, jb has deg <= 4 and u1 = 1!
        have hjc_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hjc_cl hcl2_ex
        have hjc_u0 : ((c)[jc.val]'(by clear * - jc hcl; omega)).u1 = 0 := by simp [jc, S5Item.u1, s5ItemU1, hjc_nil]
        have hjb_ge := hb_ge _ (List.getElem_mem (l := b) (n := jb.val) (by clear * - jb hbl; omega))
        have hjb_ne0 : jb.val ≠ 0 := fun h0 => by
          have hb05 : 5 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by rcases hb0_inv.2 with h | ⟨h4, _⟩; { exact h }; { omega }
          have hb04 : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ 4 := by simpa [h0] using hjb_le4
          clear * - hb05 hb04; omega
        rcases hrun_step jb hc jc hjc_ne (by clear * - hjb_le4 hxb_eq3; omega) (by dsimp only [jc]; clear * - hc_last2 hjb_ge hxb_eq3; omega)
            (by dsimp only [jc]; clear * - hhc_deg hc0_eq2 hjb_le4 hc_last2 hxb_eq3; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) hjc_op1 (Or.inl hc_last2)
            (Or.inl hhc_O0) (Or.inl (by dsimp only [jc]; clear * - hhc_deg hc0_eq2 hjb_ge hc_last2 hxb_eq3; omega))
            (Or.inr ⟨hxb_eq3, hjb_u1, hjc_u0, hcnt3, hall_b1⟩) (fun h0 => absurd h0 hjb_ne0)
            (fun _ hc04 _ => by exfalso; clear * - hc0_eq2 hxb_eq3 hc04; omega) with
          ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
           hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
           hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, hc0'_in⟩
        exact ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
          hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
          hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inl (hModeA_post jb bn cn hbnl hcnl hbn_ms hcn_ms
            (by clear * - hjb_le4 hxb_eq3; omega) (by dsimp only [jc]; clear * - hhc_deg hc0_eq2 hjb_le4 hc_last2 hxb_eq3; omega)
            fun _ _ => Or.inr fun it hit h4 => by
              have hm : it ∈ ((b[jb.val]'(by clear * - jb hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
              rw [hbn_ms] at hm; exact hall_b1 it (Multiset.mem_coe.mp hm) h4)⟩


private lemma s5_dirty2_step_modeB1 {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hB1_5 : 5 ≤ xb) (hB1_cl : ∀ it ∈ b, it.deg = xb → it.ops = [])
    (hover : s5DcapAll b c < sr) :
    ∃ (bn cn : List S5Item) (srn Dm1 : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm1 ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, xb ≤ it.deg) ∧
      (4 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧
        (5 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF))) ∧
      (3 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) ∧
      (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ it.deg + 2) ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
        (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg → s5ItemO it ≤ Dm1)) ∧
      (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg → (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ xb + 1)) ∧
      (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
      (((∀ it ∈ bn, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + srn + (cn.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cn ≤ M - 1 + c₁) ∧
          (xb = 3 → 3 ≤ Dm1 → (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 → 3 + srn + 2 * (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M - 1 + c₁)) ∨
        (5 ≤ xb ∧ (∀ it ∈ bn, it.deg = xb → it.ops = [])) ∨
        (xb = 4 ∧ (∀ it ∈ bn, it.deg = 4 → it.ops = []) ∧
          ((srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length) ∨
            (s5ItemsU1 cn + 1 ≤ 2 * (M - 1) - srn ∧
              ((cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ 5 ∨ (∀ it ∈ bn, 5 ≤ it.deg) ∨
                (∀ z ∈ cn, z.deg = 3 → s5ItemO z = 0))))) ∨
        (xb = 3 ∧ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧ (∀ it ∈ bn, it.deg = 3 → it.ops = []) ∧
          srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length ∧
          (((∀ z ∈ cn, z.deg = 4 → s5ItemO z = 0) ∧
              srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
                (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
                4 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card) ∨
            (srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
              (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
              5 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card)))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hb3 : ∀ it ∈ b, 3 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - hb0_inv; omega
  have hb_u1_eq_dF : ∀ it ∈ b, it.u1 = it.dF := fun it hit => by
    have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
    have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); clear * - h1 h2; omega
  have hUb_eq : s5ItemsU1 b = s5ItemsDF b := by
    dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left; exact hb_u1_eq_dF
  have hbm1_lt_c0 := s5_dirty2_c0_gt_bm1 b c (by clear * - hM4; omega) hb1 hbl hcl hbpw hcpw hb2 hc2 hb0_3 hc0 hs1 hs2 hover
  have hsr_ge_xb : ∀ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 →
      (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := fun jb hjb_le => by
    have hmin_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 3 ≤ s5DcapAll b c := by
      have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
      have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
      have h1 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 3) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 3) ≤ s5DcapAll b c := by
        simp only [s5DcapAll, hhd_b, hhd_c]; exact Nat.le_add_right _ _
      have hbm := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have hjb_le0 := s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega)
      clear * - h1 hbm hjb_le0 hjb_le hbm1_lt_c0 hxb3; omega
    clear * - hmin_ge hover; omega
  have hrun_step := s5_dirty2_step_core b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hlast2_props := s5_dirty2_step_last2_props b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hbm1_clean_of_xb1 := s5_dirty2_step_bm1_clean b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hk2_pos : 1 ≤ (c.filter (fun z => decide (z.deg = 2))).length := by
    by_contra h0
    have hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg := fun it hit => by
      have h2 := hc2 it hit; by_contra hlt3
      have hm : it ∈ c.filter (fun z => decide (z.deg = 2)) := List.mem_filter.mpr ⟨hit, decide_eq_true (by clear * - h2 hlt3; omega : it.deg = 2)⟩
      have := List.length_pos_of_mem hm; clear * - this h0; omega
    exact s5_dirty2_xb_ge5_k2_pos b c (by clear * - hM4; omega) hB1_5 hbl hcl hb_ge
      (fun it hit => ⟨hc_ge3 it hit, hc_le it hit⟩) hs1 hs2 hsrb hover
  have hc_last2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
    have hne : c.filter (fun z => decide (z.deg = 2)) ≠ [] := List.ne_nil_of_length_pos (by clear * - hk2_pos; omega)
    rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
    rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
    have hz2 : ((c)[i]'hi).deg = 2 := by simpa using (List.mem_filter.mp hz).2
    have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
      exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
    have h2 := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
    clear * - h1 h2 hz2; omega
  let jb : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
  let jc : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
  have hjb_le1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ xb + 1 := by
    have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hbm1_lt_c0; omega
  have hjb_nil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := by
    have hge := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
    by_cases heq : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb
    · exact hB1_cl _ (List.getElem_mem _) heq
    · exact hbm1_clean_of_xb1 (by clear * - hge hjb_le1 heq; omega)
  rcases s5_exists_last_deg c hcl ⟨⟨0, by clear * - hM4; omega⟩, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
  dsimp only at hhc_deg hhc_last
  have hjc_ne : jc ≠ hc := fun h => by
    have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
      have := congrArg Fin.val h; dsimp only [jc] at this; simpa [← this] using hhc_deg
    clear * - h1 hc_last2 hc0; omega
  have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := by
    by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
    have hbm_ge := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
    rcases this with h4 | ⟨hxb4, _, _, _⟩
    · clear * - hhc_deg hbm1_lt_c0 hbm_ge hB1_5 h4; omega
    · clear * - hB1_5 hxb4; omega
  have hbm_ge := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
  rcases hrun_step jb hc jc hjc_ne hjb_le1 (by dsimp only [jb, jc]; clear * - hc_last2 hbm_ge hB1_5; omega)
      (by dsimp only [jb, jc]; clear * - hhc_deg hbm1_lt_c0 hbm_ge hB1_5 hc_last2; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) (hlast2_props hc_last2).1 (Or.inl hc_last2)
      (Or.inl hhc_O0) (Or.inl (by dsimp only [jb, jc]; have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - hhc_deg this hbm_ge hc_last2; omega))
      (Or.inl (by simp [jb, S5Item.u1, s5ItemU1, hjb_nil])) (fun _ _ => Or.inl hB1_5) (fun h3 _ _ => by exfalso; clear * - h3 hB1_5; omega) with
    ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
     hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
     hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, _, _⟩
  exact ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
    hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
    hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inr (Or.inl ⟨hB1_5, fun it hit hdeg => by
      have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
      rw [hbn_ms] at hm; exact hB1_cl it (Multiset.mem_coe.mp hm) hdeg⟩)⟩


private lemma s5_dirty2_step_modeB2 {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hB2_4 : xb = 4) (hB2_cl : ∀ it ∈ b, it.deg = 4 → it.ops = [])
    (hB2_br : (sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length) ∨
      (s5ItemsU1 c + 1 ≤ 2 * M - sr ∧
        (((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ 5 ∨ (∀ it ∈ b, 5 ≤ it.deg) ∨
          (∀ z ∈ c, z.deg = 3 → s5ItemO z = 0))))
    (hover : s5DcapAll b c < sr) :
    ∃ (bn cn : List S5Item) (srn Dm1 : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm1 ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, xb ≤ it.deg) ∧
      (4 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧
        (5 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF))) ∧
      (3 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) ∧
      (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ it.deg + 2) ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
        (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg → s5ItemO it ≤ Dm1)) ∧
      (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg → (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ xb + 1)) ∧
      (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
      (((∀ it ∈ bn, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + srn + (cn.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cn ≤ M - 1 + c₁) ∧
          (xb = 3 → 3 ≤ Dm1 → (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 → 3 + srn + 2 * (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M - 1 + c₁)) ∨
        (5 ≤ xb ∧ (∀ it ∈ bn, it.deg = xb → it.ops = [])) ∨
        (xb = 4 ∧ (∀ it ∈ bn, it.deg = 4 → it.ops = []) ∧
          ((srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length) ∨
            (s5ItemsU1 cn + 1 ≤ 2 * (M - 1) - srn ∧
              ((cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ 5 ∨ (∀ it ∈ bn, 5 ≤ it.deg) ∨
                (∀ z ∈ cn, z.deg = 3 → s5ItemO z = 0))))) ∨
        (xb = 3 ∧ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧ (∀ it ∈ bn, it.deg = 3 → it.ops = []) ∧
          srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length ∧
          (((∀ z ∈ cn, z.deg = 4 → s5ItemO z = 0) ∧
              srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
                (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
                4 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card) ∨
            (srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
              (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
              5 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card)))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hb3 : ∀ it ∈ b, 3 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - hb0_inv; omega
  have hb_u1_eq_dF : ∀ it ∈ b, it.u1 = it.dF := fun it hit => by
    have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
    have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); clear * - h1 h2; omega
  have hUb_eq : s5ItemsU1 b = s5ItemsDF b := by
    dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left; exact hb_u1_eq_dF
  have hbm1_lt_c0 := s5_dirty2_c0_gt_bm1 b c (by clear * - hM4; omega) hb1 hbl hcl hbpw hcpw hb2 hc2 hb0_3 hc0 hs1 hs2 hover
  have hsr_ge_xb : ∀ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 →
      (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := fun jb hjb_le => by
    have hmin_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 3 ≤ s5DcapAll b c := by
      have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
      have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
      have h1 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 3) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 3) ≤ s5DcapAll b c := by
        simp only [s5DcapAll, hhd_b, hhd_c]; exact Nat.le_add_right _ _
      have hbm := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have hjb_le0 := s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega)
      clear * - h1 hbm hjb_le0 hjb_le hbm1_lt_c0 hxb3; omega
    clear * - hmin_ge hover; omega
  have hrun_step := s5_dirty2_step_core b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hlast2_props := s5_dirty2_step_last2_props b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hbm1_clean_of_xb1 := s5_dirty2_step_bm1_clean b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  let jb : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
  have hjb_le5 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ 5 := by
    have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hbm1_lt_c0 hB2_4; omega
  have hjb_ge4 : 4 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := by
    have := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega)); clear * - this hB2_4; omega
  have hjb_nil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := by
    by_cases heq4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 4
    · exact hB2_cl _ (List.getElem_mem _) heq4
    · exact hbm1_clean_of_xb1 (by clear * - hjb_ge4 hjb_le5 heq4 hB2_4; omega)
  rcases hB2_br with hdef_k2 | ⟨h2M_u1, hB2_disj⟩
  · -- Branch 1: sr - s5DcapAll <= k2! So k2 >= 1!
    have hk2_pos : 1 ≤ (c.filter (fun z => decide (z.deg = 2))).length := by clear * - hdef_k2 hover; omega
    have hc_last2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
      have hne : c.filter (fun z => decide (z.deg = 2)) ≠ [] := List.ne_nil_of_length_pos (by clear * - hk2_pos; omega)
      rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
      rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
      have hz2 : ((c)[i]'hi).deg = 2 := by simpa using (List.mem_filter.mp hz).2
      have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
        exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
      have h2 := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
      clear * - h1 h2 hz2; omega
    let jc : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
    -- Pick hc: last c[0].deg if b[hc].deg < c[hc].deg, else last 5 (guaranteed to have b[hc] = 4 < 5)!
    have hhc_ex : ∃ hc : Fin M, 5 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ∧
        (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ∧
        (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ∧
        ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = ((c)[hc.val]'(by clear * - hc hcl; omega)).deg → j ≤ hc.val := by
      rcases s5_exists_last_deg c hcl ⟨⟨0, by clear * - hM4; omega⟩, rfl⟩ with ⟨hc0i, hhc0_deg, hhc0_last⟩
      dsimp only at hhc0_deg hhc0_last
      by_cases hlt0 : (b[hc0i.val]'(by clear * - hc0i hbl; omega)).deg < ((c)[hc0i.val]'(by clear * - hc0i hcl; omega)).deg
      · exact ⟨hc0i, by clear * - hhc0_deg hbm1_lt_c0 hjb_ge4; omega, hlt0, by clear * - hhc0_deg hbm1_lt_c0; omega, fun j hj h => hhc0_last j hj (by rw [h, hhc0_deg])⟩
      · -- b[hc0i] >= c[hc0i] = c[0]! Since s5DcapAll < sr, ∃ p with b[p] < c[p], so p > hc0i -> c[p] = 5, b[p] = 4!
        have hex_p : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg := by
          by_contra hno
          have hzero : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) = 0 :=
            Finset.sum_eq_zero fun i _ => by by_contra hp; exact hno ⟨i, by clear * - hp; omega⟩
          have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0_3 hc0
          clear * - hpos hzero hs1 hs2 hover hb1 hM4; omega
        rcases hex_p with ⟨p, hp_lt⟩
        have hp_gt : hc0i.val < p.val := by
          by_contra hle
          have hbp : (b[hc0i.val]'(by clear * - hc0i hbl; omega)).deg ≤ (b[p.val]'(by clear * - p hbl; omega)).deg := by
            exact s5h_getElem_deg_le_of_le hbpw (by clear * - hle ; omega) _ _
          have hcp : ((c)[p.val]'(by clear * - p hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg :=
            s5h_getElem_deg_le_zero hcpw (by clear * - p hcl; omega) (by clear * - hM4 hcl; omega)
          clear * - hbp hcp hlt0 hhc0_deg hp_lt; omega
        have hcp5 : ((c)[p.val]'(by clear * - p hcl; omega)).deg = 5 := by
          have hne : ((c)[p.val]'(by clear * - p hcl; omega)).deg ≠ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := fun heq => by
            have := hhc0_last p.val p.isLt heq; clear * - this hp_gt; omega
          have hle6 := hc_le _ (List.getElem_mem (l := c) (n := p.val) (by clear * - p hcl; omega))
          have hbp4 := hb_ge _ (List.getElem_mem (l := b) (n := p.val) (by clear * - p hbl; omega))
          have hc0_le6 := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega))
          have hcp_le : ((c)[p.val]'(by clear * - p hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg :=
            s5h_getElem_deg_le_zero hcpw (by clear * - p hcl; omega) (by clear * - hM4 hcl; omega)
          clear * - hne hle6 hbp4 hc0_le6 hcp_le hp_lt hB2_4; omega
        have hbp4 : (b[p.val]'(by clear * - p hbl; omega)).deg = 4 := by
          have h1 := hb_ge _ (List.getElem_mem (l := b) (n := p.val) (by clear * - p hbl; omega)); clear * - h1 hp_lt hcp5 hB2_4; omega
        have hbm4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 4 := by
          have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[p.val]'(by clear * - p hbl; omega)).deg := by
            exact s5h_getElem_deg_le_of_le hbpw (by clear * - p ; omega) _ _
          clear * - h1 hbp4 hjb_ge4; omega
        rcases s5_exists_last_deg c hcl ⟨p, hcp5⟩ with ⟨hc5, hhc5_deg, hhc5_last⟩
        have hp_le_hc5 : p.val ≤ hc5.val := hhc5_last p.val p.isLt hcp5
        have hbhc5 : (b[hc5.val]'(by clear * - hc5 hbl; omega)).deg ≤ 4 :=
          le_trans (s5h_getElem_deg_le_of_le hbpw hp_le_hc5 _ _) (le_of_eq hbp4)
        exact ⟨hc5, by clear * - hhc5_deg; omega, by clear * - hbhc5 hhc5_deg; omega, by clear * - hbm4 hhc5_deg; omega, fun j hj h => hhc5_last j hj (by rw [h, hhc5_deg])⟩
    rcases hhc_ex with ⟨hc, hhc_ge5, hhc_lt, hbm_lt_hc, hhc_last⟩
    have hjc_ne : jc ≠ hc := fun h => by have hdeg := congrArg (fun k : Fin M => ((c)[k.val]'(by clear * - k hcl; omega)).deg) h; dsimp only [jc] at hdeg; clear * - hdeg hhc_ge5 hc_last2; omega
    have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := by
      by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
      rcases this with h4 | ⟨_, _, _, hall3⟩
      · clear * - hhc_ge5 h4; omega
      · have := hall3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hc_last2; omega
    rcases hrun_step jb hc jc hjc_ne (by dsimp only [jb]; clear * - hjb_le5 hB2_4; omega) (by dsimp only [jb, jc]; clear * - hc_last2 hjb_ge4; omega)
        (by dsimp only [jb, jc]; clear * - hbm_lt_hc hjb_ge4 hc_last2; omega) hhc_last (hlast2_props hc_last2).1 (Or.inl hc_last2)
        (Or.inl hhc_O0) (Or.inl (by dsimp only [jb, jc]; have := hc_le _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega)); clear * - this hjb_ge4 hc_last2 hB2_4; omega))
        (Or.inl (by simp [jb, S5Item.u1, s5ItemU1, hjb_nil])) (fun h0 => by exfalso; dsimp only [jb] at h0; clear * - h0 hM4; omega)
        (fun h3 _ _ => by exfalso; clear * - h3 hB2_4; omega) with
      ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
       hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
       hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, _⟩
    have hdrop := s5_dirty2_dcap_deficit_drop b c bn cn hM4 hxb3 hbl hcl hbnl hcnl hbpw hcpw
      (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
      (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
      hb_ge hc2 hbn_ge (fun it hit => (hcn_all it hit).1) (by clear * - hbn0_inv; omega) hcn0_3
      hc.isLt hhc_lt hhc_last hbn_ms (by simpa [jb, jc, hc_last2] using hcn_ms) hc_last2
      (by clear * - hbm_lt_hc hjb_ge4; omega) hs1 hs2 hs1n hs2n hover
    have hk2_cn : (cn.filter (fun z => decide (z.deg = 2))).length + 1 = (c.filter (fun z => decide (z.deg = 2))).length := by
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2))).card) hcn_ms
      have hch_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≠ 2 := by clear * - hhc_ge5; omega
      have hch'_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2) ≠ 2 := by clear * - hbm_lt_hc hjb_ge4; omega
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
        jc, jb, hc_last2, hch_ne2, hch'_ne2, ↓reduceIte,
        Multiset.card_add, Multiset.card_singleton, zero_add] at h1
      clear * - h1; omega
    exact ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
      hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
      hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inr (Or.inr (Or.inl ⟨hB2_4, fun it hit h4 => by
        have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_ms] at hm; exact hB2_cl it (Multiset.mem_coe.mp hm) h4,
        Or.inl (by dsimp only [jb]; clear * - hdrop hdef_k2 hk2_cn hover; omega)⟩))⟩
  · -- Branch 2: xb = 4, U1(c) + 1 <= 2M - sr, (c[0] <= 5 ∨ all b >= 5 ∨ all c=3 have O = 0)!
    by_cases hk2z : (c.filter (fun z => decide (z.deg = 2))).length = 0
    · -- k2 = 0: c[0] = 6, b[M-1] = 4, all c=3 have O = 0, and n3(c) >= 2M - sr > U1(c) -> clean 3 exists!
      have hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg := fun it hit => by
        have h2 := hc2 it hit; by_contra hlt3
        have hm : it ∈ c.filter (fun z => decide (z.deg = 2)) := List.mem_filter.mpr ⟨hit, decide_eq_true (by clear * - h2 hlt3; omega : it.deg = 2)⟩
        have := List.length_pos_of_mem hm; clear * - this hk2z; omega
      have hnot_b5 : ¬ (∀ it ∈ b, 5 ≤ it.deg) := fun hall5 =>
        s5_dirty2_xb_ge5_k2_pos (xb := 5) b c (by clear * - hM4; omega) le_rfl hbl hcl hall5
          (fun it hit => ⟨hc_ge3 it hit, by have := hc_le it hit; clear * - this hB2_4; omega⟩) hs1 hs2 hsrb hover
      rcases s5_dirty2_xb4_k2_zero_c6_n3 b c (by clear * - hM4; omega) hbl hcl hcpw
          (fun it hit => by rw [← hB2_4]; exact hb_ge it hit)
          (fun it hit => ⟨hc_ge3 it hit, by have := hc_le it hit; clear * - this hB2_4; omega⟩)
          hs1 hs2 hsrb hover with ⟨hc0_eq6, h2M_n3⟩
      have hc3_O0 : ∀ z ∈ c, z.deg = 3 → s5ItemO z = 0 := by
        rcases hB2_disj with h5 | hall5 | h3O
        · exfalso; clear * - h5 hc0_eq6; omega
        · exfalso; exact hnot_b5 hall5
        · exact h3O
      have hbm4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 4 := by
        by_contra hne4
        have h5 : 5 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := by clear * - hjb_ge4 hne4; omega
        apply hnot_b5; intro it hit; rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'hi).deg := by
          exact s5h_getElem_deg_le_of_le hbpw (by clear * - hi hbl; omega) _ _
        clear * - h1 h5; omega
      have hcl3_ex : ∃ z ∈ c, z.deg = 3 ∧ z.ops = [] := by
        by_contra hno
        have hdirty3 : ∀ z ∈ c, z.deg = 3 → 1 ≤ z.u1 := fun z hz h3 => by
          have hne : z.ops ≠ [] := fun hn => hno ⟨z, hz, h3, hn⟩
          have hO0 := hc3_O0 z hz h3
          have hsp := s5Item_dF_eq_u1_add_O z (fun op hop => (hc_ops z hz op hop).1)
          cases h : z.ops with
          | nil => exact absurd h hne
          | cons a r =>
            have h1 := (hc_ops z hz a (by rw [h]; simp)).1
            have hdf1 : 1 ≤ z.dF := by simp [S5Item.dF, s5OpsDF, h]; clear * - h1; omega
            clear * - hsp hO0 hdf1; omega
        have hn3_le : (c.filter (fun z => decide (z.deg = 3))).length ≤ s5ItemsU1 c := by
          have haux : ∀ L : List S5Item, (∀ z ∈ L, z.deg = 3 → 1 ≤ z.u1) → (L.filter (fun z => decide (z.deg = 3))).length ≤ s5ItemsU1 L := by
            intro L hL; induction L with | nil => simp [s5ItemsU1] | cons x r ih =>
              have ihr := ih (fun z hz => hL z (by simp [hz]))
              simp only [List.filter_cons, s5ItemsU1, List.map_cons, List.sum_cons] at ihr ⊢
              by_cases h3 : x.deg = 3
              · have hx := hL x (by simp) h3; dsimp only [S5Item.u1] at hx; simp [h3]; clear * - hx ihr; omega
              · simp [h3]; clear * - ihr; omega
          exact haux c hdirty3
        clear * - h2M_n3 hover h2M_u1 hn3_le; omega
      rcases hcl3_ex with ⟨z3, hz3_in, hz3_deg, hz3_nil⟩
      rcases List.getElem_of_mem hz3_in with ⟨jc_v, hjc_v, rfl⟩
      let jc : Fin M := ⟨jc_v, by clear * - hjc_v hcl; omega⟩
      rcases s5_exists_last_deg c hcl ⟨⟨0, by clear * - hM4; omega⟩, hc0_eq6⟩ with ⟨hc, hhc_deg, hhc_last⟩
      have hjc_ne : jc ≠ hc := fun h => by have hdeg := congrArg (fun k : Fin M => ((c)[k.val]'(by clear * - k hcl; omega)).deg) h; dsimp only [jc] at hdeg; clear * - hdeg hz3_deg hhc_deg; omega
      have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := by
        by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
        rcases this with h4 | ⟨_, h5, _, _⟩
        · clear * - hhc_deg h4; omega
        · clear * - hhc_deg h5; omega
      rcases hrun_step jb hc jc hjc_ne (by dsimp only [jb]; clear * - hbm4 hB2_4; omega) (by dsimp only [jb, jc]; clear * - hbm4 hz3_deg; omega)
          (by dsimp only [jb, jc]; clear * - hhc_deg hbm4 hz3_deg; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg]))
          (fun op hop => by simp [jc, hz3_nil] at hop) (Or.inr hz3_nil) (Or.inl hhc_O0)
          (Or.inr ⟨hB2_4, by dsimp only [jb, jc]; clear * - hhc_deg hbm4 hz3_deg; omega,
            by simp [jb, S5Item.u1, s5ItemU1, hjb_nil], by simp [jc, S5Item.u1, s5ItemU1, hz3_nil], hhc_O0, hc_ge3⟩)
          (Or.inl (by simp [jb, S5Item.u1, s5ItemU1, hjb_nil])) (fun h0 => by exfalso; dsimp only [jb] at h0; clear * - h0 hM4; omega)
          (fun h3 _ _ => by exfalso; clear * - h3 hB2_4; omega) with
        ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
         hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
         hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, _⟩
      refine ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
        hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
        hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inr (Or.inr (Or.inl ⟨hB2_4, fun it hit h4 => by
          have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_ms] at hm; exact hB2_cl it (Multiset.mem_coe.mp hm) h4,
          Or.inr ⟨?_, Or.inr (Or.inr ?_)⟩⟩))⟩
      · have hU1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
          dsimp only [jb] at h1
          have hc0u : s5ItemU1 ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg),
              S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ((c)[jc.val]'(by clear * - jc hcl; omega)).deg
                (b[M - 1]'(by clear * - hM4 hbl; omega)).ops ((c)[jc.val]'(by clear * - jc hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ = s5ItemU1 ((c)[hc.val]'(by clear * - hc hcl; omega)) := by exact s5h_itemU1_pairC _ _ _ _ _ _
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hc0u] at h1
          dsimp only [s5ItemsU1]; clear * - h1; omega
        have hsr_g := hsr_ge_xb jb (by dsimp only [jb]; clear * - hbm4 hB2_4; omega)
        dsimp only [jb] at hsr_g ⊢; clear * - h2M_u1 hU1_le hbm4 hsr_g hM4; omega
      · intro z hz hz3
        have hm : z ∈ (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hz]
        rw [hcn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin
        · exfalso; dsimp only [jb, jc] at hz3; clear * - hz3 hhc_deg hbm4 hz3_deg; omega
        · exact hc3_O0 z (Multiset.mem_coe.mp hin) hz3
    · -- k2 >= 1 in Branch 2! Hit last c[0].deg with b[M-1] and c[M-1] (= 2)!
      have hc_last2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
        have hne : c.filter (fun z => decide (z.deg = 2)) ≠ [] := List.ne_nil_of_length_pos (by clear * - hk2z; omega)
        rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
        rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
        have hz2 : ((c)[i]'hi).deg = 2 := by simpa using (List.mem_filter.mp hz).2
        have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
          exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
        have h2 := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
        clear * - h1 h2 hz2; omega
      let jc : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
      rcases s5_exists_last_deg c hcl ⟨⟨0, by clear * - hM4; omega⟩, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
      dsimp only at hhc_deg hhc_last
      have hjc_ne : jc ≠ hc := fun h => by
        have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
          have := congrArg Fin.val h; dsimp only [jc] at this; simpa [← this] using hhc_deg
        clear * - h1 hc_last2 hc0; omega
      have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := by
        by_contra hp; have := (hc_O ((c)[hc.val]'(by clear * - hc hcl; omega)) (List.getElem_mem _) (by clear * - hp; omega)).2.1
        rcases this with h4 | ⟨_, _, _, hall3⟩
        · clear * - hhc_deg hbm1_lt_c0 hjb_ge4 h4; omega
        · have := hall3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hc_last2; omega
      rcases hrun_step jb hc jc hjc_ne (by dsimp only [jb]; clear * - hjb_le5 hB2_4; omega) (by dsimp only [jb, jc]; clear * - hc_last2 hjb_ge4; omega)
          (by dsimp only [jb, jc]; clear * - hhc_deg hbm1_lt_c0 hjb_ge4 hc_last2; omega) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) (hlast2_props hc_last2).1 (Or.inl hc_last2)
          (Or.inl hhc_O0) (Or.inl (by dsimp only [jb, jc]; have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - hhc_deg this hjb_ge4 hc_last2 hB2_4; omega))
          (Or.inl (by simp [jb, S5Item.u1, s5ItemU1, hjb_nil])) (fun h0 => by exfalso; dsimp only [jb] at h0; clear * - h0 hM4; omega)
          (fun h3 _ _ => by exfalso; clear * - h3 hB2_4; omega) with
        ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
         hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
         hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, _⟩
      refine ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
        hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
        hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inr (Or.inr (Or.inl ⟨hB2_4, fun it hit h4 => by
          have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_ms] at hm; exact hB2_cl it (Multiset.mem_coe.mp hm) h4,
          Or.inr ⟨?_, ?_⟩⟩))⟩
      · have hU1_le : s5ItemsU1 cn ≤ s5ItemsU1 c := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.map s5ItemU1).sum) hcn_ms
          dsimp only [jb] at h1
          have hc0u : s5ItemU1 ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - ((c)[jc.val]'(by clear * - jc hcl; omega)).deg),
              S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ((c)[jc.val]'(by clear * - jc hcl; omega)).deg
                (b[M - 1]'(by clear * - hM4 hbl; omega)).ops ((c)[jc.val]'(by clear * - jc hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ = s5ItemU1 ((c)[hc.val]'(by clear * - hc hcl; omega)) := by exact s5h_itemU1_pairC _ _ _ _ _ _
          simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, hc0u] at h1
          dsimp only [s5ItemsU1]; clear * - h1; omega
        have hsr_g := hsr_ge_xb jb (by dsimp only [jb]; clear * - hjb_le5 hB2_4; omega)
        dsimp only [jb] at hsr_g ⊢; clear * - h2M_u1 hU1_le hjb_ge4 hsr_g hM4; omega
      · by_cases hc05 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 5
        · left
          have hcn0_le : (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            have hm : cn[0]'(by clear * - hM4 hcnl; omega) ∈ (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp
            rw [hcn_ms] at hm; rcases Multiset.mem_cons.mp hm with h | hin
            · rw [h]; dsimp only; clear * - hhc_deg; omega
            · rcases List.getElem_of_mem (Multiset.mem_coe.mp hin) with ⟨r, hr, heq⟩
              rw [← heq]; exact s5h_getElem_deg_le_zero hcpw hr (by clear * - hM4 hcl; omega)
          clear * - hcn0_le hc05; omega
        · by_cases hb5 : 5 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg
          · right; left; intro it hit
            have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
            rw [hbn_ms] at hm; rcases List.getElem_of_mem (Multiset.mem_coe.mp hm) with ⟨r, hr, rfl⟩
            have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[r]'hr).deg := by
              exact s5h_getElem_deg_le_of_le hbpw (by clear * - hr hbl; omega) _ _
            clear * - h1 hb5; omega
          · right; right
            have hbm4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 4 := by clear * - hjb_ge4 hb5; omega
            have hc0_eq6 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 6 := by
              have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hc05 hB2_4; omega
            have hc3_O0 : ∀ z ∈ c, z.deg = 3 → s5ItemO z = 0 := by
              rcases hB2_disj with h5 | hall5 | h3O
              · exfalso; exact hc05 h5
              · exfalso; have := hall5 _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega)); clear * - this hb5; omega
              · exact h3O
            intro z hz hz3
            have hm : z ∈ (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hz]
            rw [hcn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin
            · exfalso; dsimp only [jb, jc] at hz3; clear * - hz3 hhc_deg hc0_eq6 hbm4 hc_last2; omega
            · exact hc3_O0 z (Multiset.mem_coe.mp hin) hz3


private lemma s5_dirty2_step_modeB3 {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hB3_3 : xb = 3) (hB3_6 : 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg)
    (hB3_cl : ∀ it ∈ b, it.deg = 3 → it.ops = [])
    (hB3_k2 : sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length)
    (hB3_ph : ((∀ z ∈ c, z.deg = 4 → s5ItemO z = 0) ∧
        sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M =>
          (b[p.val]'(s5h_lt_eq hbl p.isLt)).deg < ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg ∧
          4 ≤ ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg)).card) ∨
      (sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M =>
        (b[p.val]'(s5h_lt_eq hbl p.isLt)).deg < ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg ∧
        5 ≤ ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg)).card))
    (hover : s5DcapAll b c < sr) :
    ∃ (bn cn : List S5Item) (srn Dm1 : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm1 ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, xb ≤ it.deg) ∧
      (4 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧
        (5 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF))) ∧
      (3 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) ∧
      (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ it.deg + 2) ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
        (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg → s5ItemO it ≤ Dm1)) ∧
      (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg → (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ xb + 1)) ∧
      (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
      (((∀ it ∈ bn, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + srn + (cn.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cn ≤ M - 1 + c₁) ∧
          (xb = 3 → 3 ≤ Dm1 → (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 → 3 + srn + 2 * (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M - 1 + c₁)) ∨
        (5 ≤ xb ∧ (∀ it ∈ bn, it.deg = xb → it.ops = [])) ∨
        (xb = 4 ∧ (∀ it ∈ bn, it.deg = 4 → it.ops = []) ∧
          ((srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length) ∨
            (s5ItemsU1 cn + 1 ≤ 2 * (M - 1) - srn ∧
              ((cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ 5 ∨ (∀ it ∈ bn, 5 ≤ it.deg) ∨
                (∀ z ∈ cn, z.deg = 3 → s5ItemO z = 0))))) ∨
        (xb = 3 ∧ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧ (∀ it ∈ bn, it.deg = 3 → it.ops = []) ∧
          srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length ∧
          (((∀ z ∈ cn, z.deg = 4 → s5ItemO z = 0) ∧
              srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
                (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
                4 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card) ∨
            (srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
              (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
              5 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card)))) := by
  have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hb3 : ∀ it ∈ b, 3 ≤ it.deg := fun it hit => by have := hb_ge it hit; clear * - this hxb3; omega
  have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by clear * - hb0_inv; omega
  have hb_u1_eq_dF : ∀ it ∈ b, it.u1 = it.dF := fun it hit => by
    have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
    have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); clear * - h1 h2; omega
  have hUb_eq : s5ItemsU1 b = s5ItemsDF b := by
    dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left; exact hb_u1_eq_dF
  have hbm1_lt_c0 := s5_dirty2_c0_gt_bm1 b c (by clear * - hM4; omega) hb1 hbl hcl hbpw hcpw hb2 hc2 hb0_3 hc0 hs1 hs2 hover
  have hsr_ge_xb : ∀ jb : Fin M, (b[jb.val]'(by clear * - jb hbl; omega)).deg ≤ xb + 1 →
      (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := fun jb hjb_le => by
    have hmin_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 3 ≤ s5DcapAll b c := by
      have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
      have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
      have h1 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 3) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 3) ≤ s5DcapAll b c := by
        simp only [s5DcapAll, hhd_b, hhd_c]; exact Nat.le_add_right _ _
      have hbm := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))
      have hjb_le0 := s5h_getElem_deg_le_zero hbpw (i := jb.val) (by clear * - jb hbl; omega) (by clear * - hM4 hbl; omega)
      clear * - h1 hbm hjb_le0 hjb_le hbm1_lt_c0 hxb3; omega
    clear * - hmin_ge hover; omega
  have hrun_step := s5_dirty2_step_core b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hlast2_props := s5_dirty2_step_last2_props b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hbm1_clean_of_xb1 := s5_dirty2_step_bm1_clean b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hover
  have hk2_pos : 1 ≤ (c.filter (fun z => decide (z.deg = 2))).length := by clear * - hB3_k2 hover; omega
  have hc_last2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
    have hne : c.filter (fun z => decide (z.deg = 2)) ≠ [] := List.ne_nil_of_length_pos (by clear * - hk2_pos; omega)
    rcases List.exists_mem_of_ne_nil _ hne with ⟨z, hz⟩
    rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
    have hz2 : ((c)[i]'hi).deg = 2 := by simpa using (List.mem_filter.mp hz).2
    have h1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
      exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
    have h2 := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
    clear * - h1 h2 hz2; omega
  let jb : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
  let jc : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
  have hjb_le4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ 4 := by
    have := hc_le _ (List.getElem_mem (l := c) (n := 0) (by clear * - hM4 hcl; omega)); clear * - this hbm1_lt_c0 hB3_3; omega
  have hjb_ge3 : 3 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := by
    have := hb_ge _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega)); clear * - this hB3_3; omega
  have hjb_nil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := by
    by_cases heq3 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3
    · exact hB3_cl _ (List.getElem_mem _) heq3
    · exact hbm1_clean_of_xb1 (by clear * - hjb_ge3 hjb_le4 heq3 hB3_3; omega)
  -- Normalize Phase 1 vs Phase 2: either ∃ p with b[p] = 3 ∧ c[p] = 4 (stay Phase 1 with D = 4) OR switch to Phase 2 (D = 5)!
  have hph_exec : ((∀ z ∈ c, z.deg = 4 → s5ItemO z = 0) ∧
      sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg ∧ 4 ≤ ((c)[p.val]'(by clear * - p hcl; omega)).deg)).card ∧
      ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < 4 ∧ ((c)[p.val]'(by clear * - p hcl; omega)).deg = 4) ∨
    (sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg ∧ 5 ≤ ((c)[p.val]'(by clear * - p hcl; omega)).deg)).card) := by
    rcases hB3_ph with ⟨h4O, hcnt4⟩ | hcnt5
    · by_cases hex4 : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < 4 ∧ ((c)[p.val]'(by clear * - p hcl; omega)).deg = 4
      · exact Or.inl ⟨h4O, hcnt4, hex4⟩
      · right; refine le_trans hcnt4 (Finset.card_le_card fun p hp => ?_)
        rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, h4⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
        by_contra hlt5
        have hcp4 : ((c)[p.val]'(by clear * - p hcl; omega)).deg = 4 := by clear * - h4 hlt5; omega
        exact hex4 ⟨p, by clear * - hlt hcp4; omega, hcp4⟩
    · exact Or.inr hcnt5
  -- Helper: run Mode B3 step with target degree D ∈ {4, 5}!
  have hrun_B3 : ∀ (D : ℕ) (hD45 : D = 4 ∨ D = 5)
      (hcntD : sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg ∧ D ≤ ((c)[p.val]'(by clear * - p hcl; omega)).deg)).card)
      (hpD : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < D ∧ ((c)[p.val]'(by clear * - p hcl; omega)).deg = D)
      (hO_D : ∀ z ∈ c, z.deg = D → s5ItemO z = 0)
      (hD_c4_ok : D = 4 → (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3),
      ∃ (bn cn : List S5Item) (srn Dm1 : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
        1 ≤ Dm1 ∧
        List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
        (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
        (∀ it ∈ bn, xb ≤ it.deg) ∧
        (4 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∧
          (5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).dF))) ∧
        (3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg) ∧
        (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
        (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
        (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ it.deg + 2) ∧
        (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
          (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
          (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg → s5ItemO it ≤ Dm1)) ∧
        (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
        (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
          (w.deg < (cn[0]'(by clear * - hM4 hcnl; omega)).deg → (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ xb + 1)) ∧
        (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
        (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
        (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
        (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
        3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
        3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
        (xb = 3 ∧ 6 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∧ (∀ it ∈ bn, it.deg = 3 → it.ops = []) ∧
          srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length ∧
          ((D = 4 → ∀ z ∈ cn, z.deg = 4 → s5ItemO z = 0) ∧
            srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
              (bn[p.val]'(by clear * - p hbnl; omega)).deg < (cn[p.val]'(by clear * - p hcnl; omega)).deg ∧
              D ≤ (cn[p.val]'(by clear * - p hcnl; omega)).deg)).card)) := by
    intro D hD45 hcntD hpD hO_D hD_c4_ok
    rcases hpD with ⟨p0, hp0_lt, hp0_D⟩
    rcases s5_exists_last_deg c hcl ⟨p0, hp0_D⟩ with ⟨hc, hhc_deg, hhc_last⟩
    have hp0_le_hc : p0.val ≤ hc.val := hhc_last p0.val p0.isLt hp0_D
    have hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < D := by
      have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[p0.val]'(by clear * - p0 hbl; omega)).deg := by
        exact s5h_getElem_deg_le_of_le hbpw (by clear * - hp0_le_hc ; omega) _ _
      clear * - h1 hp0_lt; omega
    have hbm_lt_D : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < D := by
      rcases hD45 with rfl | rfl
      · have := hD_c4_ok rfl; clear * - this; omega
      · clear * - hjb_le4; omega
    have hjc_ne : jc ≠ hc := fun h => by have hdeg := congrArg (fun k : Fin M => ((c)[k.val]'(by clear * - k hcl; omega)).deg) h; dsimp only [jc] at hdeg; clear * - hdeg hhc_deg hc_last2 hD45; omega
    have hhc_O0 : s5ItemO ((c)[hc.val]'(by clear * - hc hcl; omega)) = 0 := hO_D _ (List.getElem_mem _) hhc_deg
    rcases hrun_step jb hc jc hjc_ne (by dsimp only [jb]; clear * - hjb_le4 hB3_3; omega)
        (by dsimp only [jb, jc]; clear * - hc_last2 hjb_ge3; omega)
        (by dsimp only [jb, jc]; clear * - hhc_deg hbm_lt_D hjb_ge3 hc_last2 hD45; omega)
        (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) (hlast2_props hc_last2).1 (Or.inl hc_last2)
        (Or.inl hhc_O0)
        (Or.inl (by dsimp only [jb, jc]; clear * - hhc_deg hjb_ge3 hc_last2 hD45; omega))
        (Or.inl (by simp [jb, S5Item.u1, s5ItemU1, hjb_nil])) (fun h0 => by exfalso; dsimp only [jb] at h0; clear * - h0 hM4; omega)
        (fun _ _ hb05 => by exfalso; clear * - hb05 hB3_6; omega) with
      ⟨bn, cn, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
       hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
       hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hbn_ms, hcn_ms, _⟩
    have hbn0_6 : 6 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
      have hb0_ne : b[0]'(by clear * - hM4 hbl; omega) ≠ b[M - 1]'(by clear * - hM4 hbl; omega) := fun h => by
        have := congrArg S5Item.deg h; clear * - this hB3_6 hjb_le4; omega
      have hb0_in : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
        have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
        dsimp only [jb] at hcnt; simp only [Multiset.count_cons_of_ne hb0_ne, Multiset.coe_count] at hcnt
        exact List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.getElem_mem _))
      rcases List.getElem_of_mem hb0_in with ⟨i, hi, heq⟩
      have hle : (bn[i]'hi).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
        cases i with | zero => exact le_rfl | succ m =>
          exact list_pairwise_ge_getElem (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
      rw [heq] at hle; clear * - hle hB3_6; omega
    have hdrop := s5_dirty2_dcap_deficit_drop b c bn cn hM4 hxb3 hbl hcl hbnl hcnl hbpw hcpw
      (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
      (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
      hb_ge hc2 hbn_ge (fun it hit => (hcn_all it hit).1) (by clear * - hbn0_inv; omega) hcn0_3
      hc.isLt (by rw [hhc_deg]; exact hbhc_lt) (fun j hj h => hhc_last j hj (by rw [h, hhc_deg])) hbn_ms (by simpa [jb, jc, hc_last2] using hcn_ms) hc_last2
      (by rw [hhc_deg]; clear * - hbm_lt_D hjb_ge3; omega) hs1 hs2 hs1n hs2n hover
    have hk2_cn : (cn.filter (fun z => decide (z.deg = 2))).length + 1 = (c.filter (fun z => decide (z.deg = 2))).length := by
      have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2))).card) hcn_ms
      have hch_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≠ 2 := by clear * - hhc_deg hD45; omega
      have hch'_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2) ≠ 2 := by rw [hhc_deg]; clear * - hbm_lt_D hjb_ge3; omega
      simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
        jc, jb, hc_last2, hch_ne2, hch'_ne2, ↓reduceIte,
        Multiset.card_add, Multiset.card_singleton, zero_add] at h1
      clear * - h1; omega
    have hcnt_drop := s5_dirty2_xb3_modeB3_cnt (D := D) b c bn cn
      ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2),
        S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg 2 (b[M - 1]'(by clear * - hM4 hbl; omega)).ops ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
      hM4 (by clear * - hD45; omega) hbl hcl hbnl hcnl hbpw hcpw
      (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
      (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
      hc.isLt hhc_deg hbhc_lt hhc_last hc_last2
      (by dsimp only; clear * - hhc_deg hjb_ge3 hD45; omega) hbn_ms (by simpa [jb, jc, hc_last2] using hcn_ms)
    exact ⟨bn, cn, _, _, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
      hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
      hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hB3_3, hbn0_6, fun it hit h3 => by
        have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_ms] at hm; exact hB3_cl it (Multiset.mem_coe.mp hm) h3,
      by dsimp only [jb]; clear * - hdrop hB3_k2 hk2_cn hover; omega,
      fun hD4 z hz hz4 => by
        have hm : z ∈ (((c)[jc.val]'(by clear * - jc hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hz]
        rw [hcn_ms] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin
        · exfalso; dsimp only [jb, jc] at hz4; clear * - hz4 hhc_deg hD4 hjb_ge3 hc_last2; omega
        · exact hO_D z (Multiset.mem_coe.mp hin) (by clear * - hz4 hD4; omega),
      by dsimp only [jb]; clear * - hdrop hcntD hcnt_drop hover; omega⟩
  rcases hph_exec with ⟨h4O, hcnt4, ⟨p4, hp4_lt, hp4_4⟩⟩ | hcnt5
  · have hbm3 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3 := by
      have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[p4.val]'(by clear * - p4 hbl; omega)).deg := by
        exact s5h_getElem_deg_le_of_le hbpw (by clear * - p4 ; omega) _ _
      clear * - h1 hp4_lt hjb_ge3; omega
    rcases hrun_B3 4 (Or.inl rfl) hcnt4 ⟨p4, hp4_lt, hp4_4⟩ h4O (fun _ => hbm3) with
      ⟨bn, cn, srn, Dm1, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
       hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
       hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, h3, h6, hcl3, hk2n, h4On, hcnt4n⟩
    exact ⟨bn, cn, srn, Dm1, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
      hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
      hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inr (Or.inr (Or.inr ⟨h3, h6, hcl3, hk2n, Or.inl ⟨h4On rfl, hcnt4n⟩⟩))⟩
  · have hex5 : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < 5 ∧ ((c)[p.val]'(by clear * - p hcl; omega)).deg = 5 := by
      have hpos : 0 < (Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg ∧ 5 ≤ ((c)[p.val]'(by clear * - p hcl; omega)).deg)).card := by
        clear * - hcnt5 hover; omega
      rcases Finset.card_pos.mp hpos with ⟨p, hp⟩
      rcases (Finset.mem_filter.mp hp).2 with ⟨hlt, h5⟩
      have hle5 := hc_le _ (List.getElem_mem (l := c) (n := p.val) (by clear * - p hcl; omega))
      exact ⟨p, by clear * - hlt hle5 hB3_3; omega, by clear * - h5 hle5 hB3_3; omega⟩
    have h5O : ∀ z ∈ c, z.deg = 5 → s5ItemO z = 0 := fun z hz h5 => by
      by_contra hp; have := (hc_O z hz (by clear * - hp; omega)).2.1
      rcases this with h4 | ⟨h4, _, _, _⟩
      · clear * - h5 h4; omega
      · clear * - h4 hB3_3; omega
    rcases hrun_B3 5 (Or.inr rfl) hcnt5 hex5 h5O (fun h => by cases h) with
      ⟨bn, cn, srn, Dm1, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
       hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
       hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, h3, h6, hcl3, hk2n, _, hcnt5n⟩
    exact ⟨bn, cn, srn, Dm1, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
      hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
      hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, Or.inr (Or.inr (Or.inr ⟨h3, h6, hcl3, hk2n, Or.inr hcnt5n⟩))⟩





private lemma s5_F3A_ge5_dirty2_step {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb) (hDm1 : 1 ≤ Dm)
    (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_ge : ∀ it ∈ b, xb ≤ it.deg)
    (hb0_inv : 4 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧
      (5 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).dF)))
    (hc0 : 3 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg)
    (hc_le : ∀ it ∈ c, it.deg ≤ xb + 2)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_gap : ∀ it ∈ b, it.ops ≠ [] → (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ≤ it.deg + 2)
    (hc_O : ∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
      (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg → s5ItemO it ≤ Dm))
    (hc_d2_u1 : ∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0 : ∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
      (w.deg < ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg → ((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ xb + 1))
    (hDm_ub : 3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDm_O_ex : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁)
    (hub_c : 3 + sr + s5ItemsU1 c ≤ M + c₁)
    (hmode :
      -- Mode A: b[i] <= xb + 2
      ((∀ it ∈ b, it.deg ≤ xb + 2) ∧
        (4 ≤ xb → 3 + sr + (c.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 c ≤ M + c₁) ∧
        (xb = 3 → 3 ≤ Dm → (∀ z ∈ c, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
        (xb = 3 → 3 + sr + 2 * (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)) ∨
      -- Mode B1: 5 <= xb, all xb in b clean
      (5 ≤ xb ∧ (∀ it ∈ b, it.deg = xb → it.ops = [])) ∨
      -- Mode B2: xb = 4, all 4 in b clean, deficit <= k2 OR 2M - sr >= U1(c) + 1
      (xb = 4 ∧ (∀ it ∈ b, it.deg = 4 → it.ops = []) ∧
        ((sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length) ∨
          (s5ItemsU1 c + 1 ≤ 2 * M - sr ∧
            (((c)[0]'(s5h_lt0_ge4 hcl hM4)).deg ≤ 5 ∨ (∀ it ∈ b, 5 ≤ it.deg) ∨
              (∀ z ∈ c, z.deg = 3 → s5ItemO z = 0))))) ∨
      -- Mode B3: xb = 3, 6 <= b[0].deg, all 3 in b clean, deficit <= k2, Phase 1 or Phase 2
      (xb = 3 ∧ 6 ≤ (b[0]'(s5h_lt0_ge4 hbl hM4)).deg ∧ (∀ it ∈ b, it.deg = 3 → it.ops = []) ∧
        sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length ∧
        (((∀ z ∈ c, z.deg = 4 → s5ItemO z = 0) ∧
            sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M =>
              (b[p.val]'(s5h_lt_eq hbl p.isLt)).deg < ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg ∧
              4 ≤ ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg)).card) ∨
          (sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M =>
            (b[p.val]'(s5h_lt_eq hbl p.isLt)).deg < ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg ∧
            5 ≤ ((c)[p.val]'(s5h_lt_eq hcl p.isLt)).deg)).card))))
    (hover : s5DcapAll b c < sr) :
    ∃ (bn cn : List S5Item) (srn Dm1 : ℕ) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),
      1 ≤ Dm1 ∧
      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      (∀ it ∈ bn, xb ≤ it.deg) ∧
      (4 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧
        (5 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∨ (xb = 4 ∧ 1 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).dF))) ∧
      (3 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg) ∧
      (∀ it ∈ cn, it.deg ≤ xb + 2) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (∀ it ∈ bn, it.ops ≠ [] → (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ≤ it.deg + 2) ∧
      (∀ it ∈ cn, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cn, 3 ≤ z.deg)) ∧
        (3 ≤ Dm1 ∨ 5 ≤ (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ∨ xb ≠ 3 ∨ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg → s5ItemO it ≤ Dm1)) ∧
      (∀ z ∈ cn, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      (∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg → (cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ xb + 1)) ∧
      (3 ≤ Dm1 → (Dm1 ≤ 3 + u0 ∧ Dm1 ≤ c₁) ∨ (Dm1 = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bn, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + srn + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      srn + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      srn + 3 ≤ M - 1 + c₁ ∧ srn + 3 ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsDF bn ≤ M - 1 + b₁ ∧
      3 + srn + s5ItemsU1 cn ≤ M - 1 + c₁ ∧
      (((∀ it ∈ bn, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + srn + (cn.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cn ≤ M - 1 + c₁) ∧
          (xb = 3 → 3 ≤ Dm1 → (∀ z ∈ cn, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bn, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 → 3 + srn + 2 * (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M - 1 + c₁)) ∨
        (5 ≤ xb ∧ (∀ it ∈ bn, it.deg = xb → it.ops = [])) ∨
        (xb = 4 ∧ (∀ it ∈ bn, it.deg = 4 → it.ops = []) ∧
          ((srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length) ∨
            (s5ItemsU1 cn + 1 ≤ 2 * (M - 1) - srn ∧
              ((cn[0]'(s5g_lt0_sub1_ge4 hcnl hM4)).deg ≤ 5 ∨ (∀ it ∈ bn, 5 ≤ it.deg) ∨
                (∀ z ∈ cn, z.deg = 3 → s5ItemO z = 0))))) ∨
        (xb = 3 ∧ 6 ≤ (bn[0]'(s5g_lt0_sub1_ge4 hbnl hM4)).deg ∧ (∀ it ∈ bn, it.deg = 3 → it.ops = []) ∧
          srn - s5DcapAll bn cn ≤ (cn.filter (fun z => decide (z.deg = 2))).length ∧
          (((∀ z ∈ cn, z.deg = 4 → s5ItemO z = 0) ∧
              srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
                (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
                4 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card) ∨
            (srn - s5DcapAll bn cn ≤ (Finset.univ.filter (fun p : Fin (M - 1) =>
              (bn[p.val]'(s5h_lt_eq hbnl p.isLt)).deg < (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg ∧
              5 ≤ (cn[p.val]'(s5h_lt_eq hcnl p.isLt)).deg)).card)))) := by
  rcases hmode with ⟨hA_le, hA_4, hA_3dm, hA_5d2⟩ | ⟨hB1_5, hB1_cl⟩ | ⟨hB2_4, hB2_cl, hB2_br⟩ | ⟨hB3_3, hB3_6, hB3_cl, hB3_k2, hB3_ph⟩
  · exact s5_dirty2_step_modeA b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hA_le hA_4 hA_3dm hA_5d2 hover
  · exact s5_dirty2_step_modeB1 b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hB1_5 hB1_cl hover
  · exact s5_dirty2_step_modeB2 b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hB2_4 hB2_cl hB2_br hover
  · exact s5_dirty2_step_modeB3 b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex hs1 hs2 hsrc hsrb hub_b hub_c hB3_3 hB3_6 hB3_cl hB3_k2 hB3_ph hover


private lemma s5_F3A_ge5_dirty2_loop :
    ∀ (k_steps : ℕ) {M sr b₁ c₁ xb u0 Dm : ℕ} (b c : List S5Item)
      (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : 3 ≤ xb) (_ : 1 ≤ Dm)
      (_ : b.length = M) (_ : c.length = M),
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, xb ≤ it.deg) →
      (4 ≤ (b[0]'(by omega)).deg ∧ (5 ≤ (b[0]'(by omega)).deg ∨ (xb = 4 ∧ 1 ≤ (b[0]'(by omega)).dF))) →
      (3 ≤ ((c)[0]'(by omega)).deg) →
      (∀ it ∈ c, it.deg ≤ xb + 2) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ it ∈ b, it.ops ≠ [] → (b[0]'(by omega)).deg ≤ it.deg + 2) →
      (∀ it ∈ c, 0 < s5ItemO it → 3 ≤ it.deg ∧
        (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c, 3 ≤ z.deg)) ∧
        (3 ≤ Dm ∨ 5 ≤ ((c)[0]'(by omega)).deg ∨ xb ≠ 3 ∨ 6 ≤ (b[0]'(by omega)).deg → s5ItemO it ≤ Dm)) →
      (∀ z ∈ c, z.deg = 2 → z.u1 ≤ u0 + 1) →
      (∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
        (w.deg < ((c)[0]'(by omega)).deg → ((c)[0]'(by omega)).deg ≤ xb + 1)) →
      (3 ≤ Dm → (Dm ≤ 3 + u0 ∧ Dm ≤ c₁) ∨ (Dm = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b, 3 ≤ w.deg ∧ 1 ≤ w.dF)) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      3 + sr + s5ItemsU1 c ≤ M + c₁ →
      (((∀ it ∈ b, it.deg ≤ xb + 2) ∧
          (4 ≤ xb → 3 + sr + (c.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 c ≤ M + c₁) ∧
          (xb = 3 → 3 ≤ Dm → (∀ z ∈ c, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ b, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
          (xb = 3 → 3 + sr + 2 * (c.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)) ∨
        (5 ≤ xb ∧ (∀ it ∈ b, it.deg = xb → it.ops = [])) ∨
        (xb = 4 ∧ (∀ it ∈ b, it.deg = 4 → it.ops = []) ∧
          ((sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length) ∨
            (s5ItemsU1 c + 1 ≤ 2 * M - sr ∧
              (((c)[0]'(by omega)).deg ≤ 5 ∨ (∀ it ∈ b, 5 ≤ it.deg) ∨
                (∀ z ∈ c, z.deg = 3 → s5ItemO z = 0))))) ∨
        (xb = 3 ∧ 6 ≤ (b[0]'(by omega)).deg ∧ (∀ it ∈ b, it.deg = 3 → it.ops = []) ∧
          sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length ∧
          (((∀ z ∈ c, z.deg = 4 → s5ItemO z = 0) ∧
              sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M =>
                (b[p.val]'(by omega)).deg < ((c)[p.val]'(by omega)).deg ∧
                4 ≤ ((c)[p.val]'(by omega)).deg)).card) ∨
            (sr - s5DcapAll b c ≤ (Finset.univ.filter (fun p : Fin M =>
              (b[p.val]'(by omega)).deg < ((c)[p.val]'(by omega)).deg ∧
              5 ≤ ((c)[p.val]'(by omega)).deg)).card)))) →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, xb ≤ it.deg) ∧
        (4 ≤ (bf[0]'(by omega)).deg ∧ (5 ≤ (bf[0]'(by omega)).deg ∨ (xb = 4 ∧ 1 ≤ (bf[0]'(by omega)).dF))) ∧
        (3 ≤ (cf[0]'(by omega)).deg) ∧
        (∀ it ∈ cf, it.deg ≤ xb + 2) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by omega)).deg ≤ it.deg + 2) ∧
        (∀ it ∈ cf, 0 < s5ItemO it → 3 ≤ it.deg ∧
          (it.deg ≤ 4 ∨ (xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ cf, 3 ≤ z.deg)) ∧
          (3 ≤ Dmf → s5ItemO it ≤ Dmf)) ∧
        (∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
        (∃ w ∈ cf, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧
          (w.deg < (cf[0]'(by omega)).deg → (cf[0]'(by omega)).deg ≤ xb + 1)) ∧
        (3 ≤ Dmf → (Dmf ≤ 3 + u0 ∧ Dmf ≤ c₁) ∨ (Dmf = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ bf, 3 ≤ w.deg ∧ 1 ≤ w.dF)) ∧
        (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsU1 cf ≤ bf.length + c₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k_steps; induction k_steps with
  | zero => intro M _ _ _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M sr b₁ c₁ xb u0 Dm b c hMk hM3 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all
      hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex
      hs1 hs2 hsrc hsrb hub_b hub_c hmode
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · refine ⟨b, c, sr, Dm, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega, hDm1,
        hblex, hclex, hb_all, hc_all, hb_ge, hb0_inv, hc0, hc_le, hb_op1, hc_ops, hb_gap,
        fun it hit hO => ⟨(hc_O it hit hO).1, (hc_O it hit hO).2.1, fun h3 => (hc_O it hit hO).2.2 (Or.inl h3)⟩,
        hc_d2_u1, hmax_u0, hDm_ub, hDm_O_ex, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hub_c,
        by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      rcases s5_F3A_ge5_dirty2_step b c hM4 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all
          hb_ge hb0_inv hc0 hc_le hb_op1 hc_ops hb_gap hc_O hc_d2_u1 hmax_u0 hDm_ub hDm_O_ex
          hs1 hs2 hsrc hsrb hub_b hub_c hmode hover with
        ⟨bn, cn, srn, Dm1, hbnl, hcnl, hDm1_1, hbnlex, hcnlex, hbn_all, hcn_all, hbn_ge, hbn0_inv, hcn0_3, hcn_le,
         hbn_op1, hcn_ops, hbn_gap, hc_On, hc_d2_u1n, hmax_u0n, hDm_ubn, hDm_O_exn, hs1n, hs2n, hwm, hcm,
         hds, hdf, hsrcn, hsrbn, hub_bn, hub_cn, hmoden⟩
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hxb3 hDm1_1 hbnl hcnl
          hbnlex hcnlex hbn_all hcn_all hbn_ge hbn0_inv hcn0_3 hcn_le hbn_op1 hcn_ops hbn_gap hc_On
          hc_d2_u1n hmax_u0n hDm_ubn hDm_O_exn hs1n hs2n hsrcn hsrbn hub_bn hub_cn hmoden with
        ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, hbf_le, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf_ge, hbf0_inv,
         hcf0_3, hcf_le, hbf_op1, hcf_ops, hbf_gap, hcf_O, hcf_d2_u1, hmax_u0f, hDmf_ub, hDmf_O_ex,
         hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hub_bf, hub_cf, hstopf⟩
      exact ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hDmf1, hbflex, hcflex,
        hbf_all, hcf_all, hbf_ge, hbf0_inv, hcf0_3, hcf_le, hbf_op1, hcf_ops, hbf_gap, hcf_O,
        hcf_d2_u1, hmax_u0f, hDmf_ub, hDmf_O_ex, hs1f, hs2f, hwmf.trans hwm, hcmf.trans hcm,
        hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hub_bf, hub_cf, hstopf⟩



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

/-- Low-regime theta-certificate producer for F3-A dirty2 Dm >= 3 terminal states. -/
def H4 : Prop :=
 ∀ (n p q t s b c xb u0 k : ℕ) (B C a : Fin (n+3) → ℕ) (O : Fin (n+3) → List ℕ),
 let M:=n+3; let N:=n+2; let f i:=(O i).sum; let A:=∑ i, a i; let F:=∑ i, f i
 let u i:=(O i).count 1; let v i:=((O i).filter (2≤·)).sum; let U:=∑ i, u i
 let dc:=(∑ i, min (B i-2) (C i-2))-1
 2≤p→p≤q→3≤q→q≤t→M+1≤t→M≤p+q-2→1≤b→1≤c→3≤xb→3≤k→
 (∀ i, xb≤B i∧2≤C i∧C i≤xb+2∧∀ x ∈ O i, 1≤x∧x≤k)→
 4≤B 0→(5≤B 0∨xb=4∧1≤a 0)→3≤C 0→
 (∀ i j:Fin M, i<j→(B i>B j∨B i=B j∧a i≥a j)∧(C i>C j∨C i=C j∧f i≥f j))→
 (∀ i, 0<a i→B 0≤B i+2)→
 (∀ i, 0<v i→3≤C i∧(C i≤4∨xb=4∧C i=5∧v i=2∧∀ j, 3≤C j)∧v i≤k)→
 (∀ i, C i=2→u i≤u0+1)→(∃ i, 3≤C i∧u0≤u i∧(C i<C 0→C 0≤xb+1))→
 (k≤3+u0∨k=3∧∃ i, 3≤B i∧1≤a i)→(∃ i, k≤v i)→
 2*(k-1)≤b+c+A+U→(∀ i j, k+a i+u j≤b+c+A+U)→3*k-2≤b+c+A+F→
 (∑ i, B i)=2*M+1+s+c→(∑ i, B i)+b=(∑ i, C i)+c→p+q+t=2*M+1+A+F+b+c→
 s+3≤M+c→3+s+A≤M+b→3+s+U≤M+c→(s≤dc∨M=3)→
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


private lemma f3a_dirty2_xb3_cnt4 {M sr b₁ c₁ : ℕ} (hM4 : 4 ≤ M) (hb1 : 1 ≤ b₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hcpw : List.Pairwise (fun u v => u.deg ≥ v.deg) cf)
    (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_ge : ∀ it ∈ bf, 3 ≤ it.deg)
    (hbf0_6 : 6 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hcf0_eq5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5)
    (hcf1_lt5 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg < 5)
    (hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁) :
    sr - s5DcapAll bf cf ≤ (Finset.univ.filter (fun p : Fin M =>
      (bf[p.val]'(by clear * - p hbfl; omega)).deg < (cf[p.val]'(by clear * - p hcfl; omega)).deg ∧
      4 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).card := by
  have hcf1_4 : ∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 4 := fun i hi hi1 => by
    have hle : (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ (cf[1]'(by clear * - hM4 hcfl; omega)).deg :=
      s5h_getElem_deg_le_of_le hcpw (i := 1) (j := i) hi1 (by clear * - hM4 hcfl; omega) (by clear * - hi hcfl; omega)
    clear * - hle hcf1_lt5; omega
  have hsc : (∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2)) = 1 + sr + b₁ := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) → (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
      intro L hL; induction L with | nil => simp | cons a r ih =>
        have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
        simp only [List.map_cons, List.sum_cons, List.length_cons]; clear * - ha ihr; omega
    have h1 := haux cf (fun it hit => (hcf_all it hit).1)
    have h2 : (cf.map (fun it => it.deg - 2)).sum = ∑ i : Fin M, ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]
    rw [hcfl, h2] at h1; clear * - h1 hs1' hs2'; omega
  have hzip : (∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2)) =
      s5DcapAll bf cf + 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl (by clear * - hbf0_6; omega) (by clear * - hcf0_eq5; omega)
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rw [h2] at h1; exact h1.symm
  have hpt : ∀ i : Fin M, (cf[i.val]'(by clear * - i hcfl; omega)).deg - 2 ≤
      min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) +
      (if (bf[i.val]'(by clear * - i hbfl; omega)).deg < (cf[i.val]'(by clear * - i hcfl; omega)).deg ∧
          4 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg then 1 else 0) := fun i => by
    have hbi := hbf_ge _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))
    by_cases hi0 : i.val = 0
    · simp only [hi0]; split_ifs <;> (clear * - hbf0_6 hcf0_eq5; omega)
    · have hci4 := hcf1_4 i.val i.isLt (by omega)
      split_ifs with hcond <;> (clear * - hbi hci4 hcond; omega)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hs
  rw [hsc, hzip] at hs; clear * - hs hb1; omega

private lemma f3a_dirty2_close_exit [Fact H1] [Fact H2] [Fact H3] (hH4 : H4)
    {d p q t srf b₁ c₁ xb u0 Dmf : ℕ} (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb)
    (b' c' : List S5Item) (hM'3 : 3 ≤ b'.length) (hc'_eq : c'.length = b'.length)
    (hb'lex : List.Pairwise s5LexItems b') (hc'lex : List.Pairwise s5LexItems c')
    (hb'_all : ∀ it ∈ b', it.valid true) (hc'_all : ∀ it ∈ c', it.valid false)
    (hb'_ge : ∀ it ∈ b', xb ≤ it.deg)
    (hb'0_inv : 4 ≤ (b'[0]'(by clear * - hM'3; omega)).deg ∧
      (5 ≤ (b'[0]'(by clear * - hM'3; omega)).deg ∨ xb = 4 ∧ 1 ≤ (b'[0]'(by clear * - hM'3; omega)).dF))
    (hc'0_3 : 3 ≤ (c'[0]'(by clear * - hM'3 hc'_eq; omega)).deg)
    (hc'_le : ∀ it ∈ c', it.deg ≤ xb + 2)
    (hb'_op1 : ∀ it ∈ b', ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc'_ops : ∀ it ∈ c', ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf)
    (hb'_gap : ∀ it ∈ b', it.ops ≠ [] → (b'[0]'(by clear * - hM'3; omega)).deg ≤ it.deg + 2)
    (hc'_O : ∀ it ∈ c', 0 < s5ItemO it → 3 ≤ it.deg ∧
      (it.deg ≤ 4 ∨ xb = 4 ∧ it.deg = 5 ∧ s5ItemO it = 2 ∧ ∀ z ∈ c', 3 ≤ z.deg) ∧ (3 ≤ Dmf → s5ItemO it ≤ Dmf))
    (hc'_d2_u1 : ∀ z ∈ c', z.deg = 2 → z.u1 ≤ u0 + 1)
    (hmax_u0f : ∃ w ∈ c', 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧ (w.deg < (c'[0]'(by clear * - hM'3 hc'_eq; omega)).deg → (c'[0]'(by clear * - hM'3 hc'_eq; omega)).deg ≤ xb + 1))
    (hDmf_ub : 3 ≤ Dmf → (Dmf ≤ 3 + u0 ∧ Dmf ≤ c₁) ∨ (Dmf = 3 ∧ 2 ≤ c₁ ∧ ∃ w ∈ b', 3 ≤ w.deg ∧ 1 ≤ w.dF))
    (hDmf_O_ex : 3 ≤ Dmf → ∃ y ∈ c', Dmf ≤ s5ItemO y)
    (hs1f : (b'.map S5Item.deg).sum = (2 * b'.length + 1) + srf + c₁)
    (hs2f : (b'.map S5Item.deg).sum + b₁ = (c'.map S5Item.deg).sum + c₁)
    (hsum_f'' : p + q + t = (2 * b'.length + 1) + s5ItemsDF b' + s5ItemsDF c' + b₁ + c₁)
    (hsrcf : srf + 3 ≤ b'.length + c₁) (hsrbf : srf + 3 ≤ b'.length + b₁)
    (hub_bf : 3 + srf + s5ItemsDF b' ≤ b'.length + b₁) (hub_cf : 3 + srf + s5ItemsU1 c' ≤ b'.length + c₁)
    (hstopf : srf ≤ s5DcapAll b' c' ∨ b'.length = 3)
    (hd' : d = p + q + t + srf + s5ItemsDS b' + s5ItemsDS c') :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (srf + s5ItemsDS b' + s5ItemsDS c') 1 ∧
      fullCycleType y = s5ItemsWMs b' + s5ItemsBExt b' + s5ItemsBExt c' + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c' + s5ItemsCExt b' + s5ItemsCExt c' + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let M' := b'.length
  by_cases hDm2 : Dmf ≤ 2
  · have h2D_b2 : ∀ i (hi : i < M'), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ s5ItemsDF b' + 2 := fun i hi h2 => by
      have := hb'_ge _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2 hxb3; omega
    have h2D_c2 : ∀ i (hi : i < M'), (c'[i]'(by clear * - hi hc'_eq; omega)).deg = 2 →
        2 * (c'[i]'(by clear * - hi hc'_eq; omega)).dF ≤ s5ItemsDF c' + 2 := fun i hi h2 => by
      rcases hmax_u0f with ⟨w, hwin, hw3, hwu1, _⟩
      have hO0 : s5ItemO (c'[i]'(by clear * - hi hc'_eq; omega)) = 0 := by
        by_contra hp; have := (hc'_O (c'[i]'(by clear * - hi hc'_eq; omega)) (List.getElem_mem _) (by clear * - hp; omega)).1; clear * - this h2; omega
      have hspi := s5Item_dF_eq_u1_add_O (c'[i]'(by clear * - hi hc'_eq; omega)) (fun q hq => (hc'_ops _ (List.getElem_mem _) q hq).1)
      have hspw := s5Item_dF_eq_u1_add_O w (fun q hq => (hc'_ops w hwin q hq).1)
      have hui := hc'_d2_u1 _ (List.getElem_mem _) h2
      rcases List.getElem_of_mem hwin with ⟨kw, hkw, rfl⟩
      have hne : (⟨i, hi⟩ : Fin M') ≠ ⟨kw, by clear * - hkw hc'_eq; omega⟩ := fun h => by
        have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hw3; omega
      have hpair : (c'[i]'(by clear * - hi hc'_eq; omega)).dF + (c'[kw]'hkw).dF ≤ s5ItemsDF c' := by
        have h1 : s5ItemsDF c' = ∑ r : Fin M', (c'[r.val]'(by clear * - r hc'_eq; omega)).dF := by
          dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hc'_eq, M']); intro r hr _; simp only [List.getElem_map, List.getElem_ofFn]
        rw [h1]; have h2' := Finset.sum_le_sum_of_subset (f := fun r : Fin M' => (c'[r.val]'(by clear * - r hc'_eq; omega)).dF)
          (Finset.subset_univ ({⟨i, hi⟩, ⟨kw, by clear * - hkw hc'_eq; omega⟩} : Finset (Fin M')))
        rw [Finset.sum_pair hne] at h2'; exact h2'
      clear * - hpair hspi hspw hO0 hui hwu1; omega
    have hdeg2_u1z : (∀ it ∈ b', it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
        (∀ it ∈ c', it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
        (b'[0]'(by clear * - hM'3; omega)).deg ≤ 4 ∨ (c'[0]'(by clear * - hM'3 hc'_eq; omega)).deg ≤ 4 :=
      Or.inl fun it hit h2 => by have := hb'_ge it hit; clear * - this h2 hxb3; omega
    have hnot33 : s5ItemsDF b' + s5ItemsDF c' = 0 →
        ¬ ((b'[0]'(by clear * - hM'3; omega)).deg = 3 ∧ (c'[0]'(by clear * - hM'3 hc'_eq; omega)).deg = 3) := by
      intro _ ⟨h3, _⟩; clear * - h3 hb'0_inv; omega
    have hna3 : ¬ ((∀ it ∈ b', it.deg = 3) ∧ (∀ it ∈ c', it.deg = 3) ∧ srf = M' - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨h1, _⟩; have := h1 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0_inv; omega
    exact s5_F3A_terminal_Dm2_gen hM'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq
      hb'lex hc'lex hb'_all (by clear * - hb'0_inv; omega) hc'_all hc'0_3
      (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
      (fun it hit op hop => le_trans (hc'_ops it hit op hop).2 hDm2)
      hs1f hs2f hsum_f'' hsrcf hsrbf h2D_b2 h2D_c2 hdeg2_u1z hnot33 hna3 hstopf hd'
  · have hDm3 : 3 ≤ Dmf := by clear * - hDm2; omega
    by_cases hlow : M' + 1 ≤ t ∧ M' ≤ p + q - 2
    · have hCap0 : 2 * (Dmf - 1) ≤ b₁ + c₁ + s5ItemsDF b' + s5ItemsU1 c' := by
        rcases hDmf_ub hDm3 with ⟨hdu, hdc⟩ | ⟨h3, hc12, w, hwin, _, hw1⟩
        · rcases hmax_u0f with ⟨wc, hwc_in, _, hwc_u1, _⟩
          have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hwc_in)
          dsimp only [s5ItemsU1, S5Item.u1] at h1 hwc_u1 ⊢; clear * - hdu hdc h1 hwc_u1 hb1; omega
        · have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwin)
          dsimp only [s5ItemsDF]; clear * - h3 hc12 h1 hw1 hb1; omega
      have hCap_df : 3 * Dmf - 2 ≤ b₁ + c₁ + s5ItemsDF b' + s5ItemsDF c' := by
        have h1 := s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hc'_ops it hit op hop).1) (hDmf_O_ex hDm3)
        clear * - hCap0 h1 hDm3; omega
      set n := M' - 3
      have hn3 : n + 3 = M' := by clear * - hM'3; omega
      let bi : Fin (n + 3) → S5Item := fun i => b'[i.val]'(by clear * - hn3 i; omega)
      let ci : Fin (n + 3) → S5Item := fun i => c'[i.val]'(by clear * - hc'_eq hn3 i; omega)
      let B : Fin (n + 3) → ℕ := fun i => (bi i).deg
      let C : Fin (n + 3) → ℕ := fun i => (ci i).deg
      let a : Fin (n + 3) → ℕ := fun i => (bi i).dF
      let O : Fin (n + 3) → List ℕ := fun i => (ci i).ops.map s5OpDF
      have hO_sum : ∀ i, (O i).sum = (ci i).dF := fun i => by
        have aux : ∀ ops : List S5Op, (ops.map s5OpDF).sum = s5OpsDF ops := fun ops => by
          induction ops with | nil => rfl | cons q qr ih => simp [s5OpsDF, ih]
        exact aux (ci i).ops
      have hO_u1 : ∀ i, (O i).count 1 = (ci i).u1 := fun i => by
        have aux : ∀ ops : List S5Op, (ops.map s5OpDF).count 1 = (ops.filter (fun op => decide (s5OpDF op = 1))).length := fun ops => by
          induction ops with | nil => rfl | cons q qr ih =>
            simp only [List.map_cons, List.count_cons, List.filter_cons, ih]
            by_cases h1 : s5OpDF q = 1 <;> simp [h1]
        exact aux (ci i).ops
      have hO_v : ∀ i, ((O i).filter (2 ≤ ·)).sum = s5ItemO (ci i) := fun i => by
        have aux : ∀ ops : List S5Op, ((ops.map s5OpDF).filter (2 ≤ ·)).sum = ((ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := fun ops => by
          induction ops with | nil => rfl | cons q qr ih =>
            simp only [List.map_cons, List.filter_cons]
            by_cases h2 : 2 ≤ s5OpDF q <;> simp [h2, ih]
        exact aux (ci i).ops
      have hA_eq : (∑ i : Fin (n + 3), a i) = s5ItemsDF b' := by rw [s5ItemsDF, list_sum_map_eq_fin_sum b' hn3.symm]
      have hF_eq : (∑ i : Fin (n + 3), (O i).sum) = s5ItemsDF c' := by simp_rw [hO_sum]; rw [s5ItemsDF, list_sum_map_eq_fin_sum c' (hc'_eq.trans hn3.symm)]
      have hU_eq : (∑ i : Fin (n + 3), (O i).count 1) = s5ItemsU1 c' := by simp_rw [hO_u1]; rw [s5ItemsU1, list_sum_map_eq_fin_sum c' (hc'_eq.trans hn3.symm)]
      have hSB_eq : (∑ i : Fin (n + 3), B i) = (b'.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum b' hn3.symm]
      have hSC_eq : (∑ i : Fin (n + 3), C i) = (c'.map S5Item.deg).sum := by rw [list_sum_map_eq_fin_sum c' (hc'_eq.trans hn3.symm)]
      have hdc_eq : (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 = s5DcapAll b' c' := by
        have h1 := s5DcapAll_add_one_eq b' c' (by clear * - hM'3; omega) rfl hc'_eq (by clear * - hb'0_inv; omega) hc'0_3
        have h2 : (((b'.map (fun it => it.deg - 2)).zip (c'.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
            ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp [M', hc'_eq, hn3]); intro i hi _
          simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, B, C, bi, ci]
        rw [h2] at h1; clear * - h1; omega
      refine s5_realize_dmge3_cert_H2 hM'3 b' c' rfl hc'_eq hb'_all hc'_all hb'_op1 hd' ?_
      dsimp only [H4] at hH4
      specialize hH4 n p q t srf b₁ c₁ xb u0 Dmf B C a O
      simp only [hn3] at hH4
      exact hH4 hp2 hpq hq3 hqt hlow.1 hlow.2 hb1 hc1 hxb3 hDm3
        (fun i => ⟨hb'_ge _ (List.getElem_mem _), (hc'_all _ (List.getElem_mem _)).1, hc'_le _ (List.getElem_mem _),
          fun x hx => by rcases List.mem_map.mp hx with ⟨op, hop, rfl⟩; exact hc'_ops _ (List.getElem_mem _) op hop⟩)
        hb'0_inv.1 hb'0_inv.2 hc'0_3
        (fun i j hij => ⟨List.pairwise_iff_getElem.mp hb'lex i.val j.val (by clear * - hn3 i; omega) (by clear * - hn3 j; omega) hij,
          by simp_rw [hO_sum]; exact List.pairwise_iff_getElem.mp hc'lex i.val j.val (by clear * - hc'_eq hn3 i; omega) (by clear * - hc'_eq hn3 j; omega) hij⟩)
        (fun i hpos => hb'_gap _ (List.getElem_mem _) (fun h0 => by dsimp only [a, S5Item.dF] at hpos; rw [h0] at hpos; simp [s5OpsDF] at hpos))
        (fun i hvp => by
          rw [hO_v] at hvp ⊢
          have h := hc'_O _ (List.getElem_mem _) hvp
          refine ⟨h.1, ?_, h.2.2 hDm3⟩
          rcases h.2.1 with h4 | ⟨h4, h5, h2, hall3⟩
          · exact Or.inl h4
          · exact Or.inr ⟨h4, h5, h2, fun j => hall3 _ (List.getElem_mem _)⟩)
        (fun i h2 => by rw [hO_u1]; exact hc'_d2_u1 _ (List.getElem_mem _) h2)
        (by
          rcases hmax_u0f with ⟨w, hw, hw3, hwu1, hwc0⟩
          rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
          exact ⟨⟨k, by clear * - hk hc'_eq hn3; omega⟩, hw3, by rw [hO_u1]; exact hwu1, hwc0⟩)
        (by
          rcases hDmf_ub hDm3 with ⟨hdu, _⟩ | ⟨h3, _, w, hw, hw3, hw1⟩
          · exact Or.inl hdu
          · rcases List.getElem_of_mem hw with ⟨k, hk, rfl⟩
            exact Or.inr ⟨h3, ⟨k, by clear * - hk hn3; omega⟩, hw3, hw1⟩)
        (by
          rcases hDmf_O_ex hDm3 with ⟨y, hy, hyD⟩
          rcases List.getElem_of_mem hy with ⟨k, hk, rfl⟩
          exact ⟨⟨k, by clear * - hk hc'_eq hn3; omega⟩, by rw [hO_v]; exact hyD⟩)
        (by rw [hA_eq, hU_eq]; exact hCap0)
        (fun i j => by
          rw [hA_eq, hU_eq, hO_u1]
          have hbi : (bi i).dF ≤ s5ItemsDF b' := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
          have hcj : (ci j).u1 ≤ s5ItemsU1 c' := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) (List.getElem_mem _))
          dsimp only [a, S5Item.u1] at hbi hcj ⊢
          rcases hDmf_ub hDm3 with ⟨_, hdc⟩ | ⟨h3, hc12, _⟩
          · clear * - hdc hb1 hbi hcj; omega
          · clear * - h3 hc12 hb1 hbi hcj; omega)
        (by rw [hA_eq, hF_eq]; exact hCap_df)
        (by rw [hSB_eq]; exact hs1f) (by rw [hSB_eq, hSC_eq]; exact hs2f) (by rw [hA_eq, hF_eq]; exact hsum_f'')
        hsrcf (by rw [hA_eq]; exact hub_bf) (by rw [hU_eq]; exact hub_cf) (by rw [hdc_eq]; exact hstopf)
    · exact s5_originA_hi_regime_close hM'3 hp2 hpq hq3 hqt hlow hb1 hc1 b' c' rfl hc'_eq
        hb'lex hc'lex hb'_all (by clear * - hb'0_inv; omega) hc'_all hc'0_3
        (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_inv; omega) hs1f hs2f hsum_f'' hsrcf hsrbf hstopf hd'

private lemma f3a_dirty2_run_loop [Fact H1] [Fact H2] [Fact H3] (hH4 : H4)
    {M p q t sr b₁ c₁ xb : ℕ} (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_ge : ∀ it ∈ bf, xb ≤ it.deg)
    (hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
    (hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + 2)
    (hcf_O0 : ∀ it ∈ cf, s5ItemO it = 0)
    (hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 = 0 ∨ ∃ w ∈ cf, 3 ≤ w.deg ∧ z.u1 ≤ w.u1 + 1)
    (hcf_d2t_u1 : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg = xb + 2 →
      z.u1 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).u1 + 1)
    (hs1' : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2' : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f' : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b_df : 3 + sr + s5ItemsDF bf ≤ M + b₁) (hub_c_u1 : 3 + sr + s5ItemsU1 cf ≤ M + c₁)
    (hmode0 :
      ((∀ it ∈ bf, it.deg ≤ xb + 2) ∧
        (4 ≤ xb → 3 + sr + (cf.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁) ∧
        (xb = 3 → 3 ≤ 1 → (∀ z ∈ cf, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bf, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
        (xb = 3 → 3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)) ∨
      (5 ≤ xb ∧ (∀ it ∈ bf, it.deg = xb → it.ops = [])) ∨
      (xb = 4 ∧ (∀ it ∈ bf, it.deg = 4 → it.ops = []) ∧
        ((sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length) ∨
          (s5ItemsU1 cf + 1 ≤ 2 * M - sr ∧
            ((cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 ∨ (∀ it ∈ bf, 5 ≤ it.deg) ∨
              (∀ z ∈ cf, z.deg = 3 → s5ItemO z = 0))))) ∨
      (xb = 3 ∧ 6 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg ∧ (∀ it ∈ bf, it.deg = 3 → it.ops = []) ∧
        sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length ∧
        (((∀ z ∈ cf, z.deg = 4 → s5ItemO z = 0) ∧
            sr - s5DcapAll bf cf ≤ (Finset.univ.filter (fun p : Fin M =>
              (bf[p.val]'(by clear * - p hbfl; omega)).deg < (cf[p.val]'(by clear * - p hcfl; omega)).deg ∧
              4 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).card) ∨
          (sr - s5DcapAll bf cf ≤ (Finset.univ.filter (fun p : Fin M =>
            (bf[p.val]'(by clear * - p hbfl; omega)).deg < (cf[p.val]'(by clear * - p hcfl; omega)).deg ∧
            5 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).card)))) :
    ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hu0_ex : ∃ u0 : ℕ, (∀ z ∈ cf, z.deg = 2 → z.u1 ≤ u0 + 1) ∧
      ∃ w ∈ cf, 3 ≤ w.deg ∧ u0 ≤ w.u1 ∧ (w.deg < (cf[0]'(by clear * - hM4 hcfl; omega)).deg → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ xb + 1) := by
    by_cases hc0_le1 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ xb + 1
    · have hS3_ne : (Finset.univ.filter (fun p : Fin M => 3 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).Nonempty :=
        ⟨⟨0, by clear * - hM4; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcf0⟩⟩
      rcases Finset.exists_max_image _ (fun p : Fin M => (cf[p.val]'(by clear * - p hcfl; omega)).u1) hS3_ne with
        ⟨pm, hpmS, hpm_max⟩
      let wm := cf[pm.val]'(by clear * - pm hcfl; omega)
      refine ⟨wm.u1, fun z hz hz2 => ?_, wm, List.getElem_mem _, (Finset.mem_filter.mp hpmS).2, le_rfl, fun _ => hc0_le1⟩
      rcases hcf_d2_u1 z hz hz2 with h0 | ⟨w, hwin, hw3, hwle⟩
      · clear * - h0; omega
      · rcases List.getElem_of_mem hwin with ⟨kw, hkw, rfl⟩
        have hle := hpm_max ⟨kw, by clear * - hkw hcfl; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw3⟩)
        dsimp only [wm] at hle ⊢; clear * - hwle hle; omega
    · have hc0_eq2 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = xb + 2 := by
        have := hcf_le _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)); clear * - this hc0_le1; omega
      refine ⟨(cf[0]'(by clear * - hM4 hcfl; omega)).u1, fun z hz hz2 => ?_, cf[0]'(by clear * - hM4 hcfl; omega), List.getElem_mem _, hcf0, le_rfl, fun h => by omega⟩
      by_cases hnil : z.ops = []
      · simp [S5Item.u1, s5ItemU1, hnil]
      · exact hcf_d2t_u1 z hz hz2 hnil hc0_eq2
  rcases hu0_ex with ⟨u0, hcf_d2_wm, hmax_u0_init⟩
  rcases s5_F3A_ge5_dirty2_loop M (u0 := u0) bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hxb3 le_rfl hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf_ge ⟨by clear * - hbf0_5; omega, Or.inl hbf0_5⟩ hcf0 hcf_le
      hbf_op1 (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hbf_gap
      (fun it hit hO => by exfalso; have := hcf_O0 it hit; clear * - this hO; omega)
      hcf_d2_wm hmax_u0_init
      (fun h => by omega) (fun h => by omega) hs1' hs2' hsrc hsrb hub_b_df hub_c_u1 hmode0 with
    ⟨b', c', srf, Dmf, hb'3, hc'_eq, _, _, hb'lex, hc'lex, hb'_all, hc'_all, hb'_ge, hb'0_inv,
     hc'0_3, hc'_le, hb'_op1, hc'_ops, hb'_gap, hc'_O, hc'_d2_u1, hmax_u0f, hDmf_ub, hDmf_O_ex,
     hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hub_bf, hub_cf, hstopf⟩
  have hsum_f'' : p + q + t = (2 * b'.length + 1) + s5ItemsDF b' + s5ItemsDF c' + b₁ + c₁ := by clear * - hsum_f' hdff; omega
  have hd' : p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf = p + q + t + srf + s5ItemsDS b' + s5ItemsDS c' := by clear * - hdsf; omega
  rcases f3a_dirty2_close_exit hH4 hp2 hpq hq3 hqt hb1 hc1 hxb3 b' c' hb'3 hc'_eq
      hb'lex hc'lex hb'_all hc'_all hb'_ge hb'0_inv hc'0_3 hc'_le hb'_op1 hc'_ops hb'_gap hc'_O
      hc'_d2_u1 hmax_u0f hDmf_ub hDmf_O_ex hs1f hs2f hsum_f'' hsrcf hsrbf hub_bf hub_cf hstopf hd' with
    ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hbH5 hcH5 hbL3 hcL2_f hn_pos_f hcd2t_f h5c_f hcl _ hbr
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
    ⟨_, hbf_op1, _, _, _⟩
  rcases s5_items_att_u1_eq_dF cf (fun it hit op hop => Or.inr (hcf_att it hit op hop)) with
    ⟨_, hcf_op1, _, hcu1_eq, hcu1_sum⟩
  have hbf0_5 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by rw [hbH_eq] at hbH5; simpa [bf, f3aFlatToItem] using hbH5
  have hcf0_5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by rw [hcH_eq] at hcH5; simpa [cf, f3aFlatToItem] using hcH5
  have hbf0 : 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by clear * - hbf0_5; omega
  have hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by clear * - hcf0_5; omega
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  have hxb3 : 3 ≤ xb := by rw [hbL_eq] at hbL3; simpa [bf, xb, f3aFlatToItem] using hbL3
  have hyc2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by rw [hcL_eq] at hcL2_f; simpa [cf, f3aFlatToItem] using hcL2_f
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  have hbf_ge : ∀ it ∈ bf, xb ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    dsimp only [xb]; exact s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbfl; omega) hi (by clear * - hM4 hbfl; omega)
  have hbf_le0 : ∀ it ∈ bf, it.deg ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  have hcf_le0 : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  have hbf_gap : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + 2 := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props true r).2.1.mpr h0)
    have h := hbgap r hr hrne; rw [hbH_eq, hcL_eq] at h
    have hc2' : (cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega)).1 = 2 := by simpa [cf, f3aFlatToItem] using hyc2
    simpa [bf, f3aFlatToItem, hc2'] using h
  have hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + xb := fun it hit hne => by
    rcases List.mem_map.mp hit with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hcgap r hr hrne; rw [hcH_eq, hbL_eq] at h; simpa [bf, cf, xb, f3aFlatToItem] using h
  rcases f3a_n2_pos_of_flat false cF hn_pos_f with ⟨zd, hzd_in, hzd2, hzd_ne⟩
  have hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2 := fun it hit => by
    have h1 := hcf_gap zd hzd_in hzd_ne; have h2 := hcf_le0 it hit; clear * - h1 h2 hzd2; omega
  have hcf_d2_u1 : ∀ z ∈ cf, z.deg = 2 → z.u1 = 0 ∨ ∃ w ∈ cf, 3 ≤ w.deg ∧ z.u1 ≤ w.u1 + 1 := fun z hz hz2 => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hrz := hokc.2.2 r hr hz2
    rcases hrz with h0 | ⟨w, hw, hw3, hwle⟩
    · left; change s5ItemU1 _ = 0; rw [hcu1_eq _ hz, (f3aFlatToItem_props false r).2.2.1, h0]; rfl
    · right; refine ⟨f3aFlatToItem false w, List.mem_map_of_mem hw, hw3, ?_⟩
      change s5ItemU1 _ ≤ s5ItemU1 _ + 1
      rw [hcu1_eq _ hz, hcu1_eq _ (List.mem_map_of_mem hw), (f3aFlatToItem_props false r).2.2.1, (f3aFlatToItem_props false w).2.2.1]
      exact hwle
  have hcf_d2t_u1 : ∀ z ∈ cf, z.deg = 2 → z.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg = xb + 2 →
      z.u1 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).u1 + 1 := fun z hz hz2 hzne hdeg => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    have hrne : r.2 ≠ [] := fun h0 => hzne ((f3aFlatToItem_props false r).2.1.mpr h0)
    have h := hcd2t_f r hr hz2 hrne (by rw [hcH_eq, hbL_eq]; dsimp only [cf, bf, xb] at hdeg; simp only [List.getElem_map, f3aFlatToItem] at hdeg; omega)
    rw [hcH_eq] at h
    change s5ItemU1 _ ≤ s5ItemU1 _ + 1
    rw [hcu1_eq _ hz, hcu1_eq _ (List.getElem_mem _), (f3aFlatToItem_props false r).2.2.1]
    have h0 : (cf[0]'(by clear * - hM4 hcfl; omega)).dF = (cF[0]'(by rw [hcFl]; clear * - hM4; omega)).2.length := by
      simpa [cf] using (f3aFlatToItem_props false (cF[0]'(by rw [hcFl]; clear * - hM4; omega))).2.2.1
    rw [h0]; exact h
  have hdcap_eq : s5DcapAll bf cf = (((bF.map (·.1 - 2)).zip (cF.map (·.1 - 2))).map (fun v => min v.1 v.2)).sum - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl hbf0 hcf0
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
  have h5_d2c : 3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁ := by
    dsimp only [cf]; rw [f3a_filter_d_eq_countP]; exact h5c_f
  have hcf_O0 : ∀ it ∈ cf, s5ItemO it = 0 := fun it hit => (s5Item_u1_only_O0 it (hcf_op1 it hit)).1
  have hcf_O_nil : (cf.filter (fun z => decide (0 < s5ItemO z))).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz; simp [hcf_O0 z hz]
  have hmode0 :
      ((∀ it ∈ bf, it.deg ≤ xb + 2) ∧
        (4 ≤ xb → 3 + sr + (cf.filter (fun z => decide (0 < s5ItemO z))).length + s5ItemsU1 cf ≤ M + c₁) ∧
        (xb = 3 → 3 ≤ 1 → (∀ z ∈ cf, z.deg = 2 → z.ops ≠ []) ∨ (∀ it ∈ bf, it.deg ≤ 4 → 1 ≤ it.u1)) ∧
        (xb = 3 → 3 + sr + 2 * (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ M + c₁)) ∨
      (5 ≤ xb ∧ (∀ it ∈ bf, it.deg = xb → it.ops = [])) ∨
      (xb = 4 ∧ (∀ it ∈ bf, it.deg = 4 → it.ops = []) ∧
        ((sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length) ∨
          (s5ItemsU1 cf + 1 ≤ 2 * M - sr ∧
            ((cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ 5 ∨ (∀ it ∈ bf, 5 ≤ it.deg) ∨
              (∀ z ∈ cf, z.deg = 3 → s5ItemO z = 0))))) ∨
      (xb = 3 ∧ 6 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg ∧ (∀ it ∈ bf, it.deg = 3 → it.ops = []) ∧
        sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length ∧
        (((∀ z ∈ cf, z.deg = 4 → s5ItemO z = 0) ∧
            sr - s5DcapAll bf cf ≤ (Finset.univ.filter (fun p : Fin M =>
              (bf[p.val]'(by clear * - p hbfl; omega)).deg < (cf[p.val]'(by clear * - p hcfl; omega)).deg ∧
              4 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).card) ∨
          (sr - s5DcapAll bf cf ≤ (Finset.univ.filter (fun p : Fin M =>
            (bf[p.val]'(by clear * - p hbfl; omega)).deg < (cf[p.val]'(by clear * - p hcfl; omega)).deg ∧
            5 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).card))) := by
    by_cases hbf_box : (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ xb + 2
    · exact Or.inl ⟨fun it hit => le_trans (hbf_le0 it hit) hbf_box, fun _ => by rw [hcf_O_nil]; clear * - hub_c_u1; omega, fun _ h => by omega, fun _ => h5_d2c⟩
    · have hbf0_gt : xb + 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by clear * - hbf_box; omega
      have hbf_xb_cl : ∀ it ∈ bf, it.deg = xb → it.ops = [] := fun it hit hdeg => by
        by_contra hne; have := hbf_gap it hit hne; clear * - this hdeg hbf0_gt; omega
      rcases hbr with hbox_f | hxb5_f | ⟨hxb4_f, hbr4⟩ | ⟨hxb3_f, hk2_ge_f, hnil_or_cnt⟩
      · exfalso; rw [hbH_eq, hbL_eq] at hbox_f; exact hbf_box (by simpa [bf, xb, f3aFlatToItem] using hbox_f)
      · exact Or.inr (Or.inl ⟨by rw [hbL_eq] at hxb5_f; simpa [bf, xb, f3aFlatToItem] using hxb5_f, hbf_xb_cl⟩)
      · have hxb4 : xb = 4 := by rw [hbL_eq] at hxb4_f; simpa [bf, xb, f3aFlatToItem] using hxb4_f
        right; right; left; refine ⟨hxb4, fun it hit h4 => hbf_xb_cl it hit (by rw [h4, hxb4]), ?_⟩
        rcases hbr4 with hk2_ge | hc1_le
        · left; rw [f3a_filter_deg_eq_countP false cF 2, hdcap_eq]; exact hk2_ge
        · right; exact ⟨by clear * - hub_c_u1 hc1_le; omega, Or.inr (Or.inr fun z hz _ => hcf_O0 z hz)⟩
      · have hxb3eq : xb = 3 := by rw [hbL_eq] at hxb3_f; simpa [bf, xb, f3aFlatToItem] using hxb3_f
        have hbf0_6 : 6 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by clear * - hbf0_gt hxb3eq; omega
        have hk2_ge : sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length := by
          rw [f3a_filter_deg_eq_countP false cF 2, hdcap_eq]; exact hk2_ge_f
        have hcnt_ge : sr - s5DcapAll bf cf ≤ (Finset.univ.filter (fun p : Fin M =>
            (bf[p.val]'(by clear * - p hbfl; omega)).deg < (cf[p.val]'(by clear * - p hcfl; omega)).deg ∧
            4 ≤ (cf[p.val]'(by clear * - p hcfl; omega)).deg)).card := by
          rcases hnil_or_cnt with hcL_nil_f | hcnt_f
          · have hbf_tail_nil : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).ops = [] := hbf_xb_cl _ (List.getElem_mem _) rfl
            have hcf_tail_nil : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops = [] := by
              rw [hcL_eq] at hcL_nil_f; simpa [cf] using (f3aFlatToItem_props false _).2.1.mpr hcL_nil_f
            have hcf0_eq5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5 := by
              have := hcf_le _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM4 hcfl; omega)); clear * - this hcf0_5 hxb3eq; omega
            have hcf1_lt5 : (cf[1]'(by clear * - hM4 hcfl; omega)).deg < 5 := by
              rw [hbH_eq, hcH_eq, hbL_eq, hcL_eq, f3a_tail_headD_eq1 bF (0, []) (by clear * - hM4; omega),
                f3a_tail_headD_eq1 cF (0, []) (by rw [hcFl]; clear * - hM4; omega)] at hcl
              have hcL2_flat : (cF[M - 1]'(by rw [hcFl]; clear * - hM4; omega)).1 = 2 := by simpa [cf, f3aFlatToItem] using hyc2
              rcases hcl with h1 | h2 | h3 | ⟨h4, _⟩ | h5 | ⟨_, h7⟩
              · exfalso; exact h1 ((f3aFlatToItem_props true _).2.1.mp (by simpa [bf] using hbf_tail_nil))
              · exfalso; exact h2 ((f3aFlatToItem_props false _).2.1.mp (by simpa [cf] using hcf_tail_nil))
              · exfalso; have h3' : (bf[0]'(by clear * - hM4 hbfl; omega)).deg < xb + 2 := by simpa [bf, xb, f3aFlatToItem, hcL2_flat] using h3
                clear * - h3' hbf0_gt; omega
              · exfalso; have h4' : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = xb + 2 := by simpa [bf, xb, f3aFlatToItem, hcL2_flat] using h4
                clear * - h4' hbf0_gt; omega
              · exfalso; have h5' : (cf[0]'(by clear * - hM4 hcfl; omega)).deg < xb + 2 := by simpa [bf, cf, xb, f3aFlatToItem, hcL2_flat] using h5
                clear * - h5' hcf0_eq5 hxb3eq; omega
              · have h7' : (cf[1]'(by clear * - hM4 hcfl; omega)).deg < (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by simpa [cf, f3aFlatToItem] using h7
                clear * - h7' hcf0_eq5; omega
            exact f3a_dirty2_xb3_cnt4 hM4 hb1 bf cf hbfl hcfl hcpw hcf_all (fun it hit => hxb3eq ▸ hbf_ge it hit) hbf0_6 hcf0_eq5 hcf1_lt5 hs1' hs2'
          · rw [hdcap_eq, ← f3a_zip_cnt4_eq_fin_card bF cF rfl hcFl]; exact hcnt_f
        exact Or.inr (Or.inr (Or.inr ⟨hxb3eq, hbf0_6, fun it hit h3 => hbf_xb_cl it hit (by rw [h3, hxb3eq]), hk2_ge,
          Or.inl ⟨fun z hz _ => hcf_O0 z hz, hcnt_ge⟩⟩))
  have hres := f3a_dirty2_run_loop hH4 hM4 hp2 hpq hq3 hqt hb1 hc1 hxb3 bf cf hbfl hcfl
    hbflex hcflex hbf_all hcf_all hbf_ge hbf0_5 hcf0 hcf_le hbf_op1 hcf_op1 hbf_gap hcf_O0
    hcf_d2_u1 hcf_d2t_u1 hs1' hs2' hsum_f' hsrc hsrb hub_b_df hub_c_u1 hmode0
  rw [hbfds, hcfds] at hres
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, hx, by rw [hy, hbfwms, hbfbext0, hcfbext, add_zero], by rw [hz, hcfcms, hbfcext, hcfcext0, add_zero], hxyz, htr⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
