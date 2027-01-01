import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1
-- Credit: @pokemonlover1234

/-!
# F3-A H4.R1.H3.R1.H3 (fam1_yc3) Universal Reduction

Reduces the F3-A ge5 dirty-cF clean-tail fam1_yc3 branch to the four universal F3-A terminal leaves (HI, DM2, DMGE3, THETA).
-/

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points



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


private lemma s5_sr_lt_dcap_of_le {M sr c₁ : ℕ} (b c : List S5Item)
    (hM2 : 2 ≤ M) (hblen : b.length = M) (hclen : c.length = M)
    (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hb0 : 3 ≤ (b[0]'(s5g_lt0_ge2 hblen hM2)).deg)
    (hc0 : 3 ≤ ((c)[0]'(s5g_lt0_ge2 hclen hM2)).deg) (hc1 : 1 ≤ c₁)
    (hsum1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hle : ∀ i (hi : i < M), (b[i]'(hblen.symm ▸ hi)).deg ≤ ((c)[i]'(hclen.symm ▸ hi)).deg) :
    sr < s5DcapAll b c := by
  have h1 := s5DcapAll_add_one_eq b c (by clear * - hM2; omega) hblen hclen hb0 hc0
  have hzip : (((b.map (fun it => it.deg - 2)).zip (c.map (fun it => it.deg - 2))).map
      (fun p => min p.1 p.2)).sum = (b.map (fun it => it.deg - 2)).sum := by
    congr 1
    apply List.ext_getElem (by simp [hblen, hclen])
    intro i hi _
    simp only [List.getElem_map, List.getElem_zip]
    have h := hle i (by simp [hblen, hclen] at hi; exact hi)
    clear * - h; omega
  have hsub := list_sum_sub2_items b hb2
  clear * - h1 hzip hsub hblen hsum1 hc1; omega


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


private lemma s5h_sorted_eq_of_ms {L1 L2 : List ℕ}
    (h1 : List.Pairwise (· ≥ ·) L1) (h2 : List.Pairwise (· ≥ ·) L2)
    (h : (L1 : Multiset ℕ) = (L2 : Multiset ℕ)) : L1 = L2 := by
  induction L1 generalizing L2 with
  | nil => cases L2 with | nil => rfl | cons _ _ => simpa using congrArg Multiset.card h
  | cons a r ih =>
    cases L2 with
    | nil => simpa using congrArg Multiset.card h
    | cons d s =>
      have had : a = d := by
        have ha : a ∈ d :: s := Multiset.mem_coe.mp (by rw [← h]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..))
        have hd : d ∈ a :: r := Multiset.mem_coe.mp (by rw [h]; exact Multiset.mem_coe.mpr (List.mem_cons_self ..))
        have hle1 : a ≤ d := by rcases List.mem_cons.mp ha with rfl | h'; exact le_rfl; exact (List.pairwise_cons.mp h2).1 a h'
        have hle2 : d ≤ a := by rcases List.mem_cons.mp hd with rfl | h'; exact le_rfl; exact (List.pairwise_cons.mp h1).1 d h'
        exact le_antisymm hle1 hle2
      subst had; congr 1
      exact ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
        ((Multiset.cons_inj_right a).mp (by simpa using h))

/-! ###### Part 5h.1: Allocation `d_00 → d_end` Trading & Block 3 Stage 2 (`ge5_dirty2`) Helpers -/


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


private lemma s5_exists_last_deg {M D : ℕ} (c : List S5Item) (hcl : c.length = M)
    (hex : ∃ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg = D) :
    ∃ hc : Fin M, ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = D ∧
      ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = D → j ≤ hc.val := by
  have hne : (Finset.univ.filter (fun i : Fin M => ((c)[i.val]'(by clear * - i hcl; omega)).deg = D)).Nonempty := by
    rcases hex with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rcases Finset.exists_max_image _ (fun i : Fin M => i.val) hne with ⟨hc, hhc_m, hhc_max⟩
  exact ⟨hc, (Finset.mem_filter.mp hhc_m).2, fun j hj hdeg =>
    hhc_max ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩)⟩


private lemma s5_F3A_ge5_clean2_pairW_dm2_loop :
    ∀ (k_steps : ℕ) {M sr b₁ c₁ u0 : ℕ} (b c : List S5Item)
      (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁)
      (_ : b.length = M) (_ : c.length = M),
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, 3 ≤ it.deg) → (4 ≤ (b[0]'(by omega)).deg) →
      (∀ it ∈ b, it.deg = 3 → it.ops = []) →
      (3 ≤ ((c)[0]'(by omega)).deg) → (∀ it ∈ c, it.deg ≤ 5) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op ≤ 2) →
      ((∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) ∧ 3 + sr + s5ItemsDF b ≤ M + b₁ ∨
        ∀ i (hi : i < M), 1 ≤ i → ((c)[i]'(by omega)).deg ≤ 4) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      (∀ z ∈ c, z.deg = 2 → z.dF ≤ u0 + 1) →
      (∃ w ∈ c, 3 ≤ w.deg ∧ u0 ≤ w.dF) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length →
      ∃ (bf cf : List S5Item) (srf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
        bf.length ≤ M ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, 3 ≤ it.deg) ∧ (4 ≤ (bf[0]'(by omega)).deg) ∧
        (3 ≤ (cf[0]'(by omega)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) ∧
        (∀ z ∈ cf, z.deg = 2 → z.dF ≤ u0 + 1) ∧
        (∃ w ∈ cf, 3 ≤ w.deg ∧ u0 ≤ w.dF) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k_steps; induction k_steps with
  | zero => intro M _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M sr b₁ c₁ u0 b c hMk hM3 hb1 hc1 hbl hcl hblex hclex hb_all hc_all hb_ge3 hb0 hb_3cl
      hc0 hc_le5 hb_op2 hb_op1_or_c1 hc_ops hc_d2 hw_u0 hs1 hs2 hsrc hsrb hk2cl
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
        hblex, hclex, hb_all, hc_all, hb_ge3, hb0, hc0, hb_op2, hc_ops, hc_d2, hw_u0,
        by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
      -- Clean 2 exists in c, so by lex-sort c[M-1] is a clean 2.
      have hcl2_ex : ∃ z ∈ c, z.deg = 2 ∧ z.ops = [] := by
        have hpos : 0 < (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by clear * - hk2cl hover; omega
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
        have hzm := List.mem_filter.mp hz
        exact ⟨z, hzm.1, by simpa using hzm.2⟩
      have hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 ∧
          ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
        rcases hcl2_ex with ⟨z, hz_in, hz2, hz_nil⟩
        rcases List.getElem_of_mem hz_in with ⟨i, hi, rfl⟩
        have hm2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
          have hlo := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
          have hle : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
            exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
          clear * - hlo hle hz2; omega
        have hnil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
          by_cases he : i = M - 1
          · subst he; exact hz_nil
          · have hrel := List.pairwise_iff_getElem.mp hclex i (M - 1) hi (by clear * - hM4 hcl; omega) (by clear * - hi he hcl; omega)
            dsimp only [s5LexItems] at hrel
            have hzdf0 : ((c)[i]'hi).dF = 0 := by simp [S5Item.dF, s5OpsDF, hz_nil]
            have hmdf0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF = 0 := by clear * - hrel hm2 hz2 hzdf0; omega
            cases hop : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops with
            | nil => rfl
            | cons a r =>
              have ha1 := (hc_ops _ (List.getElem_mem _) a (by rw [hop]; simp)).1
              have : 1 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).dF := by simp [S5Item.dF, s5OpsDF, hop]; clear * - ha1; omega
              clear * - this hmdf0; omega
        exact ⟨hm2, hnil⟩
      -- Pick p0 maximizing c[p].deg among {p : b[p].deg < c[p].deg}, then hc = last c[p0].deg.
      have hex_lt : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg := by
        by_contra hno; push Not at hno
        have hle := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl hc2
          (by clear * - hb0; omega) hc0 hb1 hs1 hs2 (fun i hi => hno ⟨i, hi⟩)
        clear * - hle hover; omega
      let S_lt := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg)
      have hSne : S_lt.Nonempty := by rcases hex_lt with ⟨p, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      rcases Finset.exists_max_image S_lt (fun p : Fin M => ((c)[p.val]'(by clear * - p hcl; omega)).deg) hSne with ⟨p0, hp0_in, hp0_max⟩
      have hp0_lt : (b[p0.val]'(by clear * - p0 hbl; omega)).deg < ((c)[p0.val]'(by clear * - p0 hcl; omega)).deg := (Finset.mem_filter.mp hp0_in).2
      rcases s5_exists_last_deg c hcl ⟨p0, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
      have hp0_le_hc : p0.val ≤ hc.val := hhc_last p0.val p0.isLt rfl
      have hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
        have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[p0.val]'(by clear * - p0 hbl; omega)).deg := by
          exact s5h_getElem_deg_le_of_le hbpw (by clear * - hp0_le_hc ; omega) _ _
        rw [hhc_deg]; clear * - h1 hp0_lt; omega
      have hbm_lt_hc : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
        have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
          exact s5h_getElem_deg_le_of_le hbpw (by clear * - hc ; omega) _ _
        clear * - h1 hbhc_lt; omega
      have hbm_ge3 : 3 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := hb_ge3 _ (List.getElem_mem _)
      have hbm_le4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ 4 := by
        have := hc_le5 _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega)); clear * - this hbm_lt_hc; omega
      have hbm_nil : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] := by
        by_cases h3 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 3
        · exact hb_3cl _ (List.getElem_mem _) h3
        · have hbm4 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 4 := by clear * - hbm_ge3 hbm_le4 h3; omega
          have hb_ge4 : ∀ it ∈ b, 4 ≤ it.deg := fun it hit => by
            rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
            have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[i]'hi).deg := by
              exact s5h_getElem_deg_le_of_le hbpw (by clear * - hi hbl; omega) _ _
            clear * - h1 hbm4; omega
          rcases hb_op1_or_c1 with ⟨hb_op1, hub_b⟩ | hc1_le4
          · have hu1_eq_df : s5ItemsU1 b = s5ItemsDF b := by
              dsimp only [s5ItemsU1, s5ItemsDF]; congr 1; apply List.map_congr_left
              intro it hit; have h1 := s5Item_dF_eq_u1_add_O it (fun op hop => by rw [hb_op1 it hit op hop])
              have h2 := s5Item_u1_only_O0 it (hb_op1 it hit); dsimp only [S5Item.u1] at h1 h2; clear * - h1 h2; omega
            rcases s5_dirty2_c_le_xb1_clean_b (xb := 4) b c hM4 (by omega) hb1 hbl hcl hbpw hcpw hb_ge4
                (fun it hit => ⟨hc2 it hit, hc_le5 it hit⟩) hc0 hs1 hs2 (by rw [hu1_eq_df]; exact hub_b) hover with
              ⟨i0, _, hi0_deg, hi0_u1⟩
            have hi0_df0 : (b[i0.val]'(by clear * - i0 hbl; omega)).dF = 0 := by
              have hmem : b[i0.val]'(by clear * - i0 hbl; omega) ∈ b := List.getElem_mem _
              have h1 := s5Item_dF_eq_u1_add_O _ (fun op hop => by rw [hb_op1 _ hmem op hop])
              have h2 := s5Item_u1_only_O0 _ (hb_op1 _ hmem); dsimp only [S5Item.u1] at h1 h2 hi0_u1; clear * - h1 h2 hi0_u1; omega
            have hmdf0 : (b[M - 1]'(by clear * - hM4 hbl; omega)).dF = 0 := by
              by_cases he : i0.val = M - 1
              · simpa [he] using hi0_df0
              · have hrel := List.pairwise_iff_getElem.mp hblex i0.val (M - 1) (by clear * - i0 hbl; omega) (by clear * - hM4 hbl; omega) (by clear * - i0 he; omega)
                dsimp only [s5LexItems] at hrel; clear * - hrel hbm4 hi0_deg hi0_df0; omega
            cases hop : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops with
            | nil => rfl
            | cons a r =>
              have ha1 := hb_op1 (b[M - 1]'(by clear * - hM4 hbl; omega)) (List.getElem_mem _) a (by rw [hop]; simp)
              have : 1 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).dF := by simp [S5Item.dF, s5OpsDF, hop, ha1]
              clear * - this hmdf0; omega
          · exfalso
            have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl (fun it hit => by have := hb_ge3 it hit; omega) hc2 (by clear * - hb0; omega) hc0
            have hsum_le1 : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤ 1 := by
              obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
              rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
              have h0 : ((c)[0]'(by clear * - hcl; omega)).deg - (b[0]'(by clear * - hbl; omega)).deg ≤ 1 := by
                have h5 := hc_le5 _ (List.getElem_mem (l := c) (n := 0) (by clear * - hcl; omega))
                have h4 := hb_ge4 _ (List.getElem_mem (l := b) (n := 0) (by clear * - hbl; omega))
                clear * - h5 h4; omega
              have htl : ∑ i : Fin m, (((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) = 0 := by
                apply Finset.sum_eq_zero; intro i _
                have hci := hc1_le4 (i.val + 1) (by clear * - i; omega) (by omega)
                have hbi := hb_ge4 _ (List.getElem_mem (l := b) (n := i.val + 1) (by clear * - i hbl; omega))
                clear * - hci hbi; omega
              rw [htl, add_zero]; exact h0
            clear * - hpos hsum_le1 hs1 hs2 hb1 hover; omega
      have hjc_ne : M - 1 ≠ hc.val := fun h => by
        have h1 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [← h] using hc_last.1
        clear * - h1 hbm_lt_hc hbm_ge3; omega
      have hsr_ge : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2 ≤ sr := by
        have h1 := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0; omega) hc0
        have hhd_b : b.headD ⟨3, []⟩ = b[0]'(by clear * - hM4 hbl; omega) := by cases b with | nil => simp at hbl; omega | cons _ _ => rfl
        have hhd_c : c.headD ⟨3, []⟩ = (c)[0]'(by clear * - hM4 hcl; omega) := by cases c with | nil => simp at hcl; omega | cons _ _ => rfl
        have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
          rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
        have hterm0 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ s5DcapAll b c + 1 := by
          rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
        have hc0_ge4 : 4 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
          have hle : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            exact s5h_getElem_deg_le_zero hcpw _ _
          clear * - hle hbm_lt_hc hbm_ge3; omega
        clear * - hterm0 hb0 hc0_ge4 hover hbm_le4; omega
      let c0' : S5Item := ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2),
        S5Op.pairC (b[M - 1]'(by clear * - hM4 hbl; omega)).deg 2 [] [] :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
      rcases s5_pk_step_pairC_host (jb := M - 1) (hc := hc.val) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
          (by clear * - hM4; omega) hc.isLt (by clear * - hM4; omega) hjc_ne
          ⟨0, by clear * - hM4; omega, by clear * - hM4; omega, by clear * - hb0; omega⟩
          (Or.inl (by rw [hc_last.1]; clear * - hbm_lt_hc hbm_ge3; omega))
          (by rw [hc_last.1]; clear * - hbm_ge3; omega)
          (by rw [hc_last.1]; clear * - hbm_lt_hc hbm_ge3; omega) hsr_ge hs1 hs2 hsrc hsrb with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
         hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
      have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
        have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
      have hcn_ms' : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
          (c0' ::ₘ (c : Multiset S5Item)) := by
        simpa [c0', hc_last.1, hc_last.2, hbm_nil] using hcn_ms
      have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
        have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
      have hc0'_ge3 : 3 ≤ c0'.deg := by dsimp only [c0']; clear * - hbm_lt_hc hbm_ge3; omega
      have hbn0_ge4 : 4 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
        have hmem0 : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
          have h1 := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
          have hcnt : 1 ≤ b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
          by_cases he : b[0]'(by clear * - hM4 hbl; omega) = b[M - 1]'(by clear * - hM4 hbl; omega)
          · have h2 : 2 ≤ b.count (b[0]'(by clear * - hM4 hbl; omega)) := by
              have hnod : (0 : ℕ) ≠ M - 1 := by clear * - hM4; omega
              have hsum_c : b.count (b[0]'(by clear * - hM4 hbl; omega)) =
                  (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = b[0]'(by clear * - hM4 hbl; omega))).card := by
                rw [List.count_eq_length_filter]
                have hlen : (b.filter (fun x => x == b[0]'(by clear * - hM4 hbl; omega))).length =
                    ∑ p : Fin M, if b[p.val]'(by clear * - p hbl; omega) = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0 := by
                  have haux : ∀ L : List S5Item, (L.filter (fun x => x == b[0]'(by clear * - hM4 hbl; omega))).length =
                      (L.map (fun x => if x = b[0]'(by clear * - hM4 hbl; omega) then 1 else 0)).sum := by
                    intro L; induction L with | nil => simp | cons a r ihr =>
                      simp only [List.filter_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                      by_cases h : a = b[0]'(by clear * - hM4 hbl; omega) <;> simp [h] <;> omega
                  rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
                rw [hlen, Finset.sum_boole, Nat.cast_id]
              rw [hsum_c]
              have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨M - 1, by clear * - hM4; omega⟩} : Finset (Fin M)) ⊆
                  Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = b[0]'(by clear * - hM4 hbl; omega)) := by
                intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rcases hp with rfl | rfl; { rfl }; { exact he.symm }
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hM4; omega)] at hcard; exact hcard
            simp only [he, Multiset.count_cons_self, Multiset.coe_count] at h1
            rw [he] at h2; exact List.count_pos_iff.mp (by rw [he]; clear * - h1 h2; omega)
          · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at h1
            exact List.count_pos_iff.mp (by clear * - h1 hcnt; omega)
        rcases List.getElem_of_mem hmem0 with ⟨i, hi, heq⟩
        have hle : (bn[i]'hi).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
          cases i with | zero => exact le_rfl | succ m =>
            exact list_pairwise_ge_getElem (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
        rw [heq] at hle; clear * - hle hb0; omega
      have hdrop := s5_dirty2_dcap_deficit_drop b c bn cn hM4 (by omega) hbl hcl hbnl hcnl hbpw hcpw
        (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
        (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
        hb_ge3 hc2 (fun it hit => hb_ge3 it (hbn_sub it hit)) (fun it hit => (hcn_all it hit).1)
        hbn0_3 hcn0_3 hc.isLt hbhc_lt (fun j hj hdeg => hhc_last j hj (by rw [← hhc_deg]; exact hdeg))
        hbn_ms (by simpa [hc_last.1] using hcn_ms) hc_last.1 (by clear * - hbm_lt_hc hbm_ge3; omega) hs1 hs2 hs1n hs2n hover
      have hk2_drop : (cn.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length + 1 =
          (c.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).card) hcn_ms'
        have hch_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≠ 2 := by clear * - hbm_lt_hc hbm_ge3; omega
        have hc0'_ne2 : c0'.deg ≠ 2 := by clear * - hc0'_ge3; omega
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
          hc_last.1, hc_last.2, hch_ne2, hc0'_ne2, false_and, and_self, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add] at h1
        clear * - h1; omega
      have hub_bn_of : 3 + sr + s5ItemsDF b ≤ M + b₁ →
          3 + (sr - ((b[M - 1]'(by clear * - hM4 hbl; omega)).deg - 2)) + s5ItemsDF bn ≤ M - 1 + b₁ := fun hub_b => by
        have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_ms
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
        dsimp only [s5ItemsDF] at hub_b ⊢; clear * - hub_b h1 hbm_ge3 hsr_ge; omega
      have hw_u0n : ∃ w ∈ cn, 3 ≤ w.deg ∧ u0 ≤ w.dF := by
        rcases hw_u0 with ⟨w, hw_in, hw3, hwdf⟩
        by_cases hwhc : w = (c)[hc.val]'(by clear * - hc hcl; omega)
        · subst hwhc
          refine ⟨c0', by simpa [c0', hc_last.1, hc_last.2, hbm_nil] using hc0'_in, hc0'_ge3, ?_⟩
          have : c0'.dF = ((c)[hc.val]'(by clear * - hc hcl; omega)).dF + 2 := by
            simp [c0', S5Item.dF, s5OpsDF, s5OpDF]; omega
          clear * - this hwdf; omega
        · have hw_ne_m : w ≠ (c)[M - 1]'(by clear * - hM4 hcl; omega) := fun h => by
            rw [h] at hw3; clear * - hw3 hc_last; omega
          have hw_cn : w ∈ cn := by
            have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hcn_ms'
            simp only [Multiset.count_cons, hw_ne_m, hwhc, ↓reduceIte, Multiset.coe_count] at hcnt
            have hpos : 0 < c.count w := List.count_pos_iff.mpr hw_in
            exact List.count_pos_iff.mp (by split_ifs at hcnt <;> clear * - hcnt hpos <;> omega)
          exact ⟨w, hw_cn, hw3, hwdf⟩
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbnl hcnl
          hbnlex hcnlex hbn_all hcn_all (fun it hit => hb_ge3 it (hbn_sub it hit)) hbn0_ge4
          (fun it hit h3 => hb_3cl it (hbn_sub it hit) h3) hcn0_3
          (fun it hit => by rcases hcn_mem it hit with rfl | hin; { dsimp only [c0']; have := hc_le5 _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega)); clear * - this; omega }; { exact hc_le5 it hin })
          (fun it hit => hb_op2 it (hbn_sub it hit))
          (hb_op1_or_c1.imp (fun h => ⟨fun it hit => h.1 it (hbn_sub it hit), hub_bn_of h.2⟩) (fun hc1 i hi h1 => by
            -- At most one item of c has deg > 4, and c0'.deg = c[hc].deg - (b[M-1].deg - 2) <= 5 - 1 = 4,
            -- so at most one item of cn has deg > 4; hence cn[i].deg <= 4 for all i >= 1.
            have hcn_c5 : (cn.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
              have h1m := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (5 ≤ z.deg))).card) hcn_ms'
              have hc_c5 : (c.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
                have haux : ∀ (L : List S5Item), (∀ j (hj : j < L.length), 1 ≤ j → (L[j]'hj).deg ≤ 4) →
                    (L.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
                  intro L hL; cases L with | nil => simp | cons a r =>
                    have hr0 : (r.filter (fun z => decide (5 ≤ z.deg))).length = 0 := by
                      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                      rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                      have := hL (j + 1) (by simp; exact hj) (by omega); simp only [List.getElem_cons_succ] at this; simp; clear * - this; omega
                    simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
                exact haux c (fun j hj => hc1 j (by rw [← hcl]; exact hj))
              have hc0'_le4 : ¬ 5 ≤ c0'.deg := by
                dsimp only [c0']; have := hc_le5 _ (List.getElem_mem (l := c) (n := hc.val) (by clear * - hc hcl; omega))
                clear * - this hbm_ge3; omega
              simp only [Multiset.filter_cons, Multiset.filter_coe, decide_eq_true_eq, hc0'_le4, ↓reduceIte] at h1m
              split_ifs at h1m <;> simp only [Multiset.card_add, Multiset.card_singleton, Multiset.coe_card, zero_add] at h1m <;> clear * - h1m hc_c5 <;> omega
            by_contra h5
            have h0ge5 : 5 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
              have := list_pairwise_ge_getElem (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := i) (by clear * - h1; omega) (by clear * - hi hcnl; omega)
              clear * - this h5; omega
            have h2c : 2 ≤ (cn.filter (fun z => decide (5 ≤ z.deg))).length := by
              have haux : ∀ L : List S5Item, (L.filter (fun z => decide (5 ≤ z.deg))).length =
                  (L.map (fun z => if 5 ≤ z.deg then 1 else 0)).sum := by
                intro L; induction L with | nil => simp | cons a r ihr =>
                  simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
                  split_ifs <;> (try simp only [List.length_cons]) <;> omega
              rw [haux cn, show List.map (fun z : S5Item => if 5 ≤ z.deg then 1 else 0) cn =
                  List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (cn[p.val]'(by clear * - p hcnl; omega)).deg then 1 else 0) by
                apply List.ext_getElem (by simp [hcnl]); intro p hp _; simp, List.sum_ofFn]
              have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 5 ≤ (cn[p.val]'(by clear * - p hcnl; omega)).deg then 1 else 0)
                (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
              rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
              simp only [h0ge5, show 5 ≤ (cn[i]'(by clear * - hi hcnl; omega)).deg by clear * - h5; omega, ↓reduceIte] at hsub
              clear * - hsub; omega
            clear * - h2c hcn_c5; omega))
          (fun it hit op hop => by
            rcases hcn_mem it hit with rfl | hin
            · rcases List.mem_cons.mp hop with rfl | hr
              · simp [s5OpDF, s5OpsDF]
              · exact hc_ops _ (List.getElem_mem _) op hr
            · exact hc_ops it hin op hop)
          (fun z hz hz2 => by
            rcases hcn_mem z hz with rfl | hin
            · exfalso; clear * - hc0'_ge3 hz2; omega
            · exact hc_d2 z hin hz2)
          hw_u0n hs1n hs2n hsrcn hsrbn (by clear * - hdrop hk2cl hk2_drop; omega) with
        ⟨bf, cf, srf, hbf3, hcf_eq, hbf_le, hbflex, hcflex, hbf_all, hcf_all, hbf_ge3, hbf0, hcf0,
         hbf_op1, hcf_ops, hcf_d2, hwf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
      exact ⟨bf, cf, srf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hbflex, hcflex, hbf_all, hcf_all,
        hbf_ge3, hbf0, hcf0, hbf_op1, hcf_ops, hcf_d2, hwf, hs1f, hs2f, hwmf.trans hwm, hcmf.trans hcm,
        hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hstopf⟩


private lemma s5_sorted_pos_diff_le :
    ∀ (n : ℕ) (b c c_perm : List ℕ)
      (hbl : b.length = n) (hcl : c.length = n) (hpl : c_perm.length = n),
      List.Pairwise (· ≥ ·) b → List.Pairwise (· ≥ ·) c →
      (c_perm : Multiset ℕ) = (c : Multiset ℕ) →
      (∑ i : Fin n, ((c)[i.val]'(by clear * - i hcl; omega) - b[i.val]'(by clear * - i hbl; omega))) ≤
        (∑ i : Fin n, (c_perm[i.val]'(by clear * - i hpl; omega) - b[i.val]'(by clear * - i hbl; omega))) := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ _ _ _; simp
  | succ m ih =>
    intro b c c_perm hbl hcl hpl hbpw hcpw hms
    cases b with
    | nil => simp at hbl
    | cons b0 bt =>
      cases c with
      | nil => simp at hcl
      | cons c0 ct =>
        have hbtl : bt.length = m := by simpa using hbl
        have hctl : ct.length = m := by simpa using hcl
        have hb0_ge : ∀ x ∈ bt, b0 ≥ x := (List.pairwise_cons.mp hbpw).1
        have hbtpw : List.Pairwise (· ≥ ·) bt := (List.pairwise_cons.mp hbpw).2
        have hc0_ge : ∀ x ∈ ct, c0 ≥ x := (List.pairwise_cons.mp hcpw).1
        have hctpw : List.Pairwise (· ≥ ·) ct := (List.pairwise_cons.mp hcpw).2
        have hc0_mem : c0 ∈ c_perm := Multiset.mem_coe.mp (by rw [hms]; simp)
        rcases List.getElem_of_mem hc0_mem with ⟨k, hk, hck⟩
        have hsum_cons : ∀ (L1 L2 : List ℕ) (h1 : L1.length = m + 1) (h2 : L2.length = m + 1),
            (∑ i : Fin (m + 1), (L1[i.val]'(by omega) - L2[i.val]'(by omega))) =
              (L1[0]'(by omega) - L2[0]'(by omega)) +
              (∑ i : Fin m, (L1[i.val + 1]'(by omega) - L2[i.val + 1]'(by omega))) := fun L1 L2 h1 h2 => by
          rw [Fin.sum_univ_succ]; rfl
        by_cases hk0 : k = 0
        · cases c_perm with
          | nil => simp at hpl
          | cons p0 pt =>
            subst hk0; simp at hck; subst hck
            have hptl : pt.length = m := by simpa using hpl
            have hptms : (pt : Multiset ℕ) = (ct : Multiset ℕ) := (Multiset.cons_inj_right p0).mp (by simpa using hms)
            rw [hsum_cons (p0 :: ct) (b0 :: bt) hcl hbl, hsum_cons (p0 :: pt) (b0 :: bt) hpl hbl]
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hrec := ih bt ct pt hbtl hctl hptl hbtpw hctpw hptms
            clear * - hrec; omega
        · have hkpos : 0 < k := by clear * - hk0; omega
          let p0 := c_perm[0]'(by clear * - hpl; omega)
          let c_sw := (c_perm.set 0 c0).set k p0
          have hswl : c_sw.length = m + 1 := by simp [c_sw, hpl]
          have hsw0 : c_sw[0]'(by clear * - hswl; omega) = c0 := by
            dsimp only [c_sw]; rw [List.getElem_set_ne (by clear * - hk0; omega), List.getElem_set_self]
          have hswk : c_sw[k]'(by clear * - hk hpl hswl; omega) = p0 := by
            dsimp only [c_sw]; rw [List.getElem_set_self]
          have hswo : ∀ j (hj : j < m + 1), j ≠ 0 → j ≠ k →
              c_sw[j]'(by clear * - hj hswl; omega) = c_perm[j]'(by clear * - hj hpl; omega) := fun j hj h0 hne => by
            dsimp only [c_sw]; rw [List.getElem_set_ne (Ne.symm hne), List.getElem_set_ne (Ne.symm h0)]
          have hsw_ms : (c_sw : Multiset ℕ) = (c_perm : Multiset ℕ) := by
            have h1 := List.swap_perm c_perm 0 k
            have hsw_eq : c_sw = c_perm.swap 0 k := by
              have h0lt : 0 < c_perm.length := by clear * - hpl; omega
              apply List.ext_getElem (by simp [c_sw, List.length_swap])
              intro j hj _
              by_cases h0 : j = 0
              · subst h0; rw [hsw0, List.getElem_swap_left]; simp [hk, hck]
              · by_cases hkj : j = k
                · subst hkj; rw [hswk, List.getElem_swap_right]; simp [h0lt, p0]
                · rw [hswo j (by clear * - hj hswl; omega) h0 hkj, List.getElem_swap_of_ne] <;> assumption
            rw [hsw_eq]; exact Multiset.coe_eq_coe.mpr h1
          have hsw_le : (∑ i : Fin (m + 1), (c_sw[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) ≤
              (∑ i : Fin (m + 1), (c_perm[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) := by
            let i0 : Fin (m + 1) := ⟨0, by omega⟩
            let ik : Fin (m + 1) := ⟨k, by clear * - hk hpl; omega⟩
            have hne0k : i0 ≠ ik := fun h => hk0 (congrArg Fin.val h).symm
            have hpair_le : (c_sw[0]'(by clear * - hswl; omega) - b0) + (c_sw[k]'(by clear * - hk hpl hswl; omega) - (b0 :: bt)[k]'(by clear * - hk hpl hbl; omega)) ≤
                (c_perm[0]'(by clear * - hpl; omega) - b0) + (c_perm[k]'hk - (b0 :: bt)[k]'(by clear * - hk hpl hbl; omega)) := by
              rw [hsw0, hswk, hck]
              have hp0_le_c0 : p0 ≤ c0 := by
                have hp0m : p0 ∈ c0 :: ct := Multiset.mem_coe.mp (by rw [← hms]; exact Multiset.mem_coe.mpr (List.getElem_mem _))
                rcases List.mem_cons.mp hp0m with rfl | htl; { exact le_rfl }; { exact hc0_ge p0 htl }
              have hbk_le_b0 : (b0 :: bt)[k]'(by clear * - hk hpl hbl; omega) ≤ b0 := by
                cases k with | zero => exact absurd rfl hk0 | succ j =>
                  simpa using hb0_ge _ (List.getElem_mem (l := bt) (n := j) (by clear * - hk hpl hbtl; omega))
              dsimp only [p0]; clear * - hp0_le_c0 hbk_le_b0; omega
            have hsplit : ∀ (f : Fin (m + 1) → ℕ), (∑ i : Fin (m + 1), f i) = f i0 + f ik + ∑ i ∈ (Finset.univ.erase i0).erase ik, f i := fun f => by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne0k.symm, Finset.mem_univ ik⟩)]; omega
            rw [hsplit, hsplit]
            have hrest_eq : ∑ i ∈ (Finset.univ.erase i0).erase ik, (c_sw[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega)) =
                ∑ i ∈ (Finset.univ.erase i0).erase ik, (c_perm[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega)) :=
              Finset.sum_congr rfl fun i hi => by
                have hne_k : i.val ≠ k := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
                have hne_0 : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi) (Fin.ext h)
                rw [hswo i.val i.isLt hne_0 hne_k]
            rw [hrest_eq]; dsimp only [i0, ik] at *; simp only [List.getElem_cons_zero] at *; clear * - hpair_le; omega
          have hsw_tl : c_sw = c0 :: c_sw.tail := by
            cases h : c_sw with
            | nil => simp [h] at hswl
            | cons a r => simp [h] at hsw0; subst hsw0; rfl
          have htl_len : c_sw.tail.length = m := by simp [hswl]
          have htl_ms : (c_sw.tail : Multiset ℕ) = (ct : Multiset ℕ) := by
            have h1 : (c_sw : Multiset ℕ) = (c0 :: ct : Multiset ℕ) := hsw_ms.trans hms
            rw [hsw_tl] at h1; exact (Multiset.cons_inj_right c0).mp (by simpa using h1)
          have hrec := ih bt ct c_sw.tail hbtl hctl htl_len hbtpw hctpw htl_ms
          have hsw_eq_sum : (∑ i : Fin (m + 1), ((c0 :: ct)[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) ≤
              (∑ i : Fin (m + 1), (c_sw[i.val]'(by omega) - (b0 :: bt)[i.val]'(by omega))) := by
            rw [hsum_cons (c0 :: ct) (b0 :: bt) hcl hbl, hsum_cons c_sw (b0 :: bt) hswl hbl, hsw0]
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have htl_idx : ∑ i : Fin m, (c_sw[i.val + 1]'(by omega) - bt[i.val]'(by omega)) =
                ∑ i : Fin m, (c_sw.tail[i.val]'(by omega) - bt[i.val]'(by omega)) :=
              Finset.sum_congr rfl fun i _ => by simp [List.getElem_tail]
            rw [htl_idx]; clear * - hrec; omega
          exact le_trans hsw_eq_sum hsw_le


private lemma s5_stage3a_tall_k2_jbM2_drop {M sr b₁ c₁ xb : ℕ}
    (b c bn cn : List S5Item) (hM4 : 4 ≤ M) (hxb3 : 3 ≤ xb) (_hb1 : 1 ≤ b₁)
    (hbl : b.length = M) (hcl : c.length = M) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hbpw : List.Pairwise (fun a x => a.deg ≥ x.deg) b)
    (hcpw : List.Pairwise (fun a x => a.deg ≥ x.deg) c)
    (hbnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) bn)
    (hcnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) cn)
    (hb_rng : ∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hb_m2 : xb + 1 ≤ (b[M - 2]'(by clear * - hM4 hbl; omega)).deg)
    (hb_last : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb)
    (hc2 : ∀ it ∈ c, 2 ≤ it.deg) (hcn2 : ∀ it ∈ cn, 2 ≤ it.deg)
    (hbn0 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg) (hcn0 : 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg)
    (hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2)
    (hc : Fin M) (hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg)
    (_hhc_max : ∀ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg →
      ((c)[p.val]'(by clear * - p hcl; omega)).deg ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg)
    (_hhc_last : ∀ j (hj : j < M), ((c)[j]'(by clear * - hj hcl; omega)).deg = ((c)[hc.val]'(by clear * - hc hcl; omega)).deg → j ≤ hc.val)
    (c0' : S5Item) (hc0'_deg : c0'.deg = ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2))
    (hbn_ms : ((b[M - 2]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (c0' ::ₘ (c : Multiset S5Item)))
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hs1n : (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2)) + c₁)
    (hs2n : (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁)
    (hover : s5DcapAll b c < sr) :
    (sr - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2)) - s5DcapAll bn cn + 1 ≤ sr - s5DcapAll b c := by
  let dpop := (b[M - 2]'(by clear * - hM4 hbl; omega)).deg
  have hdpop_rng : xb + 1 ≤ dpop ∧ dpop ≤ xb + 2 := ⟨hb_m2, (hb_rng _ (List.getElem_mem _)).2⟩
  have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => by have := (hb_rng it hit).1; clear * - this hxb3; omega
  have hbn2 : ∀ it ∈ bn, 2 ≤ it.deg := fun it hit => by
    have hm : it ∈ ((b[M - 2]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
    rw [hbn_ms] at hm; exact hb2 it (Multiset.mem_coe.mp hm)
  have hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by have := (hb_rng (b[0]'(by clear * - hM4 hbl; omega)) (List.getElem_mem _)).1; clear * - this hxb3; omega
  have hhc_ltM1 : hc.val < M - 1 := by
    by_contra hge; have heq : hc.val = M - 1 := by clear * - hc hge; omega
    have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg = xb := by simpa [heq] using hb_last
    have h2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [heq] using hc_last
    clear * - hbhc_lt h1 h2 hxb3; omega
  have hbhc_ge_dpop : dpop ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
    exact s5h_getElem_deg_le_of_le hbpw (by clear * - hhc_ltM1 ; omega) _ _
  have hD_ge : dpop + 1 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by clear * - hbhc_ge_dpop hbhc_lt; omega
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
    have hle : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
      exact s5h_getElem_deg_le_zero hcpw _ _
    clear * - hle hD_ge hdpop_rng hxb3; omega
  have hpos_old := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
  have hpos_new := s5_dcap_add_pos_diff bn cn (by clear * - hM4; omega) hbnl hcnl hbn2 hcn2 hbn0 hcn0
  have hsc_old : (c.map S5Item.deg).sum - 2 * M = 1 + sr + b₁ := by clear * - hs1 hs2 hM4; omega
  have hsc_new : (cn.map S5Item.deg).sum - 2 * (M - 1) = 1 + (sr - (dpop - 2)) + b₁ := by clear * - hs1n hs2n hM4; omega
  rw [hsc_old] at hpos_old; rw [hsc_new] at hpos_new
  -- Determine exact degrees of bn: bn[i] = b[i] for i < M - 2, bn[M - 2] = xb.
  have hbn_deg : ∀ i (hi : i < M - 1),
      (bn[i]'(by clear * - hi hbnl; omega)).deg =
        if hlt : i < M - 2 then (b[i]'(by clear * - hlt hbl; omega)).deg else xb := by
    let target : List ℕ := (b.take (M - 2)).map S5Item.deg ++ [xb]
    have htl : target.length = M - 1 := by simp [target, hbl]; clear * - hM4; omega
    have htpw : List.Pairwise (· ≥ ·) target := by
      dsimp only [target]; rw [List.pairwise_append]
      refine ⟨List.pairwise_map.mpr (hbpw.sublist (List.take_sublist _ _)), List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact (hb_rng a (List.mem_of_mem_take ha)).1
    have hb_eq_split : b = b.take (M - 2) ++ [b[M - 2]'(by clear * - hM4 hbl; omega), b[M - 1]'(by clear * - hM4 hbl; omega)] := by
      apply List.ext_getElem (by simp [hbl]; clear * - hM4; omega)
      intro i hi _
      by_cases h1 : i < M - 2
      · rw [List.getElem_append_left (by simp [hbl]; exact h1), List.getElem_take]
      · rw [List.getElem_append_right (by simp [hbl]; clear * - h1; omega)]
        simp only [List.length_take, hbl, show min (M - 2) M = M - 2 by clear * - hM4; omega]
        by_cases h2 : i = M - 2
        · subst h2; simp
        · have h3 : i = M - 1 := by clear * - hi hbl h1 h2; omega
          subst h3; simp [show M - 1 - (M - 2) = 1 by clear * - hM4; omega]
    have hms_eq : ((bn.map S5Item.deg : List ℕ) : Multiset ℕ) = (target : Multiset ℕ) := by
      have h1 := congrArg (Multiset.map S5Item.deg) hbn_ms
      simp only [Multiset.map_cons, Multiset.map_coe] at h1
      have h2 : ((b.map S5Item.deg : List ℕ) : Multiset ℕ) = dpop ::ₘ (target : Multiset ℕ) := by
        conv_lhs => rw [hb_eq_split]
        dsimp only [target, dpop]
        simp only [List.map_append, List.map_cons, List.map_nil, hb_last, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        ac_rfl
      rw [h2] at h1; exact (Multiset.cons_inj_right _).mp h1
    have hbn_eq := s5h_sorted_eq_of_ms (List.pairwise_map.mpr hbnpw) htpw hms_eq
    intro i hi
    have hget := congrArg (fun L : List ℕ => L[i]?) hbn_eq
    rw [List.getElem?_eq_getElem (by simp [hbnl]; exact hi), List.getElem?_eq_getElem (by rw [htl]; exact hi)] at hget
    injection hget with heq; rw [List.getElem_map] at heq; rw [heq]
    dsimp only [target]
    by_cases hlt : i < M - 2
    · rw [dif_pos hlt, List.getElem_append_left (by simp [hbl]; exact hlt),
        List.getElem_map, List.getElem_take]
    · rw [dif_neg hlt, List.getElem_append_right (by simp [hbl]; clear * - hlt; omega)]
      simp [hbl, show i - (M - 2) = 0 by clear * - hi hlt; omega]
  have hfrom_perm : ∀ (c_perm : List ℕ) (hpl : c_perm.length = M - 1)
      (hpms : (c_perm : Multiset ℕ) = ((cn.map S5Item.deg : List ℕ) : Multiset ℕ))
      (hdrop_sum : (∑ i : Fin (M - 1), (c_perm[i.val]'(by clear * - i hpl; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + 1 ≤
        ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg)),
      (sr - (dpop - 2)) - s5DcapAll bn cn + 1 ≤ sr - s5DcapAll b c := fun c_perm hpl hpms hdrop_sum => by
    have hrearr := s5_sorted_pos_diff_le (M - 1) (bn.map S5Item.deg) (cn.map S5Item.deg) c_perm
      (by simp [hbnl]) (by simp [hcnl]) hpl (List.pairwise_map.mpr hbnpw) (List.pairwise_map.mpr hcnpw) hpms
    have hle1 : (∑ i : Fin (M - 1), ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) ≤
        ∑ i : Fin (M - 1), (c_perm[i.val]'(by clear * - i hpl; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg) := by
      simpa only [List.getElem_map] using hrearr
    clear * - hpos_old hpos_new hle1 hdrop_sum hover; omega
  -- Construct c_sh = (c.take hc ++ (c.drop (hc+1)).take (M-2-hc) ++ [c0']).map deg (length M-1)
  let c_sh_items : List S5Item := c.take hc.val ++ (c.drop (hc.val + 1)).take (M - 2 - hc.val) ++ [c0']
  have hcsh_len : c_sh_items.length = M - 1 := by
    simp [c_sh_items, hcl, 
      show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]
    clear * - hhc_ltM1 hM4; omega
  have hcsh_ms : (c_sh_items : Multiset S5Item) = (cn : Multiset S5Item) := by
    have hsplit_c : (c : Multiset S5Item) =
        ((c.take hc.val ++ (c.drop (hc.val + 1)).take (M - 2 - hc.val) : List S5Item) : Multiset S5Item) +
        (((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ ((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ 0) := by
      have hc_eq : c = c.take hc.val ++ [(c)[hc.val]'(by clear * - hc hcl; omega)] ++
          (c.drop (hc.val + 1)).take (M - 2 - hc.val) ++ [(c)[M - 1]'(by clear * - hM4 hcl; omega)] := by
        apply List.ext_getElem (by
          simp [hcl, 
            show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]
          clear * - hhc_ltM1 hM4; omega)
        intro i hi _
        by_cases h1 : i < hc.val
        · rw [List.getElem_append_left (by simp [hcl]; clear * - h1 hhc_ltM1 hM4; omega),
            List.getElem_append_left (by simp [hcl]; clear * - h1 hc; omega),
            List.getElem_append_left (by simp [hcl]; exact h1),
            List.getElem_take]
        · by_cases h2 : i = hc.val
          · subst h2
            rw [List.getElem_append_left (by simp [hcl]; clear * - hhc_ltM1 hM4; omega),
              List.getElem_append_left (by simp [hcl]),
              List.getElem_append_right (by simp [hcl])]
            simp [hcl]
          · by_cases h3 : i < M - 1
            · rw [List.getElem_append_left (by simp [hcl, 
                show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h3 hhc_ltM1 hM4; omega),
                List.getElem_append_right (by simp [hcl]; clear * - h1 h2; omega)]
              simp [List.getElem_take, List.getElem_drop, hcl, 
                show hc.val + 1 + (i - (hc.val + 1)) = i by clear * - h1 h2; omega]
            · have hm1 : i = M - 1 := by clear * - hi hcl h3; omega
              subst hm1
              rw [List.getElem_append_right (by simp [hcl, 
                show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - hhc_ltM1 hM4; omega)]
              simp [hcl, 
                show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega,
                show M - 1 - (hc.val + 1 + (M - 2 - hc.val)) = 0 by clear * - hhc_ltM1 hM4; omega]
      conv_lhs => rw [hc_eq]
      simp only [List.append_assoc, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
      ac_rfl
    have h1 := hcn_ms; rw [hsplit_c] at h1
    have h2 : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
        (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (c_sh_items : Multiset S5Item)) := by
      rw [h1]; dsimp only [c_sh_items]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
      ac_rfl
    exact ((Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h2)).symm
  have hcsh_get : ∀ i (hi : i < M - 1),
      (c_sh_items[i]'(by clear * - hi hcsh_len; omega)).deg =
        if i < hc.val then ((c)[i]'(by clear * - hi hcl; omega)).deg
        else if i < M - 2 then ((c)[i + 1]'(by clear * - hi hcl; omega)).deg
        else c0'.deg := fun i hi => by
    dsimp only [c_sh_items]
    by_cases h1 : i < hc.val
    · rw [if_pos h1, List.getElem_append_left (by simp [hcl, 
        show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h1 hhc_ltM1 hM4; omega),
        List.getElem_append_left (by simp [hcl]; exact h1), List.getElem_take]
    · by_cases h2 : i < M - 2
      · rw [if_neg h1, if_pos h2, List.getElem_append_left (by simp [hcl, 
          show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h2 hhc_ltM1 hM4; omega),
          List.getElem_append_right (by simp [hcl]; clear * - h1; omega)]
        simp [List.getElem_take, List.getElem_drop, hcl, 
          show hc.val + 1 + (i - hc.val) = i + 1 by clear * - h1; omega]
      · rw [if_neg h1, if_neg h2, List.getElem_append_right (by simp [hcl, 
          show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]; clear * - h2 hhc_ltM1 hM4; omega)]
        simp [hcl, 
          show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega,
          show i - (hc.val + (M - 2 - hc.val)) = 0 by clear * - hi h2 hhc_ltM1 hM4; omega]
  by_cases hspec : xb = 3 ∧ dpop = 4 ∧ (b[hc.val]'(by clear * - hc hbl; omega)).deg = 5 ∧
      (∀ j (hj : j < M), (b[j]'(by clear * - hj hbl; omega)).deg = 4 → ((c)[j]'(by clear * - hj hcl; omega)).deg ≤ 4)
  · -- Special case: xb = 3, dpop = 4, b[hc] = 5, and c[j] <= 4 whenever b[j] = 4.
    -- Use c_pre = c with c[hc] replaced by c0' and c[M-1] removed!
    rcases hspec with ⟨rfl, hdpop4, hbhc5, hc_le4_at4⟩
    have hc_m2_le4 : ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg ≤ 4 :=
      hc_le4_at4 (M - 2) (by clear * - hM4; omega) hdpop4
    have hchc_ge6 : 6 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by clear * - hbhc5 hbhc_lt; omega
    -- If c[hc] = 6 and c[M-2] = 4, then 2*(dcap + 1) > M + sum(b - 2) >= 2*sr + 4 contradicts hover!
    have hnot64 : ¬ (((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 6 ∧ ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg = 4) := by
      rintro ⟨hchc6, hcm2_4⟩
      have hc_ge4 : ∀ i (hi : i < M - 1), 4 ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
        have h1 := s5h_getElem_deg_le_of_le hcpw (i := i) (j := M - 2) (by clear * - hi; omega) (by clear * - hi hcl; omega) (by clear * - hM4 hcl; omega)
        clear * - h1 hcm2_4; omega
      have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
        rw [s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 hc0, ← List.sum_ofFn]
        congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
      have hsum_b : (b.map S5Item.deg).sum - M = ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 1) := by
        have h1 : (b.map S5Item.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
        have h2 : ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg =
            (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 1)) + M := by
          have := (Finset.sum_add_distrib (s := Finset.univ) (f := fun i : Fin M => (b[i.val]'(by clear * - i hbl; omega)).deg - 1) (g := fun _ => (1 : ℕ))).symm
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
          rw [this]; apply Finset.sum_congr rfl; intro i _; have := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1; clear * - this; omega
        clear * - h1 h2; omega
      have hpt : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg - 1 ≤
          2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
            (if i.val = M - 1 then 2 else 0) := fun i => by
        by_cases hm1 : i.val = M - 1
        · rw [if_pos hm1]
          have h1 : (b[i.val]'(by clear * - i hbl; omega)).deg = 3 := by simpa [hm1] using hb_last
          have h2 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 2 := by simpa [hm1] using hc_last
          rw [h1, h2]; decide
        · rw [if_neg hm1]; have hci4 := hc_ge4 i.val (by clear * - i hm1; omega)
          have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
          have hbi4 : 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := by
            have := s5h_getElem_deg_le_of_le hbpw (i := i.val) (j := M - 2) (by clear * - i hm1; omega) (by clear * - i hbl; omega) (by clear * - hM4 hbl; omega)
            dsimp only [dpop] at hdpop4; clear * - this hdpop4; omega
          clear * - hci4 hbi hbi4; omega
      have hhc_plus : (b[hc.val]'(by clear * - hc hbl; omega)).deg - 1 + 2 ≤
          2 * min ((b[hc.val]'(by clear * - hc hbl; omega)).deg - 2) (((c)[hc.val]'(by clear * - hc hcl; omega)).deg - 2) := by
        rw [hbhc5, hchc6]; decide
      have hm2_plus : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 1 + 1 ≤
          2 * min ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg - 2) := by
        dsimp only [dpop] at hdpop4; rw [hdpop4, hcm2_4]; decide
      let fm2 : Fin M := ⟨M - 2, by clear * - hM4; omega⟩
      have hne_hc_m2 : hc ≠ fm2 := fun h => by
        have hdeg := congrArg (fun k : Fin M => (b[k.val]'(by clear * - k hbl; omega)).deg) h
        dsimp only [fm2, dpop] at hdeg hdpop4; clear * - hdeg hbhc5 hdpop4; omega
      have hsum_all : (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 1)) + 3 ≤
          (∑ i : Fin M, (2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
            (if i.val = M - 1 then 2 else 0))) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hc), ← Finset.add_sum_erase _ _ (Finset.mem_univ hc),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_hc_m2.symm, Finset.mem_univ fm2⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_hc_m2.symm, Finset.mem_univ fm2⟩)]
        have hrest := Finset.sum_le_sum (s := (Finset.univ.erase hc).erase fm2) (fun i _ => hpt i)
        have hne1 : hc.val ≠ M - 1 := by clear * - hhc_ltM1; omega
        have hne2 : fm2.val ≠ M - 1 := by dsimp only [fm2]; clear * - hM4; omega
        simp only [if_neg hne1, if_neg hne2, add_zero]
        dsimp only [fm2] at hm2_plus hrest ⊢; clear * - hhc_plus hm2_plus hrest; omega
      have hsum_ite : (∑ i : Fin M, (if i.val = M - 1 then (2 : ℕ) else 0)) = 2 := by
        have h1 : ∀ i : Fin M, (if i.val = M - 1 then (2 : ℕ) else 0) = if (⟨M - 1, by clear * - hM4; omega⟩ : Fin M) = i then 2 else 0 := fun i => by
          by_cases h : i.val = M - 1; · rw [if_pos h, if_pos (Fin.ext h.symm)]
          · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
        simp_rw [h1]; rw [Finset.sum_ite_eq]; simp
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_ite, ← hzip, ← hsum_b] at hsum_all
      clear * - hsum_all hs1 hsrc hover hM4; omega
    let c_pre : List ℕ := (c.take hc.val ++ [c0'] ++ (c.drop (hc.val + 1)).take (M - 2 - hc.val)).map S5Item.deg
    have hpl : c_pre.length = M - 1 := by
      simp [c_pre, hcl, 
        show min (M - 2 - hc.val) (M - (hc.val + 1)) = M - 2 - hc.val by clear * - hhc_ltM1; omega]
      clear * - hhc_ltM1 hM4; omega
    have hpms : (c_pre : Multiset ℕ) = ((cn.map S5Item.deg : List ℕ) : Multiset ℕ) := by
      have h1 := congrArg (Multiset.map S5Item.deg) hcsh_ms
      simp only [Multiset.map_coe, c_sh_items, List.map_append, List.map_singleton] at h1
      have h1' : ((c_sh_items.map S5Item.deg : List ℕ) : Multiset ℕ) = ((cn.map S5Item.deg : List ℕ) : Multiset ℕ) := by
        simpa [Multiset.map_coe] using congrArg (Multiset.map S5Item.deg) hcsh_ms
      dsimp only [c_sh_items] at h1'
      simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero] at h1'
      dsimp only [c_pre]; simp only [List.map_append, List.map_singleton, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
      rw [← h1']; ac_rfl
    have hcpre_get : ∀ i (hi : i < M - 1), c_pre[i]'(by clear * - hi hpl; omega) =
        if i = hc.val then c0'.deg else ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
      dsimp only [c_pre]; rw [List.getElem_map]
      by_cases h1 : i < hc.val
      · rw [if_neg (by clear * - h1; omega),
          List.getElem_append_left (by simp [hcl]; clear * - h1; omega),
          List.getElem_append_left (by simp [hcl]; exact h1), List.getElem_take]
      · by_cases h2 : i = hc.val
        · rw [if_pos h2]; subst h2
          rw [List.getElem_append_left (by simp [hcl]),
            List.getElem_append_right (by simp [hcl])]
          simp [hcl]
        · rw [if_neg h2, List.getElem_append_right (by simp [hcl]; clear * - h1 h2; omega)]
          simp [List.getElem_take, List.getElem_drop, hcl, 
            show hc.val + 1 + (i - (hc.val + 1)) = i by clear * - h1 h2; omega]
    apply hfrom_perm c_pre hpl hpms
    -- Reindex Fin M = Fin (M-1) + {M-1} (term 0), then compare termwise on Fin (M-1)!
    have hsum_old_m1 : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) =
        ∑ i : Fin (M - 1), (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
      let fm1 : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm1)]
      have hm1_0 : ((c)[fm1.val]'(by clear * - fm1 hcl; omega)).deg - (b[fm1.val]'(by clear * - fm1 hbl; omega)).deg = 0 := by
        dsimp only [fm1]; rw [hc_last, hb_last]
      rw [hm1_0, Nat.zero_add]
      let emb : Fin (M - 1) ↪ Fin M := ⟨fun i => ⟨i.val, by clear * - i; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hmap : Finset.univ.map emb = Finset.univ.erase fm1 := by
        ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, emb]
        exact ⟨fun ⟨i, hi⟩ => by subst hi; intro h; have := congrArg Fin.val h; change i.val = M - 1 at this; have hi' := i.isLt; clear * - this hi'; omega,
          fun hne => ⟨⟨x.val, by have : x.val ≠ M - 1 := fun h => hne (Fin.ext h); clear * - x this; omega⟩, rfl⟩⟩
      rw [← hmap, Finset.sum_map]; rfl
    rw [hsum_old_m1]
    let fhc : Fin (M - 1) := ⟨hc.val, hhc_ltM1⟩
    let fm2 : Fin (M - 1) := ⟨M - 2, by clear * - hM4; omega⟩
    have hne_f : fhc ≠ fm2 := fun h => by
      have hv := congrArg Fin.val h; dsimp only [fhc, fm2] at hv
      have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg = (b[M - 2]'(by clear * - hM4 hbl; omega)).deg := by congr 2
      dsimp only [dpop] at hdpop4; clear * - h1 hbhc5 hdpop4; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fhc), ← Finset.add_sum_erase _ _ (Finset.mem_univ fhc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_f.symm, Finset.mem_univ fm2⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_f.symm, Finset.mem_univ fm2⟩)]
    have hrest_eq : ∑ i ∈ (Finset.univ.erase fhc).erase fm2, (c_pre[i.val]'(by clear * - i hpl; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg) =
        ∑ i ∈ (Finset.univ.erase fhc).erase fm2, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) := by
      apply Finset.sum_congr rfl; intro i hi
      have hne1 : i.val ≠ hc.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have hne2 : i.val ≠ M - 2 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [hcpre_get i.val i.isLt, if_neg hne1, hbn_deg i.val i.isLt, dif_pos (by clear * - i hne2; omega)]
    have hfhc_eq : c_pre[fhc.val]'(by clear * - fhc hpl; omega) - (bn[fhc.val]'(by clear * - fhc hbnl; omega)).deg =
        ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - 7 := by
      have hlt : fhc.val < M - 2 := by dsimp only [fhc]; have : hc.val ≠ M - 2 := fun h => hne_f (Fin.ext h); clear * - hhc_ltM1 this; omega
      rw [hcpre_get fhc.val fhc.isLt, if_pos rfl, hbn_deg fhc.val fhc.isLt, dif_pos hlt]
      dsimp only [fhc]; dsimp only [dpop] at hdpop4; rw [hc0'_deg, hdpop4, hbhc5]; clear * -; omega
    have hfm2_eq : c_pre[fm2.val]'(by clear * - fm2 hpl; omega) - (bn[fm2.val]'(by clear * - fm2 hbnl; omega)).deg =
        ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg - 3 := by
      rw [hcpre_get fm2.val fm2.isLt, if_neg (fun h => hne_f (Fin.ext h.symm)), hbn_deg fm2.val fm2.isLt, dif_neg (Nat.lt_irrefl (M - 2))]
    have hold_fhc : ((c)[fhc.val]'(by clear * - fhc hcl; omega)).deg - (b[fhc.val]'(by clear * - fhc hbl; omega)).deg =
        ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - 5 := by dsimp only [fhc]; rw [hbhc5]
    rw [hrest_eq, hfhc_eq, hfm2_eq, hold_fhc]
    by_cases hc6 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 6
    · have hcm2_le3 : ((c)[M - 2]'(by clear * - hM4 hcl; omega)).deg ≤ 3 := by
        by_contra hgt; exact hnot64 ⟨hc6, by clear * - hc_m2_le4 hgt; omega⟩
      clear * - hc6 hcm2_le3; omega
    · clear * - hchc_ge6 hc6 hc_m2_le4; omega
  · -- General case: c_sh_items.map deg drops ∑ (c - b)_+ by ≥ 1!
    apply hfrom_perm (c_sh_items.map S5Item.deg) (by simp [hcsh_len]) (by simpa using congrArg (Multiset.map S5Item.deg) hcsh_ms)
    -- Reindex ∑_{i < M} (c[i] - b[i])_+ by dropping M-1 (term 0) and splitting off hc!
    have hsum_old_eq : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) =
        (((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (b[hc.val]'(by clear * - hc hbl; omega)).deg) +
        ∑ i : Fin (M - 2), (if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
          else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) := by
      have hm1_0 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = 0 := by
        rw [hc_last, hb_last]; clear * - hxb3; omega
      let emb : Fin (M - 2) ↪ Fin M := ⟨fun i => if i.val < hc.val then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩, by
        intro a b hab; by_cases ha : a.val < hc.val <;> by_cases hb : b.val < hc.val
        · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext hab
        · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; clear * - ha hb hab; omega
        · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; clear * - ha hb hab; omega
        · simp only [ha, hb, ↓reduceIte, Fin.mk.injEq] at hab; exact Fin.ext (Nat.succ.inj hab)⟩
      let fm1 : Fin M := ⟨M - 1, by clear * - hM4; omega⟩
      have hne_hc : hc ≠ fm1 := fun h => by have := congrArg Fin.val h; dsimp only [fm1] at this; clear * - this hhc_ltM1; omega
      have hemb : ∀ i : Fin (M - 2), emb i = if i.val < hc.val then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩ := fun _ => rfl
      have hmap_eq : Finset.univ.map emb = (Finset.univ.erase fm1).erase hc := by
        ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        constructor
        · rintro ⟨i, rfl⟩; rw [hemb i]
          by_cases hi : i.val < hc.val
          · rw [if_pos hi]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; clear * - this hi; omega,
              fun h => by have := congrArg Fin.val h; simp only [fm1] at this; have hi' := i.isLt; clear * - this hi'; omega⟩
          · rw [if_neg hi]; exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; clear * - this hi; omega,
              fun h => by have := congrArg Fin.val h; simp only [fm1] at this; have hi' := i.isLt; clear * - this hi'; omega⟩
        · rintro ⟨hxhc, hxm1⟩
          have hxlt : x.val < M - 1 := by have : x.val ≠ M - 1 := fun h => hxm1 (Fin.ext h); clear * - x this; omega
          by_cases hx : x.val < hc.val
          · refine ⟨⟨x.val, by clear * - hx hhc_ltM1; omega⟩, ?_⟩; rw [hemb, if_pos hx]
          · have hxgt : hc.val < x.val := by have : x.val ≠ hc.val := fun h => hxhc (Fin.ext h); clear * - hx this; omega
            refine ⟨⟨x.val - 1, by clear * - hxlt hxgt; omega⟩, ?_⟩
            rw [hemb, if_neg (by dsimp only; clear * - hxgt; omega)]; exact Fin.ext (by dsimp only; clear * - hxgt; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm1),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_hc, Finset.mem_univ hc⟩),
        ← hmap_eq, Finset.sum_map]
      simp only [fm1, hm1_0, Nat.zero_add]; congr 1; apply Finset.sum_congr rfl; intro i _
      simp only [hemb i]; by_cases hi : i.val < hc.val <;> simp only [hi, ↓reduceIte]
    have hsum_new_eq : ∑ i : Fin (M - 1), ((c_sh_items.map S5Item.deg)[i.val]'(by simp [hcsh_len]) - (bn[i.val]'(by clear * - i hbnl; omega)).deg) =
        (c0'.deg - xb) + ∑ i : Fin (M - 2),
          ((if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) -
            (bn[i.val]'(by clear * - i hbnl; omega)).deg) := by
      let fm2 : Fin (M - 1) := ⟨M - 2, by clear * - hM4; omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fm2)]
      have hfm2 : (c_sh_items.map S5Item.deg)[M - 2]'(by simp [hcsh_len]; clear * - hM4; omega) - (bn[M - 2]'(by clear * - hM4 hbnl; omega)).deg = c0'.deg - xb := by
        rw [List.getElem_map, hcsh_get (M - 2) (by clear * - hM4; omega), if_neg (by clear * - hhc_ltM1; omega), if_neg (Nat.lt_irrefl _),
          hbn_deg (M - 2) (by clear * - hM4; omega), dif_neg (Nat.lt_irrefl _)]
      rw [show (c_sh_items.map S5Item.deg)[fm2.val]'(by simp [hcsh_len]) - (bn[fm2.val]'(by clear * - fm2 hbnl; omega)).deg = c0'.deg - xb from hfm2]
      congr 1
      let emb : Fin (M - 2) ↪ Fin (M - 1) := ⟨fun i => ⟨i.val, by clear * - i; omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hmap : Finset.univ.map emb = Finset.univ.erase fm2 := by
        ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, emb]
        exact ⟨fun ⟨i, hi⟩ => by subst hi; intro h; have := congrArg Fin.val h; change i.val = M - 2 at this; have hi' := i.isLt; clear * - this hi'; omega,
          fun hne => ⟨⟨x.val, by have : x.val ≠ M - 2 := fun h => hne (Fin.ext h); clear * - x this; omega⟩, rfl⟩⟩
      rw [← hmap, Finset.sum_map]; apply Finset.sum_congr rfl; intro i _
      change (c_sh_items.map S5Item.deg)[i.val]'(by simp [hcsh_len]; clear * - i; omega) - (bn[i.val]'(by clear * - i hbnl; omega)).deg = _
      rw [List.getElem_map, hcsh_get i.val (by clear * - i; omega)]
      by_cases hi : i.val < hc.val
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi, if_pos i.isLt]
    rw [hsum_old_eq, hsum_new_eq]
    -- Compare termwise on i : Fin (M - 2): bn[i] = b[i] >= b[i+1]!
    have hpt_le : ∀ i : Fin (M - 2),
        ((if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) -
          (bn[i.val]'(by clear * - i hbnl; omega)).deg) ≤
        (if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
          else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) := fun i => by
      rw [hbn_deg i.val (by clear * - i; omega), dif_pos i.isLt]
      by_cases hi : i.val < hc.val
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        have hge := list_pairwise_ge_getElem hbpw (i := i.val) (j := i.val + 1) (by omega) (by clear * - i hbl; omega)
        clear * - hge; omega
    by_cases hmain_drop : (c0'.deg - xb) + 1 ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (b[hc.val]'(by clear * - hc hbl; omega)).deg
    · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt_le i); clear * - hmain_drop hs; omega
    · -- Only remaining case: xb = 3, dpop = 4, b[hc] = 5, and ∃ j with b[j] = 4 and 5 <= c[j]!
      have hxb_eq3 : xb = 3 := by
        have hbr := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).2
        dsimp only [dpop] at hdpop_rng hD_ge hc0'_deg; rw [hc0'_deg] at hmain_drop; clear * - hmain_drop hbr hdpop_rng hbhc_lt hxb3; omega
      have hdpop4 : dpop = 4 := by
        have hbr := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).2
        rw [hc0'_deg] at hmain_drop; clear * - hmain_drop hbr hdpop_rng hD_ge hxb_eq3; omega
      have hbhc5 : (b[hc.val]'(by clear * - hc hbl; omega)).deg = 5 := by
        have hbr := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).2
        rw [hc0'_deg] at hmain_drop; clear * - hmain_drop hbr hdpop4 hD_ge hxb_eq3; omega
      -- Find minimal k0 with b[k0] = 4 (then hc < k0 <= M - 2, b[k0 - 1] = 5, b[k0] = 4, 5 <= c[k0]!)
      have hex4 : ∃ j : Fin M, (b[j.val]'(by clear * - j hbl; omega)).deg = 4 :=
        ⟨⟨M - 2, by clear * - hM4; omega⟩, hdpop4⟩
      have hex54 : ∃ j, ∃ hj : j < M, (b[j]'(by clear * - hj hbl; omega)).deg = 4 ∧ 5 ≤ ((c)[j]'(by clear * - hj hcl; omega)).deg := by
        by_contra hno; push Not at hno
        exact hspec ⟨hxb_eq3, hdpop4, hbhc5, fun j hj hb4 => by have h := hno j hj hb4; clear * - h; omega⟩
      rcases hex54 with ⟨j1, hj1, hbj1_4, hcj1_5⟩
      let S4 := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg = 4)
      have hS4ne : S4.Nonempty := ⟨⟨j1, hj1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj1_4⟩⟩
      let k0 := S4.min' hS4ne
      have hk0_in : k0 ∈ S4 := Finset.min'_mem S4 hS4ne
      have hbk0_4 : (b[k0.val]'(by clear * - k0 hbl; omega)).deg = 4 := (Finset.mem_filter.mp hk0_in).2
      have hk0_le_j1 : k0.val ≤ j1 := Finset.min'_le S4 ⟨j1, hj1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj1_4⟩)
      have hck0_5 : 5 ≤ ((c)[k0.val]'(by clear * - k0 hcl; omega)).deg := by
        by_cases he : k0.val = j1; · simpa [he] using hcj1_5
        · have := list_pairwise_ge_getElem hcpw (i := k0.val) (j := j1) (by clear * - hk0_le_j1 he; omega) (by clear * - hj1 hcl; omega)
          clear * - this hcj1_5; omega
      have hhc_lt_k0 : hc.val < k0.val := by
        by_contra hge
        have hle : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[k0.val]'(by clear * - k0 hbl; omega)).deg := by
          exact s5h_getElem_deg_le_of_le hbpw (by clear * - hge ; omega) _ _
        clear * - hle hbhc5 hbk0_4; omega
      have hk0_lt_m1 : k0.val < M - 1 := by
        by_contra hge; have hm1 : k0.val = M - 1 := by clear * - k0 hge; omega
        have h1 : (b[k0.val]'(by clear * - k0 hbl; omega)).deg = xb := by simpa [hm1] using hb_last
        clear * - hbk0_4 h1 hxb_eq3; omega
      have hbk0m1_5 : (b[k0.val - 1]'(by clear * - k0 hbl; omega)).deg = 5 := by
        have hhi := (hb_rng _ (List.getElem_mem (l := b) (n := k0.val - 1) (by clear * - k0 hbl; omega))).2
        have hlo := list_pairwise_ge_getElem hbpw (i := k0.val - 1) (j := k0.val) (by clear * - hhc_lt_k0; omega) (by clear * - k0 hbl; omega)
        have hne4 : (b[k0.val - 1]'(by clear * - k0 hbl; omega)).deg ≠ 4 := fun h => by
          have hle := Finset.min'_le S4 ⟨k0.val - 1, by clear * - k0; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hv : k0.val ≤ k0.val - 1 := hle; clear * - hv hhc_lt_k0; omega
        clear * - hhi hlo hne4 hbk0_4 hxb_eq3; omega
      let i0 : Fin (M - 2) := ⟨k0.val - 1, by clear * - hhc_lt_k0 hk0_lt_m1; omega⟩
      have hi0_drop : ((if i0.val < hc.val then ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg else ((c)[i0.val + 1]'(by clear * - i0 hcl; omega)).deg) -
          (bn[i0.val]'(by clear * - i0 hbnl; omega)).deg) + 1 ≤
          (if i0.val < hc.val then ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg - (b[i0.val]'(by clear * - i0 hbl; omega)).deg
            else ((c)[i0.val + 1]'(by clear * - i0 hcl; omega)).deg - (b[i0.val + 1]'(by clear * - i0 hbl; omega)).deg) := by
        have hnotlt : ¬ i0.val < hc.val := by dsimp only [i0]; clear * - hhc_lt_k0; omega
        rw [if_neg hnotlt, if_neg hnotlt, hbn_deg i0.val (by clear * - i0; omega), dif_pos i0.isLt]
        dsimp only [i0]
        have hidx : k0.val - 1 + 1 = k0.val := by clear * - hhc_lt_k0; omega
        simp only [hidx, hbk0m1_5, hbk0_4]; clear * - hck0_5; omega
      have hterm_le : c0'.deg - xb ≤ ((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
        dsimp only [dpop] at hdpop4 hD_ge; rw [hc0'_deg, hdpop4, hbhc5, hxb_eq3]; clear * - hD_ge hdpop4 hxb_eq3; omega
      have hs_lt : (∑ i : Fin (M - 2), ((if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) -
            (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + 1 ≤
          ∑ i : Fin (M - 2), (if i.val < hc.val then ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg
            else ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg - (b[i.val + 1]'(by clear * - i hbl; omega)).deg) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest := Finset.sum_le_sum (s := Finset.univ.erase i0) (fun i _ => hpt_le i)
        clear * - hi0_drop hrest; omega
      clear * - hterm_le hs_lt; omega


private lemma s5_F3A_ge5_stage3a_tall_k2_loop :
    ∀ (k_steps : ℕ) {M sr b₁ c₁ xb Dm : ℕ} (b c : List S5Item)
      (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : 3 ≤ xb) (_ : 1 ≤ Dm)
      (_ : b.length = M) (_ : c.length = M),
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, xb ≤ it.deg ∧ it.deg ≤ xb + 2) →
      (5 ≤ (b[0]'(by omega)).deg) →
      (3 ≤ ((c)[0]'(by omega)).deg) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ z ∈ c, z.deg = 2 → z.ops = []) →
      (∀ it ∈ c, it.ops ≠ [] → ((c)[0]'(by omega)).deg ≤ it.deg + xb) →
      (3 ≤ Dm → ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      sr - s5DcapAll b c ≤ (c.filter (fun z => decide (z.deg = 2))).length →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ xb + 2) ∧
        (5 ≤ (bf[0]'(by omega)).deg) ∧
        (3 ≤ (cf[0]'(by omega)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ z ∈ cf, z.deg = 2 → z.ops = []) ∧
        (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by omega)).deg ≤ it.deg + xb) ∧
        (3 ≤ Dmf → ∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
        (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k_steps; induction k_steps with
  | zero => intro M _ _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M sr b₁ c₁ xb Dm b c hMk hM3 hb1 hc1 hxb3 hDm1 hbl hcl hblex hclex hb_all hc_all
      hb_rng hb0 hc0 hb_op1 hc_ops hc_2cl hc_gap hDm_b hDm_O hs1 hs2 hsrc hsrb hub_b hk2
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, Dm, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega, hDm1,
        hblex, hclex, hb_all, hc_all, hb_rng, hb0, hc0, hb_op1, hc_ops, hc_2cl, hc_gap, hDm_b, hDm_O,
        by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hc2 : ∀ it ∈ c, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
      have hc_last : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 ∧
          ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := by
        have hpos : 0 < (c.filter (fun z => decide (z.deg = 2))).length := by clear * - hk2 hover; omega
        rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos) with ⟨z, hz⟩
        rcases List.getElem_of_mem (List.mem_filter.mp hz).1 with ⟨i, hi, rfl⟩
        have hz2 : ((c)[i]'hi).deg = 2 := by simpa using (List.mem_filter.mp hz).2
        have hm2 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 2 := by
          have hlo := hc2 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega))
          have hle : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg ≤ ((c)[i]'hi).deg := by
            exact s5h_getElem_deg_le_of_le hcpw (by clear * - hi hcl; omega) _ _
          clear * - hlo hle hz2; omega
        exact ⟨hm2, hc_2cl _ (List.getElem_mem _) hm2⟩
      have hex_lt : ∃ p : Fin M, (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg := by
        by_contra hno; push Not at hno
        have hle := s5_sr_lt_dcap_of_ge b c (by clear * - hM4; omega) hbl hcl hc2
          (by clear * - hb0; omega) hc0 hb1 hs1 hs2 (fun i hi => hno ⟨i, hi⟩)
        clear * - hle hover; omega
      let S_lt := Finset.univ.filter (fun p : Fin M => (b[p.val]'(by clear * - p hbl; omega)).deg < ((c)[p.val]'(by clear * - p hcl; omega)).deg)
      have hSne : S_lt.Nonempty := by rcases hex_lt with ⟨p, hp⟩; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      rcases Finset.exists_max_image S_lt (fun p : Fin M => ((c)[p.val]'(by clear * - p hcl; omega)).deg) hSne with ⟨p0, hp0_in, hp0_max⟩
      have hp0_lt : (b[p0.val]'(by clear * - p0 hbl; omega)).deg < ((c)[p0.val]'(by clear * - p0 hcl; omega)).deg := (Finset.mem_filter.mp hp0_in).2
      rcases s5_exists_last_deg c hcl ⟨p0, rfl⟩ with ⟨hc, hhc_deg, hhc_last⟩
      have hp0_le_hc : p0.val ≤ hc.val := hhc_last p0.val p0.isLt rfl
      have hbhc_lt : (b[hc.val]'(by clear * - hc hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
        have h1 : (b[hc.val]'(by clear * - hc hbl; omega)).deg ≤ (b[p0.val]'(by clear * - p0 hbl; omega)).deg := by
          exact s5h_getElem_deg_le_of_le hbpw (by clear * - hp0_le_hc ; omega) _ _
        rw [hhc_deg]; clear * - h1 hp0_lt; omega
      have hjc_ne : M - 1 ≠ hc.val := fun h => by
        have h1 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [← h] using hc_last.1
        have h2 := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).1
        clear * - h1 h2 hbhc_lt hxb3; omega
      -- Unified step runner for jb ∈ {M - 1, M - 2}
      have hrun_jb : ∀ (jb : ℕ) (hjbM : jb < M) (hjb_pos : 1 < jb)
          (hjb_lt_hc : (b[jb]'(by clear * - hjbM hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg)
          (hjb_surv : (b[jb]'(by clear * - hjbM hbl; omega)).ops = [] ∨
            ∃ kb : Fin M, kb.val ≠ jb ∧ (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF)
          (hdrop_cb : ∀ (bn cn : List S5Item) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
              (hbnlex : List.Pairwise s5LexItems bn) (hcnlex : List.Pairwise s5LexItems cn)
              (hbn_all : ∀ it ∈ bn, it.valid true) (hcn_all : ∀ it ∈ cn, it.valid false)
              (hbn0 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg) (hcn0 : 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg)
              (hbn_ms : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
              (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
                (⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2),
                  S5Op.pairC (b[jb]'(by clear * - hjbM hbl; omega)).deg 2 (b[jb]'(by clear * - hjbM hbl; omega)).ops [] ::
                    ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩ ::ₘ (c : Multiset S5Item)))
              (hs1n : (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2)) + c₁)
              (hs2n : (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁),
              (sr - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - 2)) - s5DcapAll bn cn + 1 ≤ sr - s5DcapAll b c),
          ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
            bf.length ≤ M ∧ 1 ≤ Dmf ∧
            List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
            (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
            (∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ xb + 2) ∧
            (5 ≤ (bf[0]'(by omega)).deg) ∧ (3 ≤ (cf[0]'(by omega)).deg) ∧
            (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
            (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
            (∀ z ∈ cf, z.deg = 2 → z.ops = []) ∧
            (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by omega)).deg ≤ it.deg + xb) ∧
            (3 ≤ Dmf → ∃ w ∈ bf, 3 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
            (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
            (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
            (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
            s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
            s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
            srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
            (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
            srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
            3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
            (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
        intro jb hjbM hjb_pos hjb_lt_hc hjb_surv hdrop_cb
        have hjb_ge : xb ≤ (b[jb]'(by clear * - hjbM hbl; omega)).deg := (hb_rng _ (List.getElem_mem _)).1
        have hjb_le : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ xb + 2 := (hb_rng _ (List.getElem_mem _)).2
        have hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr := by
          have h1 := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0; omega) hc0
          have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
            rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
          have hterm0 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ s5DcapAll b c + 1 := by
            rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
          have hle0 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            exact s5h_getElem_deg_le_zero hcpw _ _
          have hle_b0 : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg :=
            list_pairwise_ge_getElem hbpw (i := 0) (j := jb) (by clear * - hjb_pos; omega) (by clear * - hjbM hbl; omega)
          clear * - hterm0 hle0 hle_b0 hjb_lt_hc hover; omega
        let bj := b[jb]'(by clear * - hjbM hbl; omega)
        let op := S5Op.pairC bj.deg 2 bj.ops []
        let c0' : S5Item := ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - (bj.deg - 2), op :: ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
        rcases s5_pk_step_pairC_host (jb := jb) (hc := hc.val) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
            hjbM hc.isLt (by clear * - hM4; omega) hjc_ne
            ⟨0, by clear * - hM4; omega, by clear * - hjb_pos; omega, by clear * - hb0; omega⟩
            (Or.inl (by rw [hc_last.1]; clear * - hjb_lt_hc hjb_ge hxb3; omega))
            (by rw [hc_last.1]; clear * - hjb_ge hxb3; omega)
            (by rw [hc_last.1]; clear * - hjb_lt_hc hjb_ge hxb3; omega) hsr_ge hs1 hs2 hsrc hsrb with
          ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
           hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
        have hcn_ms' : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
            (c0' ::ₘ (c : Multiset S5Item)) := by simpa [c0', op, bj, hc_last.1, hc_last.2] using hcn_ms
        have hc0'_in' : c0' ∈ cn := by simpa [c0', op, bj, hc_last.1, hc_last.2] using hc0'_in
        change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_ms
        have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
          have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
          rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
        have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
          have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[hc.val]'(by clear * - hc hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hit]
          rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
        -- b[0] survives in bn since jb >= 2!
        have hbn0_eq : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = (b[0]'(by clear * - hM4 hbl; omega)).deg := by
          have h0_mem : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
            have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
            by_cases he : b[0]'(by clear * - hM4 hbl; omega) = bj
            · have h2 : 2 ≤ b.count bj := by
                have haux : ∀ L : List S5Item, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
                  intro L; induction L with | nil => simp | cons a r ihr =>
                    simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                    by_cases h : a = bj <;> simp [h] <;> omega
                have hsum_c : b.count bj = (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj)).card := by
                  rw [Finset.card_filter, haux b, ← List.sum_ofFn]
                  congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
                rw [hsum_c]
                have hsub : ({⟨0, by clear * - hM4; omega⟩, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆
                    Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj) := by
                  intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rcases hp with rfl | rfl; { exact he }; { rfl }
                have hcard := Finset.card_le_card hsub
                rw [Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hjb_pos; omega)] at hcard; exact hcard
              simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
              exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
            · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
              have hpos : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
              exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
          have h0_ge : (b[0]'(by clear * - hM4 hbl; omega)).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
            rcases List.getElem_of_mem h0_mem with ⟨i, hi, heq⟩
            have hle : (bn[i]'hi).deg ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
              cases i with | zero => exact le_rfl | succ m =>
                exact list_pairwise_ge_getElem (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
            rw [heq] at hle; exact hle
          have h0_le : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
            rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
            rw [← heq]; cases i with | zero => exact le_rfl | succ m =>
              exact list_pairwise_ge_getElem hbpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
          clear * - h0_ge h0_le; omega
        have hbn_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ bj.dF ≤ w.dF := by
          rcases hjb_surv with hnil | ⟨kb, hne_kb, hle_kb⟩
          · exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, hbn0_3, by simp [bj, S5Item.dF, s5OpsDF, hnil]⟩
          · have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
              have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
              by_cases he : b[kb.val]'(by clear * - kb hbl; omega) = bj
              · have h2 : 2 ≤ b.count bj := by
                  have haux : ∀ L : List S5Item, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
                    intro L; induction L with | nil => simp | cons a r ihr =>
                      simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                      by_cases h : a = bj <;> simp [h] <;> omega
                  have hsum_c : b.count bj = (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj)).card := by
                    rw [Finset.card_filter, haux b, ← List.sum_ofFn]
                    congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
                  rw [hsum_c]
                  have hsub : ({kb, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆ Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj) := by
                    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rcases hp with rfl | rfl; exact he; rfl
                  have hcard := Finset.card_le_card hsub
                  rw [Finset.card_pair (by intro h; exact hne_kb (congrArg Fin.val h))] at hcard; exact hcard
                simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
                exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
              · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
                have hpos : 0 < b.count (b[kb.val]'(by clear * - kb hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
                exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
            exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, by have := (hb_rng (b[kb.val]'(by clear * - kb hbl; omega)) (List.getElem_mem _)).1; clear * - this hxb3; omega, hle_kb⟩
        rcases s5_F3A_pairC_step_inv b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
            hjbM hc.isLt (by clear * - hM4; omega) (by clear * - hjb_ge hxb3; omega) hsr_ge hDm1
            hb_op1 hc_ops (fun op hop => by simp [hc_last.2] at hop)
            (fun z hz hz2 => by exfalso; have := (hb_rng z hz).1; clear * - this hz2 hxb3; omega)
            hbn_rep hub_b hDm_O hbn_ms hcn_ms hc0'_in with
          ⟨_, _, hop_df, hc0'_O, _, hbn_op1, hcn_ops, _, hub_bn, _, hcn0_le, hDm1_O⟩
        let Dm1 := max Dm (2 + bj.u1 + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1)
        have hcj_u1 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1 = 0 := by simp [S5Item.u1, s5ItemU1, hc_last.2]
        have hbj_df_u1 : bj.dF = bj.u1 := by
          have h1 := s5Item_dF_eq_u1_add_O bj (fun op hop => by rw [hb_op1 _ (List.getElem_mem _) op hop])
          have h2 := s5Item_u1_only_O0 bj (hb_op1 _ (List.getElem_mem _)); clear * - h1 h2; omega
        have hDm1_b : 3 ≤ Dm1 → ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
          dsimp only [Dm1] at h3 ⊢
          by_cases hle : Dm ≤ 2 + bj.u1 + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1
          · rcases hbn_rep with ⟨w, hwin, hw3, hwdf⟩
            exact ⟨w, hwin, hw3, by rw [max_eq_right hle, hcj_u1]; clear * - hwdf hbj_df_u1; omega⟩
          · have hmax : max Dm (2 + bj.u1 + ((c)[M - 1]'(by clear * - hM4 hcl; omega)).u1) = Dm := max_eq_left (by clear * - hle; omega)
            rw [hmax] at h3 ⊢
            rcases hDm_b h3 with ⟨w, hwin, hw3, hwdf⟩
            by_cases hwbj : w = bj
            · rcases hbn_rep with ⟨w', hw'in, hw'3, hw'df⟩
              exact ⟨w', hw'in, hw'3, by rw [hwbj] at hwdf; clear * - hwdf hw'df; omega⟩
            · have hw_bn : w ∈ bn := by
                have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
                simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
                have hpos : 0 < b.count w := List.count_pos_iff.mpr hwin
                exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
              exact ⟨w, hw_bn, hw3, hwdf⟩
        have hc0'_ge3 : 3 ≤ c0'.deg := by dsimp only [c0', bj]; clear * - hjb_lt_hc hjb_ge hxb3; omega
        have hcn_gap : ∀ it ∈ cn, it.ops ≠ [] → (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ it.deg + xb := fun it hit hne => by
          rcases hcn_mem it hit with rfl | hin
          · -- c0'.deg = c[hc].deg - (bj.deg - 2). Either c[0].deg <= xb + 2 (so cn[0] <= xb + 2 <= 3 + xb) OR c[0].deg >= xb + 3 (so c[hc] = c[0]!)
            by_cases hc0_hi : xb + 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg
            · have hhc_eq_c0 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                have h0_lt : (b[0]'(by clear * - hM4 hbl; omega)).deg < ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                  have := (hb_rng _ (List.getElem_mem (l := b) (n := 0) (by clear * - hM4 hbl; omega))).2; clear * - this hc0_hi; omega
                have hge := hp0_max ⟨0, by clear * - hM4; omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_lt⟩)
                dsimp only at hge
                have hle : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
                  exact s5h_getElem_deg_le_zero hcpw _ _
                clear * - hge hle hhc_deg; omega
              dsimp only [c0', bj]; clear * - hcn0_le hhc_eq_c0 hjb_le; omega
            · clear * - hcn0_le hc0_hi hc0'_ge3; omega
          · exact le_trans hcn0_le (hc_gap it hin hne)
        have hk2_drop : (cn.filter (fun z => decide (z.deg = 2))).length + 1 = (c.filter (fun z => decide (z.deg = 2))).length := by
          have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2))).card) hcn_ms'
          have hch_ne2 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg ≠ 2 := by clear * - hjb_lt_hc hjb_ge hxb3; omega
          have hc0'_ne2 : c0'.deg ≠ 2 := by clear * - hc0'_ge3; omega
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq,
            hc_last.1, hch_ne2, hc0'_ne2, ↓reduceIte, Multiset.card_add, Multiset.card_singleton, zero_add] at h1
          clear * - h1; omega
        have hdrop := hdrop_cb bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0_3 hcn0_3 hbn_ms hcn_ms' hs1n hs2n
        rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hxb3
            (le_trans hDm1 (le_max_left _ _)) hbnl hcnl hbnlex hcnlex hbn_all hcn_all
            (fun it hit => hb_rng it (hbn_sub it hit)) (by rw [hbn0_eq]; exact hb0) hcn0_3
            hbn_op1 hcn_ops
            (fun z hz hz2 => by rcases hcn_mem z hz with rfl | hin; { exfalso; clear * - hc0'_ge3 hz2; omega }; { exact hc_2cl z hin hz2 })
            hcn_gap hDm1_b hDm1_O hs1n hs2n hsrcn hsrbn hub_bn (by clear * - hdrop hk2 hk2_drop; omega) with
          ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, hbf_le, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf_rng, hbf0, hcf0,
           hbf_op1, hcf_ops, hcf_2cl, hcf_gap, hDmf_b, hDmf_O, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
           hsrcf, hsrbf, hub_bf, hstopf⟩
        exact ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hDmf1, hbflex, hcflex,
          hbf_all, hcf_all, hbf_rng, hbf0, hcf0, hbf_op1, hcf_ops, hcf_2cl, hcf_gap, hDmf_b, hDmf_O,
          hs1f, hs2f, hwmf.trans hwm, hcmf.trans hcm, hdsf.trans hds, hdff.trans hdf,
          hsrcf, hsrbf, hub_bf, hstopf⟩
      by_cases hbm_surv : (b[M - 1]'(by clear * - hM4 hbl; omega)).ops = [] ∨
          ∃ kb : Fin M, kb.val ≠ M - 1 ∧ (b[M - 1]'(by clear * - hM4 hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF
      · -- Pop jb = M - 1!
        have hbm_lt : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
          have h1 : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
            exact s5h_getElem_deg_le_of_le hbpw (by clear * - hc ; omega) _ _
          clear * - h1 hbhc_lt; omega
        exact hrun_jb (M - 1) (by clear * - hM4; omega) (by clear * - hM4; omega) hbm_lt hbm_surv
          (fun bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hcn0 hbn_ms hcn_ms hs1n hs2n =>
            s5_dirty2_dcap_deficit_drop b c bn cn hM4 hxb3 hbl hcl hbnl hcnl hbpw hcpw
              (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
              (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
              (fun it hit => (hb_rng it hit).1) hc2
              (fun it hit => by
                have hm : it ∈ ((b[M - 1]'(by clear * - hM4 hbl; omega)) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
                rw [hbn_ms] at hm; exact (hb_rng it (Multiset.mem_coe.mp hm)).1)
              (fun it hit => (hcn_all it hit).1) hbn0 hcn0 hc.isLt hbhc_lt
              (fun j hj hdeg => hhc_last j hj (by rw [← hhc_deg]; exact hdeg))
              hbn_ms (by simpa [hc_last.2] using hcn_ms) hc_last.1
              (by have := (hb_rng _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))).1; clear * - hbm_lt this hxb3; omega)
              hs1 hs2 hs1n hs2n hover)
      · -- b[M-1] is strictly unique max-dF and strictly unique xb: pop jb = M - 2, keeping kb = M - 1!
        push Not at hbm_surv
        have hbm2_df_lt : (b[M - 2]'(by clear * - hM4 hbl; omega)).dF < (b[M - 1]'(by clear * - hM4 hbl; omega)).dF :=
          hbm_surv.2 ⟨M - 2, by clear * - hM4; omega⟩ (by dsimp only; clear * - hM4; omega)
        have hbm2_gt : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg < (b[M - 2]'(by clear * - hM4 hbl; omega)).deg := by
          have hrel := List.pairwise_iff_getElem.mp hblex (M - 2) (M - 1) (by clear * - hM4 hbl; omega) (by clear * - hM4 hbl; omega) (by clear * - hM4; omega)
          dsimp only [s5LexItems] at hrel; clear * - hrel hbm2_df_lt; omega
        have hbm1_ge := (hb_rng _ (List.getElem_mem (l := b) (n := M - 1) (by clear * - hM4 hbl; omega))).1
        have hbm2_le := (hb_rng _ (List.getElem_mem (l := b) (n := M - 2) (by clear * - hM4 hbl; omega))).2
        have hbm2_ge : xb + 1 ≤ (b[M - 2]'(by clear * - hM4 hbl; omega)).deg := by clear * - hbm1_ge hbm2_gt; omega
        have hbm2_lt : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg < ((c)[hc.val]'(by clear * - hc hcl; omega)).deg := by
          have hbhc_ge : (b[M - 2]'(by clear * - hM4 hbl; omega)).deg ≤ (b[hc.val]'(by clear * - hc hbl; omega)).deg := by
            by_cases hm1 : hc.val = M - 1
            · exfalso; have h1 : ((c)[hc.val]'(by clear * - hc hcl; omega)).deg = 2 := by simpa [hm1] using hc_last.1
              have h2 := (hb_rng _ (List.getElem_mem (l := b) (n := hc.val) (by clear * - hc hbl; omega))).1; clear * - hbhc_lt h1 h2 hxb3; omega
            · exact s5h_getElem_deg_le_of_le hbpw (by clear * - hc hm1 ; omega) _ _
          clear * - hbhc_ge hbhc_lt; omega
        have hbm1_eq : (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb ∨ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg = xb + 1 := by
          clear * - hbm1_ge hbm2_gt hbm2_le; omega
        have hsurv2 : (b[M - 2]'(by clear * - hM4 hbl; omega)).ops = [] ∨
            ∃ kb : Fin M, kb.val ≠ M - 2 ∧ (b[M - 2]'(by clear * - hM4 hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF :=
          Or.inr ⟨⟨M - 1, by clear * - hM4; omega⟩, by dsimp only; clear * - hM4; omega, by dsimp only; clear * - hbm2_df_lt; omega⟩
        have hxb_eff : 3 ≤ (b[M - 1]'(by clear * - hM4 hbl; omega)).deg := by clear * - hbm1_ge hxb3; omega
        exact hrun_jb (M - 2) (by clear * - hM4; omega) (by clear * - hM4; omega) hbm2_lt hsurv2
          (fun bn cn hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hcn0 hbn_ms hcn_ms hs1n hs2n =>
            s5_stage3a_tall_k2_jbM2_drop (xb := (b[M - 1]'(by clear * - hM4 hbl; omega)).deg) b c bn cn hM4 hxb_eff hb1
              hbl hcl hbnl hcnl hbpw hcpw
              (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
              (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
              (fun it hit => ⟨by rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩; exact s5h_getElem_deg_le_of_le hbpw (by clear * - hi hbl; omega) hi (by clear * - hM4 hbl; omega),
                by have := (hb_rng it hit).2; clear * - this hbm1_ge; omega⟩)
              (by clear * - hbm2_gt; omega) rfl hc2 (fun it hit => (hcn_all it hit).1) hbn0 hcn0 hc_last.1
              hc hbhc_lt (fun p hp => by rw [hhc_deg]; exact hp0_max p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))
              (fun j hj hdeg => hhc_last j hj (by rw [← hhc_deg]; exact hdeg))
              ⟨((c)[hc.val]'(by clear * - hc hcl; omega)).deg - ((b[M - 2]'(by clear * - hM4 hbl; omega)).deg - 2),
                S5Op.pairC (b[M - 2]'(by clear * - hM4 hbl; omega)).deg 2 (b[M - 2]'(by clear * - hM4 hbl; omega)).ops [] ::
                  ((c)[hc.val]'(by clear * - hc hcl; omega)).ops⟩
              rfl hbn_ms hcn_ms hs1 hs2 hs1n hs2n hsrc hover)


private lemma s5_clean2_dcap_drop_ge {M jb : ℕ} (b c bn cn : List S5Item) (c0' : S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1)
    (hbpw : List.Pairwise (fun a x => a.deg ≥ x.deg) b)
    (hcpw : List.Pairwise (fun a x => a.deg ≥ x.deg) c)
    (hbnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) bn)
    (_hcnpw : List.Pairwise (fun a x => a.deg ≥ x.deg) cn)
    (hb2 : ∀ it ∈ b, 2 ≤ it.deg) (hc2 : ∀ it ∈ c, 2 ≤ it.deg)
    (hbn2 : ∀ it ∈ bn, 2 ≤ it.deg) (hcn2 : ∀ it ∈ cn, 2 ≤ it.deg)
    (hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hbn0 : 3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg)
    (hcn0 : 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg)
    (hjbM : jb < M)
    (hlt : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[jb]'(by clear * - hjbM hbl; omega)).deg)
    (hle : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hc0'_deg : c0'.deg = ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg))
    (hc0'_in : c0' ∈ cn)
    (hbn_ms : ((b[jb]'(by clear * - hjbM hbl; omega)) ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hcn_ms : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
      (c0' ::ₘ (c : Multiset S5Item))) :
    s5DcapAll bn cn + (((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ s5DcapAll b c := by
  let yc := ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg
  let db := (b[jb]'(by clear * - hjbM hbl; omega)).deg
  have hpos_old := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 hc2 hb0 hc0
  have hpos_new := s5_dcap_add_pos_diff bn cn (by clear * - hM4; omega) hbnl hcnl hbn2 hcn2 hbn0 hcn0
  have hsum_c_rel : (cn.map S5Item.deg).sum + db = (c.map S5Item.deg).sum := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    dsimp only [db, yc] at hlt hle hc0'_deg ⊢; clear * - h1 hlt hle hc0'_deg; omega
  have hsum_c_ge : 2 * M ≤ (c.map S5Item.deg).sum := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) → 2 * L.length ≤ (L.map S5Item.deg).sum := by
      intro L hL; induction L with | nil => simp | cons a r ih =>
        have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    simpa [hcl] using haux c hc2
  have hsum_cn_ge : 2 * (M - 1) ≤ (cn.map S5Item.deg).sum := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 2 ≤ it.deg) → 2 * L.length ≤ (L.map S5Item.deg).sum := by
      intro L hL; induction L with | nil => simp | cons a r ih =>
        have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    simpa [hcnl] using haux cn hcn2
  -- Find k0 < M - 1 with cn[k0] = c0', build c_perm of length M matching c.map deg!
  rcases List.getElem_of_mem hc0'_in with ⟨k0, hk0, hk0_eq⟩
  have hk0_lt : k0 < M - 1 := by clear * - hk0 hcnl; omega
  -- Exact sorted form of bn.map deg: b.map deg with index jb removed (by sorting equality)!
  have hbn_deg : ∀ i (hi : i < M - 1),
      (bn[i]'(by clear * - hi hbnl; omega)).deg =
        if hlti : i < jb then (b[i]'(by clear * - hlti hjbM hbl; omega)).deg
        else (b[i + 1]'(by clear * - hi hbl; omega)).deg := by
    let target : List ℕ := (b.take jb).map S5Item.deg ++ (b.drop (jb + 1)).map S5Item.deg
    have htl : target.length = M - 1 := by
      simp [target, hbl, show min jb M = jb by clear * - hjbM; omega]; clear * - hjbM hM4; omega
    have htpw : List.Pairwise (· ≥ ·) target := by
      dsimp only [target]; rw [← List.map_append]; apply List.pairwise_map.mpr
      have hsub : (b.take jb ++ b.drop (jb + 1)).Sublist b := by
        conv_rhs => rw [← List.take_append_drop jb b, List.drop_eq_getElem_cons (by clear * - hjbM hbl; omega)]
        exact List.Sublist.append_left (List.sublist_cons_self _ _) _
      exact hbpw.sublist hsub
    have hms_eq : ((bn.map S5Item.deg : List ℕ) : Multiset ℕ) = (target : Multiset ℕ) := by
      have h1 := congrArg (Multiset.map S5Item.deg) hbn_ms
      simp only [Multiset.map_cons, Multiset.map_coe] at h1
      have hbe : b = b.take jb ++ b[jb]'(by clear * - hjbM hbl; omega) :: b.drop (jb + 1) := by
        rw [← List.drop_eq_getElem_cons (by clear * - hjbM hbl; omega), List.take_append_drop]
      have h2 : ((b.map S5Item.deg : List ℕ) : Multiset ℕ) = db ::ₘ (target : Multiset ℕ) := by
        conv_lhs => rw [hbe]
        dsimp only [target, db]; simp only [List.map_append, List.map_cons, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        ac_rfl
      rw [h2] at h1; exact (Multiset.cons_inj_right _).mp h1
    have hbn_eq := s5h_sorted_eq_of_ms (List.pairwise_map.mpr hbnpw) htpw hms_eq
    intro i hi
    have hget := congrArg (fun L : List ℕ => L[i]?) hbn_eq
    rw [List.getElem?_eq_getElem (by simp [hbnl]; exact hi), List.getElem?_eq_getElem (by rw [htl]; exact hi)] at hget
    injection hget with heq; rw [List.getElem_map] at heq; rw [heq]; dsimp only [target]
    by_cases hlti : i < jb
    · rw [dif_pos hlti, List.getElem_append_left (by simp [hbl, show min jb M = jb by clear * - hjbM; omega]; exact hlti),
        List.getElem_map, List.getElem_take]
    · rw [dif_neg hlti, List.getElem_append_right (by simp [hbl, show min jb M = jb by clear * - hjbM; omega]; clear * - hlti; omega)]
      simp [List.getElem_drop, hbl, show min jb M = jb by clear * - hjbM; omega, show jb + 1 + (i - jb) = i + 1 by clear * - hlti; omega]
  -- Define cn_bump = (cn.map deg) with k0 bumped by (db - yc), then insert yc at position jb!
  let cn_bump : List ℕ := List.ofFn fun i : Fin (M - 1) =>
    if i.val = k0 then ((c)[0]'(by clear * - hM4 hcl; omega)).deg else (cn[i.val]'(by clear * - i hcnl; omega)).deg
  let c_perm : List ℕ := cn_bump.take jb ++ [yc] ++ cn_bump.drop jb
  have hcb_len : cn_bump.length = M - 1 := by simp [cn_bump]
  have hcp_len : c_perm.length = M := by
    simp [c_perm, hcb_len]
    by_cases h1 : jb ≤ M - 1
    · rw [min_eq_left h1]; clear * - h1 hM4; omega
    · clear * - h1 hjbM; omega
  have hcb_ms : ((c0'.deg ::ₘ (cn_bump : Multiset ℕ)) : Multiset ℕ) = (((c)[0]'(by clear * - hM4 hcl; omega)).deg ::ₘ ((cn.map S5Item.deg : List ℕ) : Multiset ℕ)) := by
    have hsplit_cn : cn.map S5Item.deg = (cn.take k0).map S5Item.deg ++ [c0'.deg] ++ (cn.drop (k0 + 1)).map S5Item.deg := by
      have h1 : cn = cn.take k0 ++ cn[k0]'hk0 :: cn.drop (k0 + 1) := by
        rw [← List.drop_eq_getElem_cons hk0, List.take_append_drop]
      conv_lhs => rw [h1, hk0_eq]
      simp [List.append_assoc]
    have hsplit_cb : cn_bump = (cn.take k0).map S5Item.deg ++ [((c)[0]'(by clear * - hM4 hcl; omega)).deg] ++ (cn.drop (k0 + 1)).map S5Item.deg := by
      apply List.ext_getElem (by simp [hcb_len, hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; clear * - hk0_lt hM4; omega)
      intro i hi _
      simp only [cn_bump, List.getElem_ofFn]
      by_cases h1 : i < k0
      · rw [if_neg (by clear * - h1; omega),
          List.getElem_append_left (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; clear * - h1; omega),
          List.getElem_append_left (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; exact h1),
          List.getElem_map, List.getElem_take]
      · by_cases h2 : i = k0
        · rw [if_pos h2]; subst i
          rw [List.getElem_append_left (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]),
            List.getElem_append_right (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega])]
          simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]
        · rw [if_neg h2, List.getElem_append_right (by simp [hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega]; clear * - h1 h2; omega)]
          simp [List.getElem_drop, hcnl, show min k0 (M - 1) = k0 by clear * - hk0_lt; omega, show k0 + 1 + (i - (k0 + 1)) = i by clear * - h1 h2; omega]
    rw [hsplit_cb, hsplit_cn]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; ac_rfl
  have hcp_ms : (c_perm : Multiset ℕ) = ((c.map S5Item.deg : List ℕ) : Multiset ℕ) := by
    have h1 := congrArg (Multiset.map S5Item.deg) hcn_ms
    simp only [Multiset.map_cons, Multiset.map_coe] at h1
    have h2 : (c_perm : Multiset ℕ) = yc ::ₘ (cn_bump : Multiset ℕ) := by
      dsimp only [c_perm]
      have h3 : cn_bump = cn_bump.take jb ++ cn_bump.drop jb := (List.take_append_drop jb cn_bump).symm
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]
      have h4' : (cn_bump.take jb : Multiset ℕ) + (cn_bump.drop jb : Multiset ℕ) = (cn_bump : Multiset ℕ) := by
        rw [Multiset.coe_add, ← h3]
      rw [← h4']; ac_rfl
    have h4 : c0'.deg ::ₘ (c_perm : Multiset ℕ) = c0'.deg ::ₘ ((c.map S5Item.deg : List ℕ) : Multiset ℕ) := by
      rw [h2, Multiset.cons_swap, hcb_ms]
      simpa [yc] using h1
    exact (Multiset.cons_inj_right _).mp h4
  have hrearr := s5_sorted_pos_diff_le M (b.map S5Item.deg) (c.map S5Item.deg) c_perm
    (by simp [hbl]) (by simp [hcl]) hcp_len (List.pairwise_map.mpr hbpw) (List.pairwise_map.mpr hcpw) hcp_ms
  have hcp_sum : ∑ i : Fin M, (c_perm[i.val]'(by clear * - i hcp_len; omega) - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
      (∑ i : Fin (M - 1), ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + (db - yc) := by
    let fjb : Fin M := ⟨jb, hjbM⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fjb)]
    have hfjb_0 : c_perm[fjb.val]'(by clear * - fjb hcp_len; omega) - (b[fjb.val]'(by clear * - fjb hbl; omega)).deg = 0 := by
      dsimp only [fjb, c_perm]
      have htk : (cn_bump.take jb).length = jb := by simp [hcb_len]; clear * - hjbM; omega
      rw [List.getElem_append_left (by simp [htk]), List.getElem_append_right (by simp [htk])]
      simp only [htk, Nat.sub_self, List.getElem_singleton]
      dsimp only [yc, db] at hlt ⊢; clear * - hlt; omega
    rw [hfjb_0, Nat.zero_add]
    let emb : Fin (M - 1) ↪ Fin M := ⟨fun i => if i.val < jb then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩, by
      intro x y hxy; by_cases hx : x.val < jb <;> by_cases hy : y.val < jb
      · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; exact Fin.ext hxy
      · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; clear * - hx hy hxy; omega
      · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; clear * - hx hy hxy; omega
      · simp only [hx, hy, ↓reduceIte, Fin.mk.injEq] at hxy; exact Fin.ext (by omega)⟩
    have hemb : ∀ i : Fin (M - 1), emb i = if i.val < jb then ⟨i.val, by clear * - i; omega⟩ else ⟨i.val + 1, by clear * - i; omega⟩ := fun _ => rfl
    have hmap : Finset.univ.map emb = Finset.univ.erase fjb := by
      ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨i, rfl⟩; rw [hemb i]; by_cases hi : i.val < jb
        · rw [if_pos hi]; intro h; have := congrArg Fin.val h; dsimp only [fjb] at this; clear * - this hi; omega
        · rw [if_neg hi]; intro h; have := congrArg Fin.val h; dsimp only [fjb] at this; clear * - this hi; omega
      · intro hne
        have hne' : x.val ≠ jb := fun h => hne (Fin.ext h)
        by_cases hx : x.val < jb
        · exact ⟨⟨x.val, by clear * - hx hjbM; omega⟩, by rw [hemb, if_pos hx]⟩
        · exact ⟨⟨x.val - 1, by clear * - x hx hne'; omega⟩, by rw [hemb, if_neg (by dsimp only; clear * - hx hne'; omega)]; exact Fin.ext (by dsimp only; clear * - hx hne'; omega)⟩
    rw [← hmap, Finset.sum_map]
    have hterm : ∀ i : Fin (M - 1),
        c_perm[(emb i).val]'(by clear * - i hcp_len; omega) - (b[(emb i).val]'(by clear * - i hbl; omega)).deg ≤
        ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg) +
          (if i.val = k0 then db - yc else 0) := fun i => by
      have htk : (cn_bump.take jb).length = jb := by simp [hcb_len]; clear * - hjbM; omega
      have hcb_i : c_perm[(emb i).val]'(by clear * - i hcp_len; omega) = cn_bump[i.val]'(by clear * - i hcb_len; omega) := by
        simp only [hemb i]; dsimp only [c_perm]
        by_cases hi : i.val < jb
        · simp only [hi, ↓reduceIte]
          rw [List.getElem_append_left (by simp [htk]; clear * - hi; omega),
            List.getElem_append_left (by simp [htk]; exact hi), List.getElem_take]
        · simp only [hi, ↓reduceIte]
          rw [List.getElem_append_right (by simp [htk]; clear * - hi; omega)]
          simp only [List.length_append, List.length_singleton, htk, List.getElem_drop]
          congr 1; clear * - hi; omega
      have hbn_i : (b[(emb i).val]'(by clear * - i hbl; omega)).deg = (bn[i.val]'(by clear * - i hbnl; omega)).deg := by
        rw [hbn_deg i.val i.isLt]; simp only [hemb i]
        by_cases hi : i.val < jb <;> simp only [hi, ↓reduceIte, ↓reduceDIte]
      rw [hcb_i, hbn_i]; dsimp only [cn_bump]; rw [List.getElem_ofFn]
      by_cases hik : i.val = k0
      · rw [if_pos hik, if_pos hik]
        have hcnk : (cn[i.val]'(by clear * - i hcnl; omega)).deg = c0'.deg := by simp only [hik, hk0_eq]
        rw [hcnk, hc0'_deg]; dsimp only [db, yc] at hlt hle ⊢; clear * - hlt hle; omega
      · rw [if_neg hik, if_neg hik, add_zero]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [Finset.sum_add_distrib] at hs
    have hite : (∑ i : Fin (M - 1), (if i.val = k0 then db - yc else 0)) = db - yc := by
      have h1 : ∀ i : Fin (M - 1), (if i.val = k0 then db - yc else 0) = if (⟨k0, hk0_lt⟩ : Fin (M - 1)) = i then db - yc else 0 := fun i => by
        by_cases h : i.val = k0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
        · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
      simp_rw [h1]; rw [Finset.sum_ite_eq]; simp
    rw [hite] at hs; exact hs
  have hrearr' : ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg) ≤
      (∑ i : Fin (M - 1), ((cn[i.val]'(by clear * - i hcnl; omega)).deg - (bn[i.val]'(by clear * - i hbnl; omega)).deg)) + (db - yc) :=
    le_trans (by simpa only [List.getElem_map] using hrearr) hcp_sum
  have hyc2 : 2 ≤ yc := hc2 _ (List.getElem_mem _)
  clear * - hpos_old hpos_new hsum_c_rel hsum_c_ge hsum_cn_ge hrearr' hlt hyc2; omega


private lemma s5_clean2_step_core {M sr b₁ c₁ Dm jb : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hDm1 : 1 ≤ Dm) (hbl : b.length = M) (hcl : c.length = M)
    (hblex : List.Pairwise s5LexItems b) (hclex : List.Pairwise s5LexItems c)
    (hb_all : ∀ it ∈ b, it.valid true) (hc_all : ∀ it ∈ c, it.valid false)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_d2 : ∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1)
    (hjbM : jb < M)
    (hkeep_b : ∃ kb, ∃ hkbM : kb < M, kb ≠ jb ∧ 3 ≤ (b[kb]'(by clear * - hkbM hbl; omega)).deg)
    (hlt : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg < (b[jb]'(by clear * - hjbM hbl; omega)).deg)
    (hle : (b[jb]'(by clear * - hjbM hbl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg)
    (hc0'_ge3 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg - ((b[jb]'(by clear * - hjbM hbl; omega)).deg - ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg))
    (hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [])
    (hjb_surv : (b[jb]'(by clear * - hjbM hbl; omega)).ops = [] ∨
      ∃ kb : Fin M, kb.val ≠ jb ∧ 3 ≤ (b[kb.val]'(by clear * - kb hbl; omega)).deg ∧
        (b[jb]'(by clear * - hjbM hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF)
    (hDm_b : 3 ≤ Dm → ∃ w ∈ b, 3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧ (4 ≤ w.deg ∨ (∀ it ∈ b, 3 ≤ it.deg)))
    (hDm_O : 3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y)
    (hsr_ge : (b[jb]'(by clear * - hjbM hbl; omega)).deg - 2 ≤ sr)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) :
    let bj := b[jb]'(by clear * - hjbM hbl; omega)
    let cm := (c)[M - 1]'(by clear * - hM4 hcl; omega)
    let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
    let op := S5Op.pairC bj.deg cm.deg bj.ops []
    let c0' : S5Item := ⟨c0.deg - (bj.deg - cm.deg), op :: c0.ops⟩
    let Dm1 := max Dm (2 + bj.u1)
    ∃ (bn cn : List S5Item) (hbnl : bn.length = M - 1) (hcnl : cn.length = M - 1),

      List.Pairwise s5LexItems bn ∧ List.Pairwise s5LexItems cn ∧
      (∀ it ∈ bn, it.valid true) ∧ (∀ it ∈ cn, it.valid false) ∧
      3 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg ∧ 3 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg ∧
      c0' ∈ cn ∧ (∀ it ∈ bn, it ∈ b) ∧ (∀ it ∈ cn, it = c0' ∨ it ∈ c) ∧
      (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) ∧
      (cm ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) ∧
      (∀ it ∈ bn, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
      (∀ it ∈ cn, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm1) ∧
      (cn[0]'(by clear * - hM4 hcnl; omega)).deg ≤ c0.deg ∧
      (3 ≤ Dm1 → ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF) ∧
      (3 ≤ Dm1 → ∃ y ∈ cn, Dm1 ≤ s5ItemO y) ∧
      (bn.map S5Item.deg).sum = (2 * (M - 1) + 1) + (sr - (bj.deg - 2)) + c₁ ∧
      (bn.map S5Item.deg).sum + b₁ = (cn.map S5Item.deg).sum + c₁ ∧
      s5ItemsWMs bn + s5ItemsBExt bn + s5ItemsBExt cn = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
      s5ItemsCMs cn + s5ItemsCExt bn + s5ItemsCExt cn = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
      (sr - (bj.deg - 2)) + s5ItemsDS bn + s5ItemsDS cn = sr + s5ItemsDS b + s5ItemsDS c ∧
      (2 * (M - 1) + 1) + s5ItemsDF bn + s5ItemsDF cn = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
      (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + c₁ ∧ (sr - (bj.deg - 2)) + 3 ≤ (M - 1) + b₁ ∧
      3 + (sr - (bj.deg - 2)) + s5ItemsDF bn ≤ (M - 1) + b₁ ∧
      s5DcapAll bn cn + (cm.deg - 2) ≤ s5DcapAll b c := by
  intro bj cm c0 op c0' Dm1
  have hcm2 : 2 ≤ cm.deg := (hc_all _ (List.getElem_mem _)).1
  have hbj3 : 3 ≤ bj.deg := by dsimp only [bj, cm] at hcm2 ⊢; clear * - hlt hcm2; omega
  have hb0_3 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg := by
    rcases hkeep_b with ⟨kb, hkbM, _, hkb3⟩
    cases kb with | zero => exact hkb3 | succ m =>
      have := list_pairwise_ge_getElem (hblex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hkbM hbl; omega)
      clear * - this hkb3; omega
  have hc0_3 : 3 ≤ c0.deg := by dsimp only [bj, c0] at hbj3 ⊢; clear * - hbj3 hle; omega
  rcases s5_pk_step_pairC_host (jb := jb) (hc := 0) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
      hjbM (by clear * - hM4; omega) (by clear * - hM4; omega) (by clear * - hM4; omega)
      hkeep_b (Or.inl hc0'_ge3) hlt (by clear * - hc0'_ge3; omega) hsr_ge hs1 hs2 hsrc hsrb with
    ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0_3, hcnlex, hcn_all, hcn0_3, hc0'_in,
     hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
  have hc0'_in' : c0' ∈ cn := by simpa [c0', op, bj, cm, c0, hcm_nil] using hc0'_in
  have hcn_ms' : (cm ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) := by
    simpa [c0', op, bj, cm, c0, hcm_nil] using hcn_ms
  change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_ms
  have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
    have hm : it ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp [hit]
    rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
  have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
    have hm : it ∈ (cm ::ₘ c0 ::ₘ (cn : Multiset S5Item)) := by simp [hit]
    rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
  have hbn_rep : ∃ w ∈ bn, 3 ≤ w.deg ∧ bj.dF ≤ w.dF := by
    rcases hjb_surv with hnil | ⟨kb, hne_kb, hkb3, hle_kb⟩
    · exact ⟨bn[0]'(by clear * - hM4 hbnl; omega), List.getElem_mem _, hbn0_3, by simp [bj, S5Item.dF, s5OpsDF, hnil]⟩
    · have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
        have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
        by_cases he : b[kb.val]'(by clear * - kb hbl; omega) = bj
        · have h2 : 2 ≤ b.count bj := by
            have haux : ∀ L : List S5Item, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
              intro L; induction L with | nil => simp | cons a r ihr =>
                simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]
                by_cases h : a = bj <;> simp [h] <;> omega
            have hsum_c : b.count bj = (Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj)).card := by
              rw [Finset.card_filter, haux b, ← List.sum_ofFn]
              congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
            rw [hsum_c]
            have hsub : ({kb, ⟨jb, hjbM⟩} : Finset (Fin M)) ⊆ Finset.univ.filter (fun p : Fin M => b[p.val]'(by clear * - p hbl; omega) = bj) := by
              intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; rcases hp with rfl | rfl; exact he; rfl
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_pair (by intro h; exact hne_kb (congrArg Fin.val h))] at hcard; exact hcard
          simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
          exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
        · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
          have hpos : 0 < b.count (b[kb.val]'(by clear * - kb hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
          exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
      exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, hkb3, hle_kb⟩
  rcases s5_F3A_pairC_step_inv b c bn cn hM4 hbl hcl hbnl hcnl hblex hclex hbnlex hcnlex
      hjbM (by clear * - hM4; omega) (by clear * - hM4; omega) hbj3 hsr_ge hDm1
      hb_op1 hc_ops (fun p hp => by simp [hcm_nil] at hp) hb_d2 hbn_rep hub_b hDm_O hbn_ms hcn_ms hc0'_in with
    ⟨_, _, _, _, _, hbn_op1, hcn_ops, _, hub_bn, _, hcn0_le, hDm1_O⟩
  have hcm_u1 : cm.u1 = 0 := by simp [S5Item.u1, s5ItemU1, cm, hcm_nil]
  have hbj_df_u1 : bj.dF = bj.u1 := by
    have h1 := s5Item_dF_eq_u1_add_O bj (fun q hq => by rw [hb_op1 _ (List.getElem_mem _) q hq])
    have h2 := s5Item_u1_only_O0 bj (hb_op1 _ (List.getElem_mem _)); clear * - h1 h2; omega
  have hDm1_eq : max Dm (2 + bj.u1 + cm.u1) = Dm1 := by dsimp only [Dm1]; rw [hcm_u1, add_zero]
  rw [hDm1_eq] at hcn_ops hDm1_O
  have hDm1_b : 3 ≤ Dm1 → ∃ w ∈ bn, 3 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
    dsimp only [Dm1] at h3 ⊢
    by_cases hle' : Dm ≤ 2 + bj.u1
    · rcases hbn_rep with ⟨w, hwin, hw3, hwdf⟩
      exact ⟨w, hwin, hw3, by rw [max_eq_right hle']; clear * - hwdf hbj_df_u1; omega⟩
    · have hmax : max Dm (2 + bj.u1) = Dm := max_eq_left (by clear * - hle'; omega)
      rw [hmax] at h3 ⊢
      rcases hDm_b h3 with ⟨w, hwin, hw3, hwdf, _⟩
      by_cases hwbj : w = bj
      · rcases hbn_rep with ⟨w', hw'in, hw'3, hw'df⟩
        exact ⟨w', hw'in, hw'3, by rw [hwbj] at hwdf; clear * - hwdf hw'df; omega⟩
      · have hw_bn : w ∈ bn := by
          have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
          simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
          have hpos : 0 < b.count w := List.count_pos_iff.mpr hwin
          exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
        exact ⟨w, hw_bn, hw3, hwdf⟩
  have hdcap_drop := s5_clean2_dcap_drop_ge b c bn cn c0' hM4 hbl hcl hbnl hcnl
    (hblex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
    (hclex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
    (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
    (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg)))
    (fun it hit => (hb_all it hit).1) (fun it hit => (hc_all it hit).1)
    (fun it hit => (hbn_all it hit).1) (fun it hit => (hcn_all it hit).1)
    hb0_3 hc0_3 hbn0_3 hcn0_3 hjbM hlt hle rfl hc0'_in' hbn_ms hcn_ms'
  exact ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn0_3, hcn0_3, hc0'_in', hbn_sub, hcn_mem,
    hbn_ms, hcn_ms', hbn_op1, hcn_ops, hcn0_le, hDm1_b, hDm1_O, hs1n, hs2n, hwm, hcm, hds, hdf,
    hsrcn, hsrbn, hub_bn, hdcap_drop⟩


private lemma s5_clean2_bj_le_b1 {M sr b₁ c₁ : ℕ} (b c bn : List S5Item) (bj wb : S5Item)
    (hcl : c.length = M) (hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg)
    (hb_op1 : ∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbn_ms : (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item))
    (hwb_in : wb ∈ bn) (hle : bj.dF ≤ wb.dF)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hub_b : 3 + sr + s5ItemsDF b ≤ M + b₁) :
    2 + bj.u1 ≤ b₁ + 1 := by
  have hcsum : 3 * M ≤ (c.map S5Item.deg).sum := by
    have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg) → 3 * L.length ≤ (L.map S5Item.deg).sum := by
      intro L hL; induction L with | nil => simp | cons a r ih =>
        have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]; clear * - ha ihr; omega
    simpa [hcl] using haux c hc_ge3
  have hbj_in : bj ∈ b := by
    have : bj ∈ (bj ::ₘ (bn : Multiset S5Item)) := by simp
    rw [hbn_ms] at this; exact Multiset.mem_coe.mp this
  have hbj_df : bj.dF = bj.u1 := by
    have h1 := s5Item_dF_eq_u1_add_O bj (fun q hq => by rw [hb_op1 bj hbj_in q hq])
    have h2 := s5Item_u1_only_O0 bj (hb_op1 bj hbj_in); clear * - h1 h2; omega
  have hsum_df : bj.dF + wb.dF ≤ s5ItemsDF b := by
    have h1 := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbn_ms
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
    have hwb_le : wb.dF ≤ (bn.map S5Item.dF).sum := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwb_in)
    dsimp only [s5ItemsDF]; clear * - h1 hwb_le; omega
  clear * - hcsum hs1 hs2 hub_b hbj_df hsum_df hle; omega


private lemma s5_fam1_yc3_sr_lt_dc_k2_of_c5 {M sr b₁ c₁ : ℕ} (b c : List S5Item)
    (hM4 : 4 ≤ M) (hbl : b.length = M) (hcl : c.length = M)
    (hbpw : List.Pairwise (fun a x => a.deg ≥ x.deg) b)
    (hcpw : List.Pairwise (fun a x => a.deg ≥ x.deg) c)
    (hb_rng : ∀ it ∈ b, 2 ≤ it.deg ∧ it.deg ≤ 5) (hb0 : 3 ≤ (b[0]'(by clear * - hM4 hbl; omega)).deg)
    (hc_ge3 : ∀ it ∈ c, 3 ≤ it.deg) (hc0_le5 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg ≤ 5)
    (hs1 : (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) :
    sr - s5DcapAll b c < (b.filter (fun z => decide (z.deg = 2))).length ∨ sr ≤ s5DcapAll b c := by
  let k2 := (b.filter (fun z => decide (z.deg = 2))).length
  have hc0 : 3 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := hc_ge3 _ (List.getElem_mem _)
  have hc_le5 : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 5 := fun i hi => by
    have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
      cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hi hcl; omega)
    clear * - h1 hc0_le5; omega
  have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    rw [s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 hc0, ← List.sum_ofFn]
    congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
  have hk2_sum : k2 = ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
    dsimp only [k2]
    have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 2))).length =
        (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
      intro L; induction L with | nil => simp | cons a r ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
        by_cases h : a.deg = 2 <;> (simp [h, ih]; try omega)
    rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
  have hsb : 1 + sr + c₁ = ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) := by
    have h1 : (b.map S5Item.deg).sum = ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
    have h2 : ∑ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg =
        (∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - 2)) + 2 * M := by
      rw [show 2 * M = ∑ _ : Fin M, (2 : ℕ) by simp [mul_comm], ← Finset.sum_add_distrib]
      congr 1; ext i; have := (hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))).1; clear * - this; omega
    clear * - hs1 h1 h2; omega
  have hsc : 1 + sr + b₁ = ∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
    have h1 : (c.map S5Item.deg).sum = ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcl]); intro i hi _; simp
    have h2 : ∑ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg =
        (∑ i : Fin M, (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) + 2 * M := by
      rw [show 2 * M = ∑ _ : Fin M, (2 : ℕ) by simp [mul_comm], ← Finset.sum_add_distrib]
      congr 1; ext i; have := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega)); clear * - this; omega
    clear * - hs1 hs2 h1 h2; omega
  by_cases hle : sr ≤ s5DcapAll b c; · exact Or.inr hle
  · left
    by_cases hcross : ∃ i : Fin M, 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3
    · rcases hcross with ⟨i0, hbi0, hci0⟩
      have hpt2 : ∀ i : Fin M,
          1 + (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) ≤
          2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
            2 * (if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0) := fun i => by
        have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        have hci5 := hc_le5 i.val i.isLt
        by_cases hle0 : i.val ≤ i0.val
        · have hbi4 : 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg := by
            by_cases he : i.val = i0.val; · simpa [he] using hbi0
            · have := list_pairwise_ge_getElem hbpw (i := i.val) (j := i0.val) (by clear * - hle0 he; omega) (by clear * - i0 hbl; omega)
              clear * - this hbi0; omega
          rw [if_neg (by clear * - hbi4; omega)]; clear * - hbi hbi4 hci3 hci5; omega
        · have hci3' : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by
            have := list_pairwise_ge_getElem hcpw (i := i0.val) (j := i.val) (by clear * - hle0; omega) (by clear * - i hcl; omega)
            clear * - this hci0 hci3; omega
          clear * - hbi hci3'; split_ifs <;> omega
      have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt2 i)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum2
      rw [← hsc, ← hzip, ← hk2_sum] at hsum2
      clear * - hsum2 hsrb hle; omega
    · push Not at hcross
      have hpt1 : ∀ i : Fin M,
          1 + ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) ≤
          2 * min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) +
            2 * (if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0) := fun i => by
        have hbi := hb_rng _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
        have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
        by_cases h4 : 4 ≤ (b[i.val]'(by clear * - i hbl; omega)).deg
        · have hci4 : 4 ≤ ((c)[i.val]'(by clear * - i hcl; omega)).deg := by have := hcross i h4; clear * - this hci3; omega
          rw [if_neg (by clear * - h4; omega)]; clear * - hbi h4 hci4; omega
        · clear * - hbi h4 hci3; split_ifs <;> omega
      have hsum1 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt1 i)
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum1
      rw [← hsb, ← hzip, ← hk2_sum] at hsum1
      clear * - hsum1 hsrc hle; omega


private lemma s5_F3A_ge5_fam1_yc3_B1_loop :
    ∀ (k_steps : ℕ) {M sr b₁ c₁ Dm : ℕ} (b c : List S5Item)
      (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁) (_ : 1 ≤ Dm)
      (_ : b.length = M) (_ : c.length = M),
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (3 ≤ (b[0]'(by omega)).deg) → ((b[0]'(by omega)).deg ≤ 5) →
      (∀ i (hi : i < M), 1 ≤ i → (b[i]'(by omega)).deg ≤ 4) →
      (∀ it ∈ c, 3 ≤ it.deg) → (4 ≤ ((c)[0]'(by omega)).deg) →
      (∀ it ∈ c, it.deg = 3 → it.ops = []) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm) →
      (∀ z ∈ b, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b.erase z, z.dF ≤ w.dF + 1) →
      (∀ it ∈ c, it.ops ≠ [] → ((c)[0]'(by omega)).deg ≤ it.deg + 2) →
      (3 ≤ Dm → Dm ≤ b₁ + 1) →
      (3 ≤ Dm → ∃ w ∈ b, 4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) →
      (3 ≤ Dm → ∃ y ∈ c, Dm ≤ s5ItemO y) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      3 + sr + s5ItemsDF b ≤ M + b₁ →
      (b.filter (fun z => decide (z.deg = 2))).length ≤ b₁ →
      ∃ (bf cf : List S5Item) (srf Dmf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
        bf.length ≤ M ∧ 1 ≤ Dmf ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (3 ≤ (bf[0]'(by omega)).deg) ∧ ((bf[0]'(by omega)).deg ≤ 5) ∧
        (∀ it ∈ cf, 3 ≤ it.deg) ∧ (4 ≤ (cf[0]'(by omega)).deg) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dmf) ∧
        (∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1) ∧
        (∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by omega)).deg ≤ it.deg + 2) ∧
        (3 ≤ Dmf → Dmf ≤ b₁ + 1) ∧
        (3 ≤ Dmf → ∃ w ∈ bf, 4 ≤ w.deg ∧ Dmf - 2 ≤ w.dF) ∧
        (3 ≤ Dmf → ∃ y ∈ cf, Dmf ≤ s5ItemO y) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        3 + srf + s5ItemsDF bf ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3) := by
  intro k_steps; induction k_steps with
  | zero => intro M _ _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M sr b₁ c₁ Dm b c hMk hM3 hb1 hc1 hDm1 hbl hcl hblex hclex hb_all hc_all hb0 hb0_5 hb1_4
      hc_ge3 hc0_4 hc_3cl hb_op1 hc_ops hb_d2 hc_gap hDm_b1 hDm_b hDm_O hs1 hs2 hsrc hsrb hub_b hk2_le_b1
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3
    · exact ⟨b, c, sr, Dm, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
        hDm1, hblex, hclex, hb_all, hc_all, hb0, hb0_5, hc_ge3, hc0_4, hb_op1, hc_ops, hb_d2, hc_gap,
        hDm_b1, hDm_b, hDm_O, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hub_b, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
      -- 1. Prove 5 <= c[0].deg (if c[0] = 4, either crossing gives sum(b-c)_+ <= 1, or no crossing gives sr + b1 = dc + k2).
      have hc0_5 : 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        by_contra hlt5
        have hc0_eq4 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 4 := by clear * - hc0_4 hlt5; omega
        have hc_le4 : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 4 := fun i hi => by
          have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hi hcl; omega)
          clear * - h1 hc0_eq4; omega
        by_cases hcross : ∃ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4
        · rcases hcross with ⟨i0, hbi0, hci0⟩
          have hpos := s5_dcap_add_pos_diff c b (by clear * - hM4; omega) hcl hbl
            (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_4; omega) hb0
          rw [s5DcapAll_sym c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_4; omega) hb0] at hpos
          have hsum_le1 : ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤ 1 := by
            obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
            rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
            have h0 : (b[0]'(by clear * - hbl; omega)).deg - ((c)[0]'(by clear * - hcl; omega)).deg ≤ 1 := by
              have h1 : (b[0]'(by clear * - hbl; omega)).deg ≤ 5 := hb0_5
              have h2 : ((c)[0]'(by clear * - hcl; omega)).deg = 4 := hc0_eq4
              clear * - h1 h2; omega
            have htl : ∑ i : Fin m, ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) = 0 := by
              apply Finset.sum_eq_zero; intro i _
              by_cases hle0 : i.val + 1 ≤ i0.val
              · have hci4 : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = 4 := by
                  have hlo : ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg := by
                    exact s5h_getElem_deg_le_of_le hcpw (by clear * - hle0 ; omega) _ _
                  have hhi := hc_le4 (i.val + 1) (by clear * - i; omega)
                  clear * - hlo hhi hci0; omega
                have hbi := hb1_4 (i.val + 1) (by clear * - i; omega) (by omega)
                clear * - hbi hci4; omega
              · have hbi3 : (b[i.val + 1]'(by clear * - i hbl; omega)).deg ≤ 3 := by
                  have := list_pairwise_ge_getElem hbpw (i := i0.val) (j := i.val + 1) (by clear * - hle0; omega) (by clear * - i hbl; omega)
                  clear * - this hbi0; omega
                have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
                clear * - hbi3 hci3; omega
            rw [htl, add_zero]; exact h0
          clear * - hpos hsum_le1 hs1 hc1 hover hM4; omega
        · push Not at hcross
          have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 (fun it hit => by have := hc_ge3 it hit; omega) hb0 (by clear * - hc0_4; omega)
          have hpt : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg ≤
              if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := fun i => by
            have hbi := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
            have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            have hci4 := hc_le4 i.val i.isLt
            have hno := hcross i
            split_ifs with h2
            · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno (by omega); clear * - this hci3 hci4; omega
              clear * - h2 hc3; omega
            · by_cases hle3 : (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3
              · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno hle3; clear * - this hci3 hci4; omega
                clear * - hbi h2 hc3; omega
              · clear * - hle3 hci4; omega
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          have hk2_eq : (b.filter (fun z => decide (z.deg = 2))).length =
              ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
            have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 2))).length =
                (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
              intro L; induction L with | nil => simp | cons a r ihr =>
                simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
            rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
          rw [← hk2_eq] at hsum
          clear * - hpos hsum hs1 hs2 hk2_le_b1 hover hM4; omega
      -- 2. Prove c[M-1].deg = 3 (if 4 <= c[M-1], sum(b-c)_+ <= 1 -> sr <= dc).
      have hcm3 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3 := by
        by_contra hne3
        have hc_ge4 : ∀ it ∈ c, 4 ≤ it.deg := fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have h4 : 4 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg := by
            have := hc_ge3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hne3; omega
          by_cases he : i = M - 1; · simpa [he] using h4
          · have := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
            clear * - this h4; omega
        have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
          cases i with
          | zero => clear * - hb0_5 hc0_5; omega
          | succ m =>
            have h1 := hb1_4 (m + 1) hi (by omega)
            have h2 := hc_ge4 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
            clear * - h1 h2; omega
        have hlt := s5_sr_lt_dcap_of_le b c (by clear * - hM4; omega) hbl hcl hb2 hb0 (by clear * - hc0_5; omega) hc1 hs1 hble
        clear * - hlt hover; omega
      have hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hc_3cl _ (List.getElem_mem _) hcm3
      -- 3. Prove 2 <= #{i >= 1 : b[i].deg = 4} (if <= 1, sum(b-c)_+ <= 1 -> sr <= dc).
      have hpos := s5_dcap_add_pos_diff c b (by clear * - hM4; omega) hcl hbl
        (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_5; omega) hb0
      rw [s5DcapAll_sym c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_5; omega) hb0] at hpos
      have hsum_ge2 : 2 ≤ ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) := by
        clear * - hpos hs1 hc1 hover hM4; omega
      have hterm_le : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤
          if 1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then 1 else 0 := fun i => by
        by_cases hi0 : i.val = 0
        · simp only [hi0]; clear * - hb0_5 hc0_5; omega
        · have hbi := hb1_4 i.val i.isLt (by clear * - hi0; omega)
          have hci := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
          clear * - hbi hci hi0; split_ifs <;> omega
      have hcard2 : 2 ≤ (Finset.univ.filter (fun i : Fin M => 1 ≤ i.val ∧ (b[i.val]'(by clear * - i hbl; omega)).deg = 4)).card := by
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm_le i)
        simp only [Finset.sum_boole, Nat.cast_id] at hs; clear * - hs hsum_ge2; omega
      rcases Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hcard2) with ⟨p1, hp1, p2, hp2, hne12⟩
      have hp1_1 : 1 ≤ p1.val := (Finset.mem_filter.mp hp1).2.1
      have hp1_4 : (b[p1.val]'(by clear * - p1 hbl; omega)).deg = 4 := (Finset.mem_filter.mp hp1).2.2
      have hp2_1 : 1 ≤ p2.val := (Finset.mem_filter.mp hp2).2.1
      have hp2_4 : (b[p2.val]'(by clear * - p2 hbl; omega)).deg = 4 := (Finset.mem_filter.mp hp2).2.2
      rcases s5_exists_last_deg b hbl ⟨p1, rfl⟩ with ⟨jb, hjb_eq, hjb_last⟩
      have hjb4 : (b[jb.val]'(by clear * - jb hbl; omega)).deg = 4 := by rw [hjb_eq, hp1_4]
      have hp1_le : p1.val ≤ jb.val := hjb_last p1.val p1.isLt rfl
      have hp2_le : p2.val ≤ jb.val := hjb_last p2.val p2.isLt (by rw [hp2_4, hp1_4])
      have hjb_ge2 : 2 ≤ jb.val := by
        have hne' : p1.val ≠ p2.val := fun h => hne12 (Fin.ext h)
        clear * - hp1_1 hp2_1 hp1_le hp2_le hne'; omega
      let kb : Fin M := ⟨jb.val - 1, by clear * - jb; omega⟩
      have hkb_pos : 1 ≤ kb.val := by dsimp only [kb]; clear * - hjb_ge2; omega
      have hkb4 : (b[kb.val]'(by clear * - kb hbl; omega)).deg = 4 := by
        have hlo : 4 ≤ (b[kb.val]'(by clear * - kb hbl; omega)).deg := by
          have := list_pairwise_ge_getElem hbpw (i := kb.val) (j := jb.val) (by dsimp only [kb]; clear * - hjb_ge2; omega) (by clear * - jb hbl; omega)
          clear * - this hjb4; omega
        have hhi := hb1_4 kb.val kb.isLt hkb_pos
        clear * - hlo hhi; omega
      have hdf_jk : (b[jb.val]'(by clear * - jb hbl; omega)).dF ≤ (b[kb.val]'(by clear * - kb hbl; omega)).dF := by
        have hrel := List.pairwise_iff_getElem.mp hblex kb.val jb.val (by clear * - kb hbl; omega) (by clear * - jb hbl; omega) (by dsimp only [kb]; clear * - hjb_ge2; omega)
        dsimp only [s5LexItems] at hrel; clear * - hrel hkb4 hjb4; omega
      have hne_jk : jb ≠ kb := fun h => by have := congrArg Fin.val h; dsimp only [kb] at this; clear * - this hjb_ge2; omega
      have hsr_ge : (b[jb.val]'(by clear * - jb hbl; omega)).deg - 2 ≤ sr := by
        have h1 := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl hb0 (by clear * - hc0_5; omega)
        have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
          rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
        have h2 : min ((b[jb.val]'(by clear * - jb hbl; omega)).deg - 2) (((c)[jb.val]'(by clear * - jb hcl; omega)).deg - 2) +
            min ((b[kb.val]'(by clear * - kb hbl; omega)).deg - 2) (((c)[kb.val]'(by clear * - kb hcl; omega)).deg - 2) ≤ s5DcapAll b c + 1 := by
          rw [hzip]; have hsub := Finset.sum_le_sum_of_subset (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2))
            (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
          rw [Finset.sum_pair hne_jk] at hsub; exact hsub
        have hcj := hc_ge3 _ (List.getElem_mem (l := c) (n := jb.val) (by clear * - jb hcl; omega))
        have hck := hc_ge3 _ (List.getElem_mem (l := c) (n := kb.val) (by clear * - kb hcl; omega))
        clear * - h2 hjb4 hkb4 hcj hck hover; omega
      let bj := b[jb.val]'(by clear * - jb hbl; omega)
      let cm := (c)[M - 1]'(by clear * - hM4 hcl; omega)
      let c0 := (c)[0]'(by clear * - hM4 hcl; omega)
      let op := S5Op.pairC bj.deg cm.deg bj.ops []
      let c0' : S5Item := ⟨c0.deg - (bj.deg - cm.deg), op :: c0.ops⟩
      let Dm1 := max Dm (2 + bj.u1)
      rcases s5_clean2_step_core (jb := jb.val) b c hM4 hDm1 hbl hcl hblex hclex hb_all hc_all hb_op1 hc_ops hb_d2
          jb.isLt ⟨kb.val, kb.isLt, fun h => hne_jk (Fin.ext h.symm), by clear * - hkb4; omega⟩
          (by rw [hcm3, hjb4]; omega) (by rw [hjb4]; clear * - hc0_5; omega)
          (by rw [hcm3, hjb4]; clear * - hc0_5; omega) hcm_nil
          (Or.inr ⟨kb, fun h => hne_jk (Fin.ext h.symm), by clear * - hkb4; omega, hdf_jk⟩)
          (fun h3 => by rcases hDm_b h3 with ⟨w, hwin, hw4, hwdf⟩; exact ⟨w, hwin, by omega, hwdf, Or.inl hw4⟩)
          hDm_O hsr_ge hs1 hs2 hsrc hsrb hub_b with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hcnlex, hbn_all, hcn_all, hbn0, hcn0, hc0'_in, hbn_sub, hcn_mem,
         hbn_ms, hcn_ms, hbn_op1, hcn_ops, hcn0_le, _, hDm1_O, hs1n, hs2n, hwm, hcm, hds, hdf,
         hsrcn, hsrbn, hub_bn, _⟩
      change (bj ::ₘ (bn : Multiset S5Item)) = (b : Multiset S5Item) at hbn_ms
      change (cm ::ₘ c0 ::ₘ (cn : Multiset S5Item)) = (c0' ::ₘ (c : Multiset S5Item)) at hcn_ms
      change c0' ∈ cn at hc0'_in
      have hkb_in : b[kb.val]'(by clear * - kb hbl; omega) ∈ bn := by
        have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[kb.val]'(by clear * - kb hbl; omega))) hbn_ms
        by_cases he : b[kb.val]'(by clear * - kb hbl; omega) = bj
        · have h2 : 2 ≤ b.count bj := by
            have haux : ∀ L : List S5Item, L.count bj = (L.map (fun x => if x = bj then 1 else 0)).sum := by
              intro L; induction L with | nil => simp | cons a r ihr =>
                simp only [List.count_cons, List.map_cons, List.sum_cons, beq_iff_eq]; by_cases h : a = bj <;> simp [h] <;> (clear * - ihr; omega)
            rw [haux b]
            have hfn : (List.ofFn (fun p : Fin M => if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0)).sum =
                ∑ p : Fin M, if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0 := by simp [List.sum_ofFn]
            rw [show List.map (fun x : S5Item => if x = bj then 1 else 0) b =
                List.ofFn (fun p : Fin M => if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0) by
              apply List.ext_getElem (by simp [hbl]); intro i hi _; simp, hfn]
            have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin M => if b[p.val]'(by clear * - p hbl; omega) = bj then 1 else 0)
              (Finset.subset_univ ({jb, kb} : Finset (Fin M)))
            rw [Finset.sum_pair hne_jk] at hsub; simp only [he, ↓reduceIte] at hsub
            have hjr : b[jb.val]'(by clear * - jb hbl; omega) = bj := rfl
            rw [if_pos hjr] at hsub; clear * - hsub; omega
          simp only [he, Multiset.count_cons_self, Multiset.coe_count] at hcnt
          exact List.count_pos_iff.mp (by rw [he]; clear * - hcnt h2; omega)
        · simp only [Multiset.count_cons_of_ne he, Multiset.coe_count] at hcnt
          have hpos : 0 < b.count (b[kb.val]'(by clear * - kb hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
          exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
      have hDm1_b1 : 3 ≤ Dm1 → Dm1 ≤ b₁ + 1 := fun h3 => by
        dsimp only [Dm1] at h3 ⊢
        have hle2 := s5_clean2_bj_le_b1 b c bn bj (b[kb.val]'(by clear * - kb hbl; omega)) hcl hc_ge3 hb_op1 hbn_ms hkb_in hdf_jk hs1 hs2 hub_b
        by_cases hle' : Dm ≤ 2 + bj.u1
        · rw [max_eq_right hle']; exact hle2
        · rw [max_eq_left (by clear * - hle'; omega)] at h3 ⊢; exact hDm_b1 h3
      have hDm1_b4 : 3 ≤ Dm1 → ∃ w ∈ bn, 4 ≤ w.deg ∧ Dm1 - 2 ≤ w.dF := fun h3 => by
        dsimp only [Dm1] at h3 ⊢
        by_cases hle' : Dm ≤ 2 + bj.u1
        · have hbj_df : bj.dF = bj.u1 := by
            have h1 := s5Item_dF_eq_u1_add_O bj (fun q hq => by rw [hb_op1 _ (List.getElem_mem _) q hq])
            have h2 := s5Item_u1_only_O0 bj (hb_op1 _ (List.getElem_mem _)); clear * - h1 h2; omega
          exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, by omega, by rw [max_eq_right hle']; dsimp only [bj] at hbj_df ⊢; clear * - hdf_jk hbj_df; omega⟩
        · rw [max_eq_left (by clear * - hle'; omega)] at h3 ⊢
          rcases hDm_b h3 with ⟨w, hwin, hw4, hwdf⟩
          by_cases hwbj : w = bj
          · exact ⟨b[kb.val]'(by clear * - kb hbl; omega), hkb_in, by omega, by rw [hwbj] at hwdf; dsimp only [bj] at hwdf; clear * - hwdf hdf_jk; omega⟩
          · have hw_bn : w ∈ bn := by
              have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
              simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
              have hpos : 0 < b.count w := List.count_pos_iff.mpr hwin
              exact List.count_pos_iff.mp (by clear * - hcnt hpos; omega)
            exact ⟨w, hw_bn, hw4, hwdf⟩
      have hbn_d2 : ∀ z ∈ bn, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bn.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
        rcases hb_d2 z (hbn_sub z hz) hz2 with h0 | ⟨w, hwin, hwle⟩
        · exact Or.inl h0
        · by_cases hwbj : w = bj
          · refine Or.inr ⟨b[kb.val]'(by clear * - kb hbl; omega), ?_, by rw [hwbj] at hwle; dsimp only [bj] at hwle; clear * - hwle hdf_jk; omega⟩
            exact (List.mem_erase_of_ne (fun h => by rw [h] at hkb4; clear * - hkb4 hz2; omega)).mpr hkb_in
          · have hcnt := congrArg (fun m : Multiset S5Item => m.count w) hbn_ms
            simp only [Multiset.count_cons_of_ne hwbj, Multiset.coe_count] at hcnt
            have hwin_er : w ∈ bn.erase z := by
              by_cases hwz : w = z
              · subst hwz
                have h2c : 2 ≤ b.count w := by
                  have h1 := List.count_erase_self (a := w) (l := b)
                  have hpos : 0 < (b.erase w).count w := List.count_pos_iff.mpr hwin; clear * - h1 hpos; omega
                exact List.count_pos_iff.mp (by rw [List.count_erase_self, hcnt]; clear * - h2c; omega)
              · exact (List.mem_erase_of_ne hwz).mpr (List.count_pos_iff.mp (by rw [hcnt]; exact List.count_pos_iff.mpr (List.mem_of_mem_erase hwin)))
            exact Or.inr ⟨w, hwin_er, hwle⟩
      have hc0'_ge4 : 4 ≤ c0'.deg := by dsimp only [c0', c0, bj, cm]; rw [hcm3, hjb4]; clear * - hc0_5; omega
      have hcn0_4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        rcases List.getElem_of_mem hc0'_in with ⟨k0, hk0, hk0_eq⟩
        have hle : (cn[k0]'hk0).deg ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
          cases k0 with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk0
        rw [hk0_eq] at hle; clear * - hle hc0'_ge4; omega
      have hk2_eq : (bn.filter (fun z => decide (z.deg = 2))).length = (b.filter (fun z => decide (z.deg = 2))).length := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2))).card) hbn_ms
        have hne2 : bj.deg ≠ 2 := by dsimp only [bj]; rw [hjb4]; omega
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hne2, ↓reduceIte, zero_add] at h1; exact h1
      have hbn0_5 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 5 := by
        rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨i, hi, heq⟩
        rw [← heq]; cases i with | zero => exact hb0_5 | succ m => have := hb1_4 (m + 1) (by clear * - hi hbl; omega) (by omega); omega
      have hbn1_4 : ∀ i (hi : i < M - 1), 1 ≤ i → (bn[i]'(by clear * - hi hbnl; omega)).deg ≤ 4 := fun i hi h1 => by
        have hbn_c5 : (bn.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
          have h1m := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (5 ≤ z.deg))).card) hbn_ms
          have hb_c5 : (b.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
            have haux : ∀ (L : List S5Item), (∀ j (hj : j < L.length), 1 ≤ j → (L[j]'hj).deg ≤ 4) →
                (L.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
              intro L hL; cases L with | nil => simp | cons a r =>
                have hr0 : (r.filter (fun z => decide (5 ≤ z.deg))).length = 0 := by
                  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                  rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                  have := hL (j + 1) (by simp; exact hj) (by omega); simp only [List.getElem_cons_succ] at this; simp; clear * - this; omega
                simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
            exact haux b (fun j hj => hb1_4 j (by rw [← hbl]; exact hj))
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, bj, hjb4, Multiset.card_add] at h1m
          clear * - h1m hb_c5; omega
        by_contra h5
        have h0ge5 : 5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by
          have := list_pairwise_ge_getElem (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := i) (by clear * - h1; omega) (by clear * - hi hbnl; omega)
          clear * - this h5; omega
        have h2c : 2 ≤ (bn.filter (fun z => decide (5 ≤ z.deg))).length := by
          have haux : ∀ L : List S5Item, (L.filter (fun z => decide (5 ≤ z.deg))).length =
              (L.map (fun z => if 5 ≤ z.deg then 1 else 0)).sum := by
            intro L; induction L with | nil => simp | cons a r ihr =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
              split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
          rw [haux bn]
          have hfn : (List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)).sum =
              ∑ p : Fin (M - 1), if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0 := by simp [List.sum_ofFn]
          rw [show List.map (fun z : S5Item => if 5 ≤ z.deg then 1 else 0) bn =
              List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0) by
            apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
          have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)
            (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
          simp only [h0ge5, show 5 ≤ (bn[i]'(by clear * - hi hbnl; omega)).deg by clear * - h5; omega, ↓reduceIte] at hsub
          clear * - hsub; omega
        clear * - h2c hbn_c5; omega
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 (le_trans hDm1 (le_max_left _ _))
          hbnl hcnl hbnlex hcnlex hbn_all hcn_all hbn0 hbn0_5 hbn1_4
          (fun it hit => by rcases hcn_mem it hit with rfl | hin; { change 3 ≤ c0'.deg; clear * - hc0'_ge4; omega }; { exact hc_ge3 it hin })
          hcn0_4
          (fun it hit h3 => by rcases hcn_mem it hit with rfl | hin; { exfalso; change c0'.deg = 3 at h3; clear * - hc0'_ge4 h3; omega }; { exact hc_3cl it hin h3 })
          hbn_op1 hcn_ops hbn_d2
          (fun it hit hne => by
            rcases hcn_mem it hit with rfl | hin
            · dsimp only [c0', c0, bj, cm]; rw [hcm3, hjb4]; clear * - hcn0_le hc0_5; omega
            · have := hc_gap it hin hne; clear * - this hcn0_le; omega)
          hDm1_b1 hDm1_b4 hDm1_O hs1n hs2n hsrcn hsrbn hub_bn (by rw [hk2_eq]; exact hk2_le_b1) with
        ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, hbf_le, hDmf1, hbflex, hcflex, hbf_all, hcf_all, hbf0, hbf0_5,
         hcf_ge3, hcf0_4, hbf_op1, hcf_ops, hbf_d2, hcf_gap, hDmf_b1, hDmf_b4, hDmf_O, hs1f, hs2f, hwmf, hcmf,
         hdsf, hdff, hsrcf, hsrbf, hub_bf, hstopf⟩
      exact ⟨bf, cf, srf, Dmf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hDmf1, hbflex, hcflex, hbf_all, hcf_all,
        hbf0, hbf0_5, hcf_ge3, hcf0_4, hbf_op1, hcf_ops, hbf_d2, hcf_gap, hDmf_b1, hDmf_b4, hDmf_O, hs1f, hs2f,
        hwmf.trans hwm, hcmf.trans hcm, hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hub_bf, hstopf⟩


private lemma s5_F3A_ge5_fam1_yc3_B2_phase1_loop :
    ∀ (k_steps : ℕ) {M sr b₁ c₁ : ℕ} (b c : List S5Item)
      (_ : M ≤ k_steps) (_ : 3 ≤ M) (_ : 1 ≤ b₁) (_ : 1 ≤ c₁)
      (_ : b.length = M) (_ : c.length = M),
      List.Pairwise s5LexItems b → List.Pairwise s5LexItems c →
      (∀ it ∈ b, it.valid true) → (∀ it ∈ c, it.valid false) →
      (∀ it ∈ b, s5OpsSym it.ops) → (∀ it ∈ c, s5OpsSym it.ops) →
      ((b[0]'(by omega)).deg = 5) →
      (∀ i (hi : i < M), 1 ≤ i → (b[i]'(by omega)).deg ≤ 4) →
      (∀ it ∈ c, 3 ≤ it.deg) → (4 ≤ ((c)[0]'(by omega)).deg) →
      (∀ it ∈ c, it.deg = 3 → it.ops = []) →
      (∀ it ∈ b, ∀ op ∈ it.ops, s5OpDF op = 1) →
      (∀ it ∈ c, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      (∀ z ∈ b, z.deg = 2 → z.dF ≤ (b[0]'(by omega)).dF + 1) →
      (b.map S5Item.deg).sum = (2 * M + 1) + sr + c₁ →
      (b.map S5Item.deg).sum + b₁ = (c.map S5Item.deg).sum + c₁ →
      sr + 3 ≤ M + c₁ → sr + 3 ≤ M + b₁ →
      5 + (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
        (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ b₁ →
      b₁ < (b.filter (fun z => decide (z.deg = 2))).length →
      ∃ (bf cf : List S5Item) (srf : ℕ) (_ : 3 ≤ bf.length) (_ : cf.length = bf.length),
        bf.length ≤ M ∧
        List.Pairwise s5LexItems bf ∧ List.Pairwise s5LexItems cf ∧
        (∀ it ∈ bf, it.valid true) ∧ (∀ it ∈ cf, it.valid false) ∧
        (∀ it ∈ bf, s5OpsSym it.ops) ∧ (∀ it ∈ cf, s5OpsSym it.ops) ∧
        ((bf[0]'(by omega)).deg = 5) ∧
        (∀ i (hi : i < bf.length), 1 ≤ i → (bf[i]'hi).deg ≤ 4) ∧
        (∀ it ∈ cf, 3 ≤ it.deg) ∧ (4 ≤ (cf[0]'(by omega)).deg) ∧
        (∀ it ∈ cf, it.deg = 3 → it.ops = []) ∧
        (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧
        (∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) ∧
        (∀ z ∈ bf, z.deg = 2 → z.dF ≤ (bf[0]'(by omega)).dF + 1) ∧
        (bf.map S5Item.deg).sum = (2 * bf.length + 1) + srf + c₁ ∧
        (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁ ∧
        s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf = s5ItemsWMs b + s5ItemsBExt b + s5ItemsBExt c ∧
        s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf = s5ItemsCMs c + s5ItemsCExt b + s5ItemsCExt c ∧
        srf + s5ItemsDS bf + s5ItemsDS cf = sr + s5ItemsDS b + s5ItemsDS c ∧
        (2 * bf.length + 1) + s5ItemsDF bf + s5ItemsDF cf = (2 * M + 1) + s5ItemsDF b + s5ItemsDF c ∧
        srf + 3 ≤ bf.length + c₁ ∧ srf + 3 ≤ bf.length + b₁ ∧
        (srf ≤ s5DcapAll bf cf ∨ bf.length = 3 ∨
          srf - s5DcapAll bf cf ≤ (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length) := by
  intro k_steps; induction k_steps with
  | zero => intro M _ _ _ _ _ hMk hM3; exfalso; clear * - hMk hM3; omega
  | succ k ih =>
    intro M sr b₁ c₁ b c hMk hM3 hb1 hc1 hbl hcl hblex hclex hb_all hc_all hb_sym hc_sym
      hb0_5 hb1_4 hc_ge3 hc0_4 hc_3cl hb_op1 hc_ops hb_d2t hs1 hs2 hsrc hsrb hdirty_le hb1_lt_k2
    by_cases hstop : sr ≤ s5DcapAll b c ∨ M = 3 ∨
        sr - s5DcapAll b c ≤ (b.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length
    · exact ⟨b, c, sr, by clear * - hM3 hbl; omega, by clear * - hbl hcl; omega, by clear * - hbl; omega,
        hblex, hclex, hb_all, hc_all, hb_sym, hc_sym, hb0_5, fun i hi => hb1_4 i (by rw [← hbl]; exact hi),
        hc_ge3, hc0_4, hc_3cl, hb_op1, hc_ops, hb_d2t, by rw [hbl]; exact hs1, hs2, rfl, rfl, rfl, by rw [hbl],
        by rw [hbl]; exact hsrc, by rw [hbl]; exact hsrb, by rw [hbl]; exact hstop⟩
    · have hM4 : 4 ≤ M := by clear * - hM3 hstop; omega
      have hover : s5DcapAll b c < sr := by clear * - hstop; omega
      have hk2c_lt : (b.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length < sr - s5DcapAll b c := by
        clear * - hstop; omega
      have hbpw := hblex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hcpw := hclex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
      have hb2 : ∀ it ∈ b, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
      have hk2_split : (b.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length +
          (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
          (b.filter (fun z => decide (z.deg = 2))).length := by
        have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length +
            (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length =
            (L.filter (fun z => decide (z.deg = 2))).length := by
          intro L; induction L with | nil => simp | cons a r ihr =>
            simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
            by_cases h2 : a.deg = 2 <;> by_cases hnil : a.ops = [] <;>
              simp only [h2, hnil, not_true_eq_false, not_false_eq_true,
                and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
        exact haux b
      -- 1. Prove 5 <= c[0].deg (if c[0] = 4, crossing gives sum(b-c)_+ <= 1, no crossing gives sr - dc = k2 - b1 < k2_clean).
      have hc0_5 : 5 ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
        by_contra hlt5
        have hc0_eq4 : ((c)[0]'(by clear * - hM4 hcl; omega)).deg = 4 := by clear * - hc0_4 hlt5; omega
        have hc_le4 : ∀ i (hi : i < M), ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ 4 := fun i hi => by
          have h1 : ((c)[i]'(by clear * - hi hcl; omega)).deg ≤ ((c)[0]'(by clear * - hM4 hcl; omega)).deg := by
            cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) (by clear * - hi hcl; omega)
          clear * - h1 hc0_eq4; omega
        by_cases hcross : ∃ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3 ∧ ((c)[i.val]'(by clear * - i hcl; omega)).deg = 4
        · rcases hcross with ⟨i0, hbi0, hci0⟩
          have hpos := s5_dcap_add_pos_diff c b (by clear * - hM4; omega) hcl hbl
            (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_4; omega) (by clear * - hb0_5; omega)
          rw [s5DcapAll_sym c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_4; omega) (by clear * - hb0_5; omega)] at hpos
          have hsum_le1 : ∑ i : Fin M, ((b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg) ≤ 1 := by
            obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
            rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
            have h0 : (b[0]'(by clear * - hbl; omega)).deg - ((c)[0]'(by clear * - hcl; omega)).deg ≤ 1 := by
              have h1 : (b[0]'(by clear * - hbl; omega)).deg = 5 := hb0_5
              have h2 : ((c)[0]'(by clear * - hcl; omega)).deg = 4 := hc0_eq4
              omega
            have htl : ∑ i : Fin m, ((b[i.val + 1]'(by clear * - i hbl; omega)).deg - ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg) = 0 := by
              apply Finset.sum_eq_zero; intro i _
              by_cases hle0 : i.val + 1 ≤ i0.val
              · have hci4 : ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg = 4 := by
                  have hlo : ((c)[i0.val]'(by clear * - i0 hcl; omega)).deg ≤ ((c)[i.val + 1]'(by clear * - i hcl; omega)).deg := by
                    exact s5h_getElem_deg_le_of_le hcpw (by clear * - hle0 ; omega) _ _
                  have hhi := hc_le4 (i.val + 1) (by clear * - i; omega)
                  clear * - hlo hhi hci0; omega
                have hbi := hb1_4 (i.val + 1) (by clear * - i; omega) (by omega)
                clear * - hbi hci4; omega
              · have hbi3 : (b[i.val + 1]'(by clear * - i hbl; omega)).deg ≤ 3 := by
                  have := list_pairwise_ge_getElem hbpw (i := i0.val) (j := i.val + 1) (by clear * - hle0; omega) (by clear * - i hbl; omega)
                  clear * - this hbi0; omega
                have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val + 1) (by clear * - i hcl; omega))
                clear * - hbi3 hci3; omega
            rw [htl, add_zero]; exact h0
          clear * - hpos hsum_le1 hs1 hc1 hover hM4; omega
        · push Not at hcross
          have hpos := s5_dcap_add_pos_diff b c (by clear * - hM4; omega) hbl hcl hb2 (fun it hit => by have := hc_ge3 it hit; omega) (by clear * - hb0_5; omega) (by clear * - hc0_4; omega)
          have hpt : ∀ i : Fin M, ((c)[i.val]'(by clear * - i hcl; omega)).deg - (b[i.val]'(by clear * - i hbl; omega)).deg ≤
              if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := fun i => by
            have hbi := hb2 _ (List.getElem_mem (l := b) (n := i.val) (by clear * - i hbl; omega))
            have hci3 := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            have hci4 := hc_le4 i.val i.isLt
            have hno := hcross i
            split_ifs with h2
            · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno (by omega); clear * - this hci3 hci4; omega
              clear * - h2 hc3; omega
            · by_cases hle3 : (b[i.val]'(by clear * - i hbl; omega)).deg ≤ 3
              · have hc3 : ((c)[i.val]'(by clear * - i hcl; omega)).deg = 3 := by have := hno hle3; clear * - this hci3 hci4; omega
                clear * - hbi h2 hc3; omega
              · clear * - hle3 hci4; omega
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
          have hk2_eq : (b.filter (fun z => decide (z.deg = 2))).length =
              ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 2 then 1 else 0 := by
            have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 2))).length =
                (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
              intro L; induction L with | nil => simp | cons a r ihr =>
                simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
            rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
          rw [← hk2_eq] at hsum
          clear * - hpos hsum hs1 hs2 hk2_split hdirty_le hk2c_lt hover hM4; omega
      -- 2. Prove c[M-1].deg = 3 (clean).
      have hcm3 : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg = 3 := by
        by_contra hne3
        have hc_ge4 : ∀ it ∈ c, 4 ≤ it.deg := fun it hit => by
          rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
          have h4 : 4 ≤ ((c)[M - 1]'(by clear * - hM4 hcl; omega)).deg := by
            have := hc_ge3 _ (List.getElem_mem (l := c) (n := M - 1) (by clear * - hM4 hcl; omega)); clear * - this hne3; omega
          by_cases he : i = M - 1; · simpa [he] using h4
          · have := list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcl; omega) (by clear * - hM4 hcl; omega)
            clear * - this h4; omega
        have hble : ∀ i (hi : i < M), (b[i]'(by clear * - hi hbl; omega)).deg ≤ ((c)[i]'(by clear * - hi hcl; omega)).deg := fun i hi => by
          cases i with
          | zero => clear * - hb0_5 hc0_5; omega
          | succ m =>
            have h1 := hb1_4 (m + 1) hi (by omega)
            have h2 := hc_ge4 _ (List.getElem_mem (l := c) (n := m + 1) (by clear * - hi hcl; omega))
            clear * - h1 h2; omega
        have hlt := s5_sr_lt_dcap_of_le b c (by clear * - hM4; omega) hbl hcl hb2 (by clear * - hb0_5; omega) (by clear * - hc0_5; omega) hc1 hs1 hble
        clear * - hlt hover; omega
      have hcm_nil : ((c)[M - 1]'(by clear * - hM4 hcl; omega)).ops = [] := hc_3cl _ (List.getElem_mem _) hcm3
      -- 3. Clean 4 exists in b: k4 >= (sr - dc) + c1 >= k2_clean + 2 > #{dirty 4}!
      have hpos := s5_dcap_add_pos_diff c b (by clear * - hM4; omega) hcl hbl
        (fun it hit => by have := hc_ge3 it hit; omega) hb2 (by clear * - hc0_5; omega) (by clear * - hb0_5; omega)
      rw [s5DcapAll_sym c b (by clear * - hM4; omega) hcl hbl (by clear * - hc0_5; omega) (by clear * - hb0_5; omega)] at hpos
      have hk4_ge : (sr - s5DcapAll b c) + c₁ ≤ (b.filter (fun z => decide (z.deg = 4))).length := by
        have hpt : ∀ i : Fin M, (b[i.val]'(by clear * - i hbl; omega)).deg - ((c)[i.val]'(by clear * - i hcl; omega)).deg ≤
            if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then 1 else 0 := fun i => by
          by_cases hi0 : i.val = 0
          · simp only [hi0, hb0_5, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte]; clear * - hb0_5 hc0_5; omega
          · have hbi := hb1_4 i.val i.isLt (by clear * - hi0; omega)
            have hci := hc_ge3 _ (List.getElem_mem (l := c) (n := i.val) (by clear * - i hcl; omega))
            clear * - hbi hci hi0; split_ifs <;> omega
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        have hk4_eq : (b.filter (fun z => decide (z.deg = 4))).length =
            ∑ i : Fin M, if (b[i.val]'(by clear * - i hbl; omega)).deg = 4 then 1 else 0 := by
          have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 4))).length =
              (L.map (fun z => if z.deg = 4 then 1 else 0)).sum := by
            intro L; induction L with | nil => simp | cons a r ihr =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
              split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
          rw [haux b, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl]); intro i hi _; simp
        rw [← hk4_eq] at hsum; clear * - hpos hsum hs1 hover hM4; omega
      have hk4_split : (b.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length +
          (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length =
          (b.filter (fun z => decide (z.deg = 4))).length := by
        have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length +
            (L.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length =
            (L.filter (fun z => decide (z.deg = 4))).length := by
          intro L; induction L with | nil => simp | cons a r ihr =>
            simp only [List.filter_cons, decide_eq_true_eq, ne_eq] at ihr ⊢
            by_cases h4 : a.deg = 4 <;> by_cases hnil : a.ops = [] <;>
              simp only [h4, hnil, not_true_eq_false, not_false_eq_true,
                and_true, and_false, ite_true, ite_false, List.length_cons] <;> (clear * - ihr; omega)
        exact haux b
      have hcl4_pos : 0 < (b.filter (fun z => decide (z.deg = 4 ∧ z.ops = []))).length := by
        clear * - hk4_ge hk4_split hk2c_lt hk2_split hdirty_le hb1_lt_k2 hc1; omega
      rcases List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hcl4_pos) with ⟨z4, hz4⟩
      have hz4_in := (List.mem_filter.mp hz4).1
      have hz4_p : z4.deg = 4 ∧ z4.ops = [] := by simpa using (List.mem_filter.mp hz4).2
      rcases List.getElem_of_mem hz4_in with ⟨jb, hjb_lt, hjb_eq⟩
      have hjbM : jb < M := by clear * - hjb_lt hbl; omega
      have hjb4 : (b[jb]'hjb_lt).deg = 4 := by rw [hjb_eq]; exact hz4_p.1
      have hjb_nil : (b[jb]'hjb_lt).ops = [] := by rw [hjb_eq]; exact hz4_p.2
      have hjb_pos : 1 ≤ jb := by
        by_contra h0; have hje : jb = 0 := by omega
        have : (b[0]'(by clear * - hM4 hbl; omega)).deg = 4 := by simpa [hje] using hjb4
        clear * - this hb0_5; omega
      have hsr_ge : (b[jb]'hjb_lt).deg - 2 ≤ sr := by
        have h1 := s5DcapAll_add_one_eq b c (by clear * - hM4; omega) hbl hcl (by clear * - hb0_5; omega) (by clear * - hc0_5; omega)
        have hzip : s5DcapAll b c + 1 = ∑ i : Fin M, min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2) := by
          rw [h1, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbl, hcl]); intro i hi _; simp
        have h0 : min ((b[0]'(by clear * - hM4 hbl; omega)).deg - 2) (((c)[0]'(by clear * - hM4 hcl; omega)).deg - 2) ≤ s5DcapAll b c + 1 := by
          rw [hzip]; exact Finset.single_le_sum (f := fun i : Fin M => min ((b[i.val]'(by clear * - i hbl; omega)).deg - 2) (((c)[i.val]'(by clear * - i hcl; omega)).deg - 2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, by clear * - hM4; omega⟩)
        rw [hjb4]; clear * - h0 hb0_5 hc0_5 hover; omega
      let c0' : S5Item := ⟨((c)[0]'(by clear * - hM4 hcl; omega)).deg - 1, S5Op.pairC 4 3 [] [] :: ((c)[0]'(by clear * - hM4 hcl; omega)).ops⟩
      rcases s5_pk_step_pairC_host (jb := jb) (hc := 0) (jc := M - 1) b c hM4 hbl hcl hb_all hc_all
          hjbM (by clear * - hM4; omega) (by clear * - hM4; omega) (by clear * - hM4; omega)
          ⟨0, by clear * - hM4; omega, by clear * - hjb_pos; omega, by clear * - hb0_5; omega⟩
          (Or.inl (by rw [hjb4, hcm3]; clear * - hc0_5; omega))
          (by rw [hjb4, hcm3]; omega) (by rw [hjb4, hcm3]; clear * - hc0_5; omega) hsr_ge hs1 hs2 hsrc hsrb with
        ⟨bn, cn, hbnl, hcnl, hbnlex, hbn_all, hbn0, hcnlex, hcn_all, hcn0, hc0'_in,
         hbn_ms, hcn_ms, hs1n, hs2n, hwm, hcm, hds, hdf, hsrcn, hsrbn⟩
      have hcn_ms' : (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) =
          (c0' ::ₘ (c : Multiset S5Item)) := by
        simpa [c0', hjb4, hcm3, hjb_nil, hcm_nil] using hcn_ms
      have hbn_sub : ∀ it ∈ bn, it ∈ b := fun it hit => by
        have hm : it ∈ ((b[jb]'hjb_lt) ::ₘ (bn : Multiset S5Item)) := by simp [hit]
        rw [hbn_ms] at hm; exact Multiset.mem_coe.mp hm
      have hcn_mem : ∀ it ∈ cn, it = c0' ∨ it ∈ c := fun it hit => by
        have hm : it ∈ (((c)[M - 1]'(by clear * - hM4 hcl; omega)) ::ₘ ((c)[0]'(by clear * - hM4 hcl; omega)) ::ₘ (cn : Multiset S5Item)) := by simp [hit]
        rw [hcn_ms'] at hm; rcases Multiset.mem_cons.mp hm with rfl | hin; exact Or.inl rfl; exact Or.inr (Multiset.mem_coe.mp hin)
      have hb0_in_bn : b[0]'(by clear * - hM4 hbl; omega) ∈ bn := by
        have hne : b[0]'(by clear * - hM4 hbl; omega) ≠ b[jb]'hjb_lt := fun h => by
          have := congrArg S5Item.deg h; rw [hb0_5, hjb4] at this; omega
        have hcnt := congrArg (fun m : Multiset S5Item => m.count (b[0]'(by clear * - hM4 hbl; omega))) hbn_ms
        simp only [Multiset.count_cons_of_ne hne, Multiset.coe_count] at hcnt
        have hpos0 : 0 < b.count (b[0]'(by clear * - hM4 hbl; omega)) := List.count_pos_iff.mpr (List.getElem_mem _)
        exact List.count_pos_iff.mp (by rw [hcnt]; exact hpos0)
      have hbn0_eq : bn[0]'(by clear * - hM4 hbnl; omega) = b[0]'(by clear * - hM4 hbl; omega) := by
        have hbn_c5 : (bn.filter (fun z => decide (z.deg = 5))).length = 1 := by
          have h1m := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 5))).card) hbn_ms
          have hb_c5 : (b.filter (fun z => decide (z.deg = 5))).length = 1 := by
            cases hbq : b with | nil => simp [hbq] at hbl; omega | cons a r =>
              have ha5 : a.deg = 5 := by simpa [hbq] using hb0_5
              have hr0 : (r.filter (fun z => decide (z.deg = 5))).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                have := hb1_4 (j + 1) (by rw [← hbl, hbq]; simp; exact hj) (by omega)
                simp [hbq] at this; simp; omega
              simp [ha5, hr0]
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, show (4 : ℕ) ≠ 5 by omega, ↓reduceIte, zero_add] at h1m
          rw [h1m, hb_c5]
        rcases List.getElem_of_mem hb0_in_bn with ⟨k0, hk0, hk0_eq⟩
        cases k0 with
        | zero => exact hk0_eq
        | succ m =>
          exfalso
          have h0_5 : (bn[0]'(by clear * - hM4 hbnl; omega)).deg = 5 := by
            have hge := list_pairwise_ge_getElem (hbnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk0
            have hle : (bn[0]'(by clear * - hM4 hbnl; omega)).deg ≤ 5 := by
              rcases List.getElem_of_mem (hbn_sub _ (List.getElem_mem (l := bn) (n := 0) (by clear * - hM4 hbnl; omega))) with ⟨j, hj, hjq⟩
              rw [← hjq]; cases j with | zero => omega | succ r => have := hb1_4 (r + 1) (by clear * - hj hbl; omega) (by omega); omega
            rw [hk0_eq, hb0_5] at hge; clear * - hge hle; omega
          have h2c : 2 ≤ (bn.filter (fun z => decide (z.deg = 5))).length := by
            have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 5))).length =
                (L.map (fun z => if z.deg = 5 then 1 else 0)).sum := by
              intro L; induction L with | nil => simp | cons a r ihr =>
                simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]; split_ifs <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
            rw [haux bn]
            have hfn : (List.ofFn (fun p : Fin (M - 1) => if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0)).sum =
                ∑ p : Fin (M - 1), if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0 := by simp [List.sum_ofFn]
            rw [show List.map (fun z : S5Item => if z.deg = 5 then 1 else 0) bn =
                List.ofFn (fun p : Fin (M - 1) => if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0) by
              apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
            have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if (bn[p.val]'(by clear * - p hbnl; omega)).deg = 5 then 1 else 0)
              (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨m + 1, by clear * - hk0 hbnl; omega⟩} : Finset (Fin (M - 1))))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hsub
            simp only [h0_5, hk0_eq, hb0_5, ↓reduceIte] at hsub; clear * - hsub; omega
          clear * - h2c hbn_c5; omega
      have hbn1_4 : ∀ i (hi : i < M - 1), 1 ≤ i → (bn[i]'(by clear * - hi hbnl; omega)).deg ≤ 4 := fun i hi h1 => by
        have hbn_c5 : (bn.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
          have h1m := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (5 ≤ z.deg))).card) hbn_ms
          have hb_c5 : (b.filter (fun z => decide (5 ≤ z.deg))).length ≤ 1 := by
            cases hbq : b with | nil => simp [hbq] at hbl; omega | cons a r =>
              have hr0 : (r.filter (fun z => decide (5 ≤ z.deg))).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro z hz
                rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
                have := hb1_4 (j + 1) (by rw [← hbl, hbq]; simp; exact hj) (by omega)
                simp [hbq] at this; simp; omega
              simp only [List.filter_cons, decide_eq_true_eq]; split_ifs <;> simp [hr0]
          simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, Multiset.card_add] at h1m
          clear * - h1m hb_c5; omega
        by_contra h5
        have h0ge5 : 5 ≤ (bn[0]'(by clear * - hM4 hbnl; omega)).deg := by rw [hbn0_eq, hb0_5]
        have h2c : 2 ≤ (bn.filter (fun z => decide (5 ≤ z.deg))).length := by
          have haux : ∀ L : List S5Item, (L.filter (fun z => decide (5 ≤ z.deg))).length =
              (L.map (fun z => if 5 ≤ z.deg then 1 else 0)).sum := by
            intro L; induction L with | nil => simp | cons a r ihr =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
              split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
          rw [haux bn]
          have hfn : (List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)).sum =
              ∑ p : Fin (M - 1), if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0 := by simp [List.sum_ofFn]
          rw [show List.map (fun z : S5Item => if 5 ≤ z.deg then 1 else 0) bn =
              List.ofFn (fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0) by
            apply List.ext_getElem (by simp [hbnl]); intro p hp _; simp, hfn]
          have hsub := Finset.sum_le_sum_of_subset (f := fun p : Fin (M - 1) => if 5 ≤ (bn[p.val]'(by clear * - p hbnl; omega)).deg then 1 else 0)
            (Finset.subset_univ ({⟨0, by clear * - hM4; omega⟩, ⟨i, hi⟩} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this h1; omega)] at hsub
          simp only [h0ge5, show 5 ≤ (bn[i]'(by clear * - hi hbnl; omega)).deg by clear * - h5; omega, ↓reduceIte] at hsub
          clear * - hsub; omega
        clear * - h2c hbn_c5; omega
      have hc0'_ge4 : 4 ≤ c0'.deg := by dsimp only [c0']; clear * - hc0_5; omega
      have hcn0_4 : 4 ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
        rcases List.getElem_of_mem (by simpa [c0', hjb4, hcm3, hjb_nil, hcm_nil] using hc0'_in : c0' ∈ cn) with ⟨k0, hk0, hk0_eq⟩
        have hle : (cn[k0]'hk0).deg ≤ (cn[0]'(by clear * - hM4 hcnl; omega)).deg := by
          cases k0 with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem (hcnlex.imp (fun {x y} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : x.deg ≥ y.deg))) (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hk0
        rw [hk0_eq] at hle; clear * - hle hc0'_ge4; omega
      have hd4_eq : (bn.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length = (b.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).card) hbn_ms
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb_nil, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add] at h1; exact h1
      have hd2_eq : (bn.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length = (b.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).card) hbn_ms
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, show (4 : ℕ) ≠ 2 by omega, false_and, ↓reduceIte, zero_add] at h1; exact h1
      have hk2_eq : (bn.filter (fun z => decide (z.deg = 2))).length = (b.filter (fun z => decide (z.deg = 2))).length := by
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter (fun z => decide (z.deg = 2))).card) hbn_ms
        simp only [Multiset.filter_cons, Multiset.filter_coe, Multiset.coe_card, decide_eq_true_eq, hjb4, show (4 : ℕ) ≠ 2 by omega, ↓reduceIte, zero_add] at h1; exact h1
      rcases ih bn cn (by clear * - hMk hM4; omega) (by clear * - hM4; omega) hb1 hc1 hbnl hcnl
          hbnlex hcnlex hbn_all hcn_all (fun it hit => hb_sym it (hbn_sub it hit))
          (fun it hit => by
            rcases hcn_mem it hit with rfl | hin
            · exact ⟨⟨trivial, trivial⟩, hc_sym _ (List.getElem_mem _)⟩
            · exact hc_sym it hin)
          (by rw [hbn0_eq]; exact hb0_5) hbn1_4
          (fun it hit => by rcases hcn_mem it hit with rfl | hin; { clear * - hc0'_ge4; omega }; { exact hc_ge3 it hin })
          hcn0_4
          (fun it hit h3 => by rcases hcn_mem it hit with rfl | hin; { exfalso; clear * - hc0'_ge4 h3; omega }; { exact hc_3cl it hin h3 })
          (fun it hit => hb_op1 it (hbn_sub it hit))
          (fun it hit op hop => by
            rcases hcn_mem it hit with rfl | hin
            · rcases List.mem_cons.mp hop with rfl | hr
              · simp [s5OpDF, s5OpsDF]
              · exact hc_ops _ (List.getElem_mem _) op hr
            · exact hc_ops it hin op hop)
          (fun z hz hz2 => by rw [hbn0_eq]; exact hb_d2t z (hbn_sub z hz) hz2)
          hs1n hs2n hsrcn hsrbn (by rw [hd4_eq, hd2_eq]; exact hdirty_le) (by rw [hk2_eq]; exact hb1_lt_k2) with
        ⟨bf, cf, srf, hbf3, hcf_eq, hbf_le, hbflex, hcflex, hbf_all, hcf_all, hbf_sym, hcf_sym,
         hbf0_5, hbf1_4, hcf_ge3, hcf0_4, hcf_3cl, hbf_op1, hcf_ops, hbf_d2t, hs1f, hs2f, hwmf, hcmf,
         hdsf, hdff, hsrcf, hsrbf, hstopf⟩
      exact ⟨bf, cf, srf, hbf3, hcf_eq, by clear * - hbf_le hM4; omega, hbflex, hcflex, hbf_all, hcf_all,
        hbf_sym, hcf_sym, hbf0_5, hbf1_4, hcf_ge3, hcf0_4, hcf_3cl, hbf_op1, hcf_ops, hbf_d2t, hs1f, hs2f,
        hwmf.trans hwm, hcmf.trans hcm, hdsf.trans hds, hdff.trans hdf, hsrcf, hsrbf, hstopf⟩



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


omit [Fact H3] in
private lemma s5_F3A_ge5_clean2_pairW_dm2_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_ge3 : ∀ it ∈ bf, 3 ≤ it.deg) (hbf0 : 4 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hbf_3cl : ∀ it ∈ bf, it.deg = 3 → it.ops = [])
    (hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg) (hcf_le5 : ∀ it ∈ cf, it.deg ≤ 5)
    (hbf_op2 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hbf_op1_or_c1 : ((∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) ∧ 3 + sr + s5ItemsDF bf ≤ M + b₁) ∨
      (∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 4))
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_d2 : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hk2cl : sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases s5_F3A_ge5_clean2_pairW_dm2_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf_ge3 hbf0 hbf_3cl hcf0 hcf_le5 hbf_op2 hbf_op1_or_c1
      (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hcf_d2
      ⟨cf[0]'(by clear * - hM4 hcfl; omega), List.getElem_mem _, hcf0, le_rfl⟩
      hs1 hs2 hsrc hsrb hk2cl with
    ⟨b', c', srf, hb'3, hc'_eq, hb'_le, hb'lex, hc'lex, hb'_all, hc'_all, hb'_ge3, hb'0, hc'0,
     hb'_op2, hc'_ops, hc'_d2, hwf, hs1f, hs2f, hwmf, hcmf, hdsf, hdff, hsrcf, hsrbf, hstopf⟩
  let M' := b'.length
  have hM'3 : 3 ≤ M' := hb'3
  have h2D_b2 : ∀ i (hi : i < M'), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ s5ItemsDF b' + 2 := fun i hi h2 => by
    have := hb'_ge3 _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega
  have h2D_c2 : ∀ i (hi : i < M'), (c'[i]'(by clear * - hi hc'_eq; omega)).deg = 2 →
      2 * (c'[i]'(by clear * - hi hc'_eq; omega)).dF ≤ s5ItemsDF c' + 2 := fun i hi h2 => by
    rcases hwf with ⟨w, hwin, hw3, hwdf⟩
    rcases List.getElem_of_mem hwin with ⟨kw, hkw, rfl⟩
    have hne : (⟨i, hi⟩ : Fin M') ≠ ⟨kw, by clear * - hkw hc'_eq; omega⟩ := fun h => by
      have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hw3; omega
    have hpair : (c'[i]'(by clear * - hi hc'_eq; omega)).dF + (c'[kw]'hkw).dF ≤ s5ItemsDF c' := by
      have h1 : s5ItemsDF c' = ∑ r : Fin M', (c'[r.val]'(by clear * - r hc'_eq; omega)).dF := by
        dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hc'_eq, M']); intro r hr _; simp
      rw [h1]; have h2' := Finset.sum_le_sum_of_subset (f := fun r : Fin M' => (c'[r.val]'(by clear * - r hc'_eq; omega)).dF)
        (Finset.subset_univ ({⟨i, hi⟩, ⟨kw, by clear * - hkw hc'_eq; omega⟩} : Finset (Fin M')))
      rw [Finset.sum_pair hne] at h2'; exact h2'
    have hle := hc'_d2 (c'[i]'(by clear * - hi hc'_eq; omega)) (List.getElem_mem _) h2
    clear * - hpair hle hwdf; omega
  rcases s5_F3A_terminal_Dm2_gen (d := d) hM'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
      (by clear * - hb'0; omega) hc'_all hc'0
      hb'_op2
      (fun it hit op hop => (hc'_ops it hit op hop).2)
      hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2 h2D_c2
      (Or.inl fun it hit h2 => by have := hb'_ge3 it hit; clear * - this h2; omega)
      (fun _ ⟨h3, _⟩ => by clear * - h3 hb'0; omega)
      (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0; omega)
      hstopf (by clear * - hd hdsf; omega) with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩


private lemma s5_F3A_ge5_stage3a_tall_k2_finish {d M p q t sr b₁ c₁ xb : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hxb3 : 3 ≤ xb)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_rng : ∀ it ∈ bf, xb ≤ it.deg ∧ it.deg ≤ xb + 2)
    (hbf0 : 5 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg)
    (hcf0 : 3 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_2cl : ∀ z ∈ cf, z.deg = 2 → z.ops = [])
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + xb)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hk2 : sr - s5DcapAll bf cf ≤ (cf.filter (fun z => decide (z.deg = 2))).length)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ
        Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf +
        Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf +
        Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases s5_F3A_ge5_stage3a_tall_k2_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hxb3 le_rfl hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf_rng hbf0 hcf0 hbf_op1
      (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hcf_2cl hcf_gap
      (fun h => by omega) (fun h => by omega) hs1 hs2 hsrc hsrb hub_b hk2 with
    ⟨b', c', srf, Dmf, hb'3, hc'_eq, hb'_le, hDmf1, hb'lex, hc'lex, hb'_all, hc'_all, hb'_rng, hb'0, hc'0,
     hb'_op1, hc'_ops, hc'_2cl, hc'_gap, hDmf_b, hDmf_O, hs1f, hs2f, hwmf, hcmf, hdsf, hdff,
     hsrcf, hsrbf, hub_bf, hstopf⟩
  let M' := b'.length
  have hM'3 : 3 ≤ M' := hb'3
  have hb'_ge3 : ∀ it ∈ b', 3 ≤ it.deg := fun it hit => le_trans hxb3 (hb'_rng it hit).1
  have hsum_f' : p + q + t = (2 * M' + 1) + s5ItemsDF b' + s5ItemsDF c' + b₁ + c₁ := by clear * - hsum_f hdff; omega
  have hd' : d = p + q + t + srf + s5ItemsDS b' + s5ItemsDS c' := by clear * - hd hdsf; omega
  have hsol' : ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS b' + s5ItemsDS c') 1 ∧
      fullCycleType y = s5ItemsWMs b' + s5ItemsBExt b' + s5ItemsBExt c' + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs c' + s5ItemsCExt b' + s5ItemsCExt c' + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    by_cases hDm2 : Dmf ≤ 2
    · exact s5_F3A_terminal_Dm2_gen hM'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
        (by clear * - hb'0; omega) hc'_all hc'0
        (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
        (fun it hit op hop => le_trans (hc'_ops it hit op hop).2 hDm2)
        hs1f hs2f hsum_f' hsrcf hsrbf
        (fun i hi h2 => by have := hb'_ge3 _ (List.getElem_mem (l := b') (n := i) hi); clear * - this h2; omega)
        (fun i hi h2 => by have h0 := hc'_2cl _ (List.getElem_mem _) h2; simp [S5Item.dF, s5OpsDF, h0])
        (Or.inl fun it hit h2 => by have := hb'_ge3 it hit; clear * - this h2; omega)
        (fun _ ⟨h3, _⟩ => by clear * - h3 hb'0; omega)
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0; omega)
        hstopf hd'
    · have hDm3 : 3 ≤ Dmf := by clear * - hDm2; omega
      -- Since b'[i] >= 3 and 5 <= b'[0], sum(b') >= 3*M' + 2 => M' + 1 <= srf + c1, combined with hub_bf => 4 + DF(b') <= b1 + c1!
      have hb_sum_ge : 3 * M' + 2 ≤ (b'.map S5Item.deg).sum := by
        cases hb_eq : b' with
        | nil => simp [hb_eq] at hb'3
        | cons a r =>
          have h1 : 3 * r.length ≤ (r.map S5Item.deg).sum := by
            have haux : ∀ L : List S5Item, (∀ it ∈ L, 3 ≤ it.deg) → 3 * L.length ≤ (L.map S5Item.deg).sum := by
              intro L hL; induction L with | nil => simp | cons x s ih =>
                have hx := hL x (by simp); have ihs := ih (fun z hz => hL z (by simp [hz]))
                simp only [List.length_cons, List.map_cons, List.sum_cons]; clear * - hx ihs; omega
            exact haux r (fun it hit => hb'_ge3 it (by simp [hb_eq, hit]))
          simp only [hb_eq, List.getElem_cons_zero] at hb'0
          have hml : M' = r.length + 1 := by dsimp only [M']; rw [hb_eq]; simp
          simp only [List.map_cons, List.sum_cons]; clear * - h1 hb'0 hml; omega
      have h4_df : 4 + s5ItemsDF b' ≤ b₁ + c₁ := by clear * - hb_sum_ge hs1f hub_bf; omega
      rcases hDmf_b hDm3 with ⟨wb, hwb_in, hwb3, hwb_df⟩
      have hwb_le : wb.dF ≤ s5ItemsDF b' := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwb_in)
      have hCap0 : 2 * (Dmf - 1) ≤ b₁ + c₁ + s5ItemsDF b' + s5ItemsU1 c' := by
        clear * - h4_df hwb_df hwb_le hDm3; omega
      have hDc_ge := s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hc'_ops it hit op hop).1) (hDmf_O hDm3)
      have hCap_df : 3 * Dmf - 2 ≤ b₁ + c₁ + s5ItemsDF b' + s5ItemsDF c' := by
        clear * - hCap0 hDc_ge hDm3; omega
      exact s5_F3A_terminal_Dmge3_bswap hM'3 hp2 hpq hq3 hqt hb1 hc1 hDm3 b' c' rfl hc'_eq hb'lex hc'lex hb'_all hc'_all
        (by clear * - hb'0; omega) hc'0 hb'_op1 hc'_ops
        (fun z hz h2 => by exfalso; have := hb'_ge3 z hz; clear * - this h2; omega)
        (fun it hit _ _ => by
          have h1 := (hb'_rng _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega))).2
          have h2 := (hb'_rng it hit).1; have h3 := (hc'_all _ (List.getElem_mem (l := c') (n := M' - 1) (by clear * - hM'3 hc'_eq; omega))).1
          clear * - h1 h2 h3; omega)
        (fun it hit _ hor => by
          have hne : it.ops ≠ [] := by
            intro hnil; have hd0 : it.dF = 0 := by simp [S5Item.dF, s5OpsDF, hnil]
            rcases hor with hlt | ⟨_, hlt⟩
            · clear * - hlt hd0; omega
            · clear * - hlt hd0; omega
          have h1 := hc'_gap it hit hne
          have h2 := (hb'_rng _ (List.getElem_mem (l := b') (n := M' - 1) (by clear * - hM'3; omega))).1
          clear * - h1 h2; omega)
        (Or.inr (Or.inl ⟨wb, hwb_in, Or.inr (Or.inr ⟨hwb3, hwb_df, Or.inr (Or.inr ⟨hb'_ge3, by clear * - h4_df; omega⟩)⟩)⟩))
        ⟨hCap0, fun it_b hit_b it_c hit_c => by
          have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit_b)
          have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hit_c)
          dsimp only [s5ItemsDF, s5ItemsU1, S5Item.u1] at hb hc ⊢; clear * - h4_df hwb_df hwb_le hb hc; omega⟩
        hCap_df (by clear * - hDc_ge; omega)
        (fun it hit => by
          by_cases h3 : 3 ≤ it.deg
          · exact Or.inl ⟨it, hit, h3, by omega⟩
          · have h2 : it.deg = 2 := by have := (hc'_all it hit).1; clear * - this h3; omega
            have h0 := hc'_2cl it hit h2
            exact Or.inl ⟨c'[0]'(by clear * - hM'3 hc'_eq; omega), List.getElem_mem _, hc'0, by simp [S5Item.dF, s5OpsDF, h0]⟩)
        (fun z hz h2 => Or.inl (by have h0 := hc'_2cl z hz h2; simp [S5Item.dF, s5OpsDF, h0]))
        hs1f hs2f hsum_f' hsrcf hsrbf hub_bf
        (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hM'3; omega)); clear * - this hb'0; omega)
        hstopf hd'
  rcases hsol' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩



private lemma s5_clean2_terminal_close {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (_hDm1 : 1 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).deg)
    (hcf_ge3 : ∀ it ∈ cf, 3 ≤ it.deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(by clear * - hM3 hbfl; omega)).dF < it.dF →
      (bf[0]'(by clear * - hM3 hbfl; omega)).deg ≤ it.deg + (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] →
      (cf[0]'(by clear * - hM3 hcfl; omega)).deg ≤ it.deg + (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg)
    (hDm_le_b1 : 3 ≤ Dm → Dm ≤ b₁ + 1)
    (hDm_b : 3 ≤ Dm → (Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF) ∨
      ∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
        (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
          ((4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg ∧
              ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF) ∨
            ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁))))
    (hDm_O : 3 ≤ Dm → ∃ y ∈ cf, Dm ≤ s5ItemO y)
    (hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(by clear * - hM3 hbfl; omega)).deg = 3 ∧ (cf[0]'(by clear * - hM3 hcfl; omega)).deg = 3))
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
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
  have hcf0 : 3 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg := hcf_ge3 _ (List.getElem_mem _)
  by_cases hDm2 : Dm ≤ 2
  · have h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
        2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ s5ItemsDF bf + 2 := fun i hi h2 => by
      rcases hbf_d2 _ (List.getElem_mem _) h2 with h0 | ⟨w, hwin, hwle⟩
      · clear * - h0; omega
      · have hpair : (bf[i]'(by clear * - hi hbfl; omega)).dF + w.dF ≤ s5ItemsDF bf := by
          have hmem : bf[i]'(by clear * - hi hbfl; omega) ∈ bf := List.getElem_mem _
          have hperm := List.perm_cons_erase hmem
          have hsum := hperm.map S5Item.dF |>.sum_eq
          have hwle_er : w.dF ≤ ((bf.erase (bf[i]'(by clear * - hi hbfl; omega))).map S5Item.dF).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwin)
          dsimp only [s5ItemsDF]; simp only [List.map_cons, List.sum_cons] at hsum; clear * - hsum hwle_er; omega
        clear * - hpair hwle; omega
    exact s5_F3A_terminal_Dm2_gen hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl
      hbflex hcflex hbf_all hbf0 hcf_all hcf0
      (fun it hit op hop => by rw [hbf_op1 it hit op hop]; omega)
      (fun it hit op hop => le_trans (hcf_ops it hit op hop).2 hDm2)
      hs1 hs2 hsum_f hsrc hsrb h2D_b2
      (fun i hi h2 => by exfalso; have := hcf_ge3 _ (List.getElem_mem (l := cf) (n := i) (by clear * - hi hcfl; omega)); clear * - this h2; omega)
      (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hcf_ge3 it hit; clear * - this h2; omega))
      hnot33_D0 hna3 hsr hd
  · have hDm3 : 3 ≤ Dm := by clear * - hDm2; omega
    have hDm_ex_b : (Dm - 2 ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF) ∨
        (∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
          (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
            (3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
              (4 ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).deg ∧
                ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(by clear * - hM3 hcfl; omega)).dF) ∨
              ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) ∨
        (∃ B_hi C_hi : ℕ, Dm ≤ 2 + B_hi + C_hi ∧
          (∀ y ∈ cf, C_hi ≤ y.u1) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg) ∧
          (∃ y ∈ cf, Dm ≤ s5ItemO y) ∧
          (B_hi ≤ (bf[0]'(by clear * - hM3 hbfl; omega)).dF ∨
            ∃ w ∈ bf, 3 ≤ w.deg ∧ B_hi ≤ w.dF ∧
              (4 ≤ w.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) := by
      rcases hDm_b hDm3 with h0 | ⟨w, hwin, hw⟩
      · exact Or.inl h0
      · refine Or.inr (Or.inl ⟨w, hwin, ?_⟩)
        rcases hw with h1 | h2 | ⟨hw3, hwdf, h3 | h4⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨hw3, hwdf, Or.inr (Or.inl h3)⟩)
        · exact Or.inr (Or.inr ⟨hw3, hwdf, Or.inr (Or.inr h4)⟩)
    have hdf_b_lb : Dm - 2 ≤ s5ItemsDF bf := by
      rcases hDm_b hDm3 with h0 | ⟨w, hwin, hw⟩
      · have hle : (bf[0]'(by clear * - hM3 hbfl; omega)).dF ≤ s5ItemsDF bf :=
          List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
        clear * - h0 hle; omega
      · have hle : w.dF ≤ s5ItemsDF bf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hwin)
        rcases hw with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1, _⟩ <;> (clear * - h1 hle; omega)
    have hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf := by
      have h1 := hDm_le_b1 hDm3; clear * - h1 hdf_b_lb hc1 hDm3; omega
    have hDc_ge := s5_items_u1_add_Dm_le_dF (fun it hit op hop => (hcf_ops it hit op hop).1) (hDm_O hDm3)
    have hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf := by clear * - hCap0 hDc_ge hDm3; omega
    exact s5_F3A_terminal_Dmge3_bswap hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap
      (fun it hit _ hor => by
        have hne : it.ops ≠ [] := by
          intro hnil; have hd0 : it.dF = 0 := by simp [S5Item.dF, s5OpsDF, hnil]
          rcases hor with hlt | ⟨_, hlt⟩ <;> (clear * - hlt hd0; omega)
        exact hcf_gap it hit hne)
      hDm_ex_b
      ⟨hCap0, fun it_b hit_b it_c hit_c => by
        have hb := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit_b)
        have hc := List.le_sum_of_mem (List.mem_map_of_mem (f := s5ItemU1) hit_c)
        have h1 := hDm_le_b1 hDm3
        dsimp only [s5ItemsDF, s5ItemsU1, S5Item.u1] at hb hc ⊢; clear * - h1 hc1 hb hc; omega⟩
      hCap_df (by clear * - hDc_ge; omega)
      (fun it hit => Or.inl ⟨it, hit, hcf_ge3 it hit, by omega⟩)
      (fun z hz h2 => by exfalso; have := hcf_ge3 z hz; clear * - this h2; omega)
      hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd


private lemma s5_F3A_ge5_fam1_yc3_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf_sym : ∀ it ∈ bf, s5OpsSym it.ops) (hcf_sym : ∀ it ∈ cf, s5OpsSym it.ops)
    (hbf0_5 : (bf[0]'(by clear * - hM4 hbfl; omega)).deg = 5)
    (hbf1_4 : ∀ i (hi : i < M), 1 ≤ i → (bf[i]'(by clear * - hi hbfl; omega)).deg ≤ 4)
    (hcf_ge3 : ∀ it ∈ cf, 3 ≤ it.deg) (hcf0_5 : 5 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_op1 : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_d2t : ∀ z ∈ bf, z.deg = 2 → z.dF ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).dF + 1)
    (hcf_gap : ∀ it ∈ cf, it.ops ≠ [] → (cf[0]'(by clear * - hM4 hcfl; omega)).deg ≤ it.deg + 2)
    (hclean_or_gt : (∀ z ∈ bf, z.deg = 2 → z.ops = []) ∨
      (bf.filter (fun z => decide (z.deg = 2))).length < sr - s5DcapAll bf cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁) (hub_c : 3 + sr + s5ItemsDF cf ≤ M + c₁)
    (hover : s5DcapAll bf cf < sr)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + Multiset.replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + Multiset.replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbpw := hbflex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hcpw := hcflex.imp (fun {a x} h => (by clear * - h; dsimp only [s5LexItems] at h; omega : a.deg ≥ x.deg))
  have hbf_rng : ∀ it ∈ bf, 2 ≤ it.deg ∧ it.deg ≤ 5 := fun it hit => by
    refine ⟨(hbf_all it hit).1, ?_⟩
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => omega | succ m => have := hbf1_4 (m + 1) (by clear * - hi hbfl; omega) (by omega); omega
  by_cases hk2_ge : sr - s5DcapAll bf cf ≤ (bf.filter (fun z => decide (z.deg = 2))).length
  · have hbf_2cl : ∀ z ∈ bf, z.deg = 2 → z.ops = [] := by
      rcases hclean_or_gt with h | h; { exact h }; { exfalso; clear * - h hk2_ge; omega }
    let bf' := cf.map s5ItemFlip
    let cf' := bf.map s5ItemFlip
    have hbf'l : bf'.length = M := by simp [bf', hcfl]
    have hcf'l : cf'.length = M := by simp [cf', hbfl]
    have hbf'lex := s5_flip_lex_pw cf hcflex hcf_sym
    have hcf'lex := s5_flip_lex_pw bf hbflex hbf_sym
    rcases s5ItemsFlip_agg cf hcf_sym with ⟨_, hdeg_c, hdf_c, hds_c, _⟩
    rcases s5ItemsFlip_agg bf hbf_sym with ⟨_, hdeg_b, hdf_b, hds_b, _⟩
    have hdcap_eq : s5DcapAll bf' cf' = s5DcapAll bf cf := by
      have h1 : s5DcapAll bf' cf' = s5DcapAll cf bf := by
        dsimp only [s5DcapAll, s5DcapInt, bf', cf']
        have hhd_b : (cf.map s5ItemFlip).headD ⟨3, []⟩ = s5ItemFlip (cf.headD ⟨3, []⟩) := by cases cf <;> rfl
        have hhd_c : (bf.map s5ItemFlip).headD ⟨3, []⟩ = s5ItemFlip (bf.headD ⟨3, []⟩) := by cases bf <;> rfl
        rw [hhd_b, hhd_c]; simp only [s5ItemFlip]; congr 1; congr 1
        have htl_c : (cf.map s5ItemFlip).tail = cf.tail.map s5ItemFlip := by cases cf <;> rfl
        have htl_b : (bf.map s5ItemFlip).tail = bf.tail.map s5ItemFlip := by cases bf <;> rfl
        rw [htl_c, htl_b]; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp [s5ItemFlip]
      rw [h1, s5DcapAll_sym cf bf (by clear * - hM4; omega) hcfl hbfl (by clear * - hcf0_5; omega) (by clear * - hbf0_5; omega)]
    have hk2_eq : (cf'.filter (fun z => decide (z.deg = 2))).length = (bf.filter (fun z => decide (z.deg = 2))).length := by
      dsimp only [cf']; rw [List.filter_map, List.length_map]; rfl
    by_cases hc0_eq5 : (cf[0]'(by clear * - hM4 hcfl; omega)).deg = 5
    · have hcf_le5 : ∀ it ∈ cf, it.deg ≤ 5 := fun it hit => by
        rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
        have hle : (cf[i]'hi).deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by
          cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
        clear * - hle hc0_eq5; omega
      have hsol' := s5_F3A_ge5_stage3a_tall_k2_finish (d := d) (xb := 3) hM4 hp2 hpq hq3 hqt hc1 hb1 le_rfl
        bf' cf' hbf'l hcf'l hbf'lex hcf'lex
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemFlip_props x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hcf_all x hx))
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemFlip_props x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hbf_all x hx))
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact ⟨hcf_ge3 x hx, hcf_le5 x hx⟩)
        (by simp only [bf', List.getElem_map, s5ItemFlip]; omega)
        (by simp only [cf', List.getElem_map, s5ItemFlip]; omega)
        (fun it hit op hop => by
          rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
          rcases (s5ItemFlip_props x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
          rw [hdf]; exact hcf_op1 x hx q hq)
        (fun it hit op hop => by
          rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
          rcases (s5ItemFlip_props x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
          rw [hdf]; exact hbf_op1 x hx q hq)
        (fun z hz hz2 => by rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; simp [s5ItemFlip, s5OpsFlip, hbf_2cl x hx hz2])
        (fun it hit _ => by
          rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
          simp only [cf', List.getElem_map, s5ItemFlip]; have := (hbf_all x hx).1; clear * - this hbf0_5; omega)
        (by rw [hdeg_c]; clear * - hs1 hs2; omega)
        (by rw [hdeg_c, hdeg_b]; clear * - hs2; omega)
        (by rw [hdf_c, hdf_b]; clear * - hsum_f; omega)
        hsrb hsrc (by rw [hdf_c]; exact hub_c)
        (by rw [hdcap_eq, hk2_eq]; exact hk2_ge)
        (by dsimp only [bf', cf']; rw [hds_c, hds_b]; clear * - hd; omega)
      dsimp only [bf', cf'] at hsol'
      exact s5_F3A_flip_sol bf cf hbf_sym hcf_sym hsol'
    · have hc0_6 : 6 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by clear * - hcf0_5 hc0_eq5; omega
      have hcf_3cl : ∀ it ∈ cf, it.deg = 3 → it.ops = [] := fun it hit h3 => by
        by_contra hne; have := hcf_gap it hit hne; clear * - this hc0_6 h3; omega
      have hk2cl_eq : (cf'.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length = (bf.filter (fun z => decide (z.deg = 2))).length := by
        dsimp only [cf']; rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
        intro x hx; dsimp only [Function.comp_def, s5ItemFlip]; apply decide_eq_decide.mpr
        constructor; { intro h; exact h.1 }; { intro h2; exact ⟨h2, by simp [s5OpsFlip, hbf_2cl x hx h2]⟩ }
      have hsol' := s5_F3A_ge5_clean2_pairW_dm2_finish (d := d) hM4 hp2 hpq hq3 hqt hc1 hb1
        bf' cf' hbf'l hcf'l hbf'lex hcf'lex
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemFlip_props x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hcf_all x hx))
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemFlip_props x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hbf_all x hx))
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hcf_ge3 x hx)
        (by simp only [bf', List.getElem_map, s5ItemFlip]; clear * - hc0_6; omega)
        (fun it hit h3 => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; simp [s5ItemFlip, s5OpsFlip, hcf_3cl x hx h3])
        (by simp only [cf', List.getElem_map, s5ItemFlip]; omega)
        (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (hbf_rng x hx).2)
        (fun it hit op hop => by
          rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
          rcases (s5ItemFlip_props x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
          rw [hdf, hcf_op1 x hx q hq]; omega)
        (Or.inl ⟨fun it hit op hop => by
          rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
          rcases (s5ItemFlip_props x (hcf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
          rw [hdf]; exact hcf_op1 x hx q hq,
          by rw [hdf_c]; exact hub_c⟩)
        (fun it hit op hop => by
          rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
          rcases (s5ItemFlip_props x (hbf_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
          rw [hdf]; exact hbf_op1 x hx q hq)
        (fun z hz hz2 => by
          rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
          have hnil := hbf_2cl x hx hz2; simp [s5ItemFlip, S5Item.dF, s5OpsDF, s5OpsFlip, hnil])
        (by rw [hdeg_c]; clear * - hs1 hs2; omega)
        (by rw [hdeg_c, hdeg_b]; clear * - hs2; omega)
        (by rw [hdf_c, hdf_b]; clear * - hsum_f; omega)
        hsrb hsrc
        (by rw [hdcap_eq, hk2cl_eq]; exact hk2_ge)
        (by dsimp only [bf', cf']; rw [hds_c, hds_b]; clear * - hd; omega)
      dsimp only [bf', cf'] at hsol'
      exact s5_F3A_flip_sol bf cf hbf_sym hcf_sym hsol'
  · have hk2_lt : (bf.filter (fun z => decide (z.deg = 2))).length < sr - s5DcapAll bf cf := by clear * - hk2_ge; omega
    have hc0_6 : 6 ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := by
      by_contra hlt6
      rcases s5_fam1_yc3_sr_lt_dc_k2_of_c5 bf cf hM4 hbfl hcfl hbpw hcpw hbf_rng (by clear * - hbf0_5; omega)
          hcf_ge3 (by clear * - hlt6; omega) hs1 hs2 hsrc hsrb with h | h <;> (clear * - h hk2_lt hover; omega)
    have hcf_3cl : ∀ it ∈ cf, it.deg = 3 → it.ops = [] := fun it hit h3 => by
      by_contra hne; have := hcf_gap it hit hne; clear * - this hc0_6 h3; omega
    by_cases hk2_le_b1 : (bf.filter (fun z => decide (z.deg = 2))).length ≤ b₁
    · rcases s5_F3A_ge5_fam1_yc3_B1_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 le_rfl hbfl hcfl
          hbflex hcflex hbf_all hcf_all (by clear * - hbf0_5; omega) (by clear * - hbf0_5; omega) hbf1_4
          hcf_ge3 (by clear * - hc0_6; omega) hcf_3cl hbf_op1
          (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hbf_d2 hcf_gap
          (fun h => by omega) (fun h => by omega) (fun h => by omega) hs1 hs2 hsrc hsrb hub_b hk2_le_b1 with
        ⟨b', c', srf, Dmf, hb'3, hc'_eq, hb'_le, hDmf1, hb'lex, hc'lex, hb'_all, hc'_all, hb'0, hb'0_5,
         hc'_ge3, hc'0_4, hb'_op1, hc'_ops, hb'_d2, hc'_gap, hDmf_b1, hDmf_b4, hDmf_O, hs1f, hs2f, hwmf, hcmf,
         hdsf, hdff, hsrcf, hsrbf, hub_bf, hstopf⟩
      rcases s5_clean2_terminal_close (d := d) hb'3 hp2 hpq hq3 hqt hb1 hc1 hDmf1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all hc'_all hb'0
          hc'_ge3 hb'_op1 hc'_ops hb'_d2
          (fun it hit _ _ => by
            have h1 := (hb'_all it hit).1; have h2 := hc'_ge3 _ (List.getElem_mem (l := c') (n := b'.length - 1) (by clear * - hb'3 hc'_eq; omega))
            clear * - h1 h2 hb'0_5; omega)
          (fun it hit hne => by
            have h1 := hc'_gap it hit hne; have h2 := (hb'_all _ (List.getElem_mem (l := b') (n := b'.length - 1) (by clear * - hb'3; omega))).1
            clear * - h1 h2; omega)
          hDmf_b1 (fun h3 => by rcases hDmf_b4 h3 with ⟨w, hwin, hw4, hwdf⟩; exact Or.inr ⟨w, hwin, Or.inr (Or.inl ⟨hw4, hwdf⟩)⟩)
          hDmf_O
          (fun _ ⟨_, hc3⟩ => by clear * - hc'0_4 hc3; omega)
          (fun ⟨_, h3, _⟩ => by have := h3 _ (List.getElem_mem (l := c') (n := 0) (by clear * - hb'3 hc'_eq; omega)); clear * - this hc'0_4; omega)
          hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf hub_bf hstopf (by clear * - hd hdsf; omega) with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩
    · have hb1_lt_k2 : b₁ < (bf.filter (fun z => decide (z.deg = 2))).length := by clear * - hk2_le_b1; omega
      -- Derive 5 + #{dirty 4} + #{dirty 2} <= b1 from dcap + 1 >= M + 2 - k2 -> sr >= M + 2 and hub_b!
      have hdcap_lb : M + 2 ≤ s5DcapAll bf cf + 1 + (bf.filter (fun z => decide (z.deg = 2))).length := by
        have hzip : s5DcapAll bf cf + 1 = ∑ i : Fin M, min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) := by
          rw [s5DcapAll_add_one_eq bf cf (by clear * - hM4; omega) hbfl hcfl (by clear * - hbf0_5; omega) (by clear * - hc0_6; omega), ← List.sum_ofFn]
          congr 1; apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _; simp
        have hk2_sum : (bf.filter (fun z => decide (z.deg = 2))).length =
            ∑ i : Fin M, if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 then 1 else 0 := by
          have haux : ∀ L : List S5Item, (L.filter (fun z => decide (z.deg = 2))).length =
              (L.map (fun z => if z.deg = 2 then 1 else 0)).sum := by
            intro L; induction L with | nil => simp | cons a r ihr =>
              simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
              split_ifs with h1 <;> (try simp only [List.length_cons]) <;> (clear * - ihr; omega)
          rw [haux bf, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hbfl]); intro i hi _; simp
        have hpt : ∀ i : Fin M, (if i.val = 0 then 3 else 1) ≤
            min ((bf[i.val]'(by clear * - i hbfl; omega)).deg - 2) ((cf[i.val]'(by clear * - i hcfl; omega)).deg - 2) +
            (if (bf[i.val]'(by clear * - i hbfl; omega)).deg = 2 then 1 else 0) := fun i => by
          have hbi := (hbf_all _ (List.getElem_mem (l := bf) (n := i.val) (by clear * - i hbfl; omega))).1
          have hci := hcf_ge3 _ (List.getElem_mem (l := cf) (n := i.val) (by clear * - i hcfl; omega))
          by_cases hi0 : i.val = 0
          · rw [if_pos hi0]; have h1 : (bf[i.val]'(by clear * - i hbfl; omega)).deg = 5 := by simpa [hi0] using hbf0_5
            have h2 : 6 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg := by simpa [hi0] using hc0_6
            clear * - h1 h2; split_ifs <;> omega
          · rw [if_neg hi0]; clear * - hbi hci; split_ifs <;> omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
        rw [Finset.sum_add_distrib, ← hzip, ← hk2_sum] at hs
        have hlhs : (∑ i : Fin M, if i.val = 0 then 3 else 1) = M + 2 := by
          have h1 : ∀ i : Fin M, (if i.val = 0 then 3 else 1) = 1 + (if (⟨0, by clear * - hM4; omega⟩ : Fin M) = i then 2 else 0) := fun i => by
            by_cases h : i.val = 0; · rw [if_pos h, if_pos (Fin.ext h.symm)]
            · rw [if_neg h, if_neg (fun he => h (congrArg Fin.val he).symm)]
          simp_rw [h1]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_ite_eq]; simp
        rw [hlhs] at hs; exact hs
      have hdirty_le_df : (bf.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
          (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ s5ItemsDF bf := by
        have haux : ∀ L : List S5Item, (∀ it ∈ L, ∀ op ∈ it.ops, s5OpDF op = 1) →
            (L.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
            (L.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ s5ItemsDF L := by
          intro L hL; induction L with | nil => simp [s5ItemsDF] | cons a r ihr =>
            have ihr' := ihr (fun x hx => hL x (by simp [hx]))
            have ha_df : a.ops ≠ [] → 1 ≤ a.dF := fun hne => by
              cases hop : a.ops with | nil => exact absurd hop hne | cons q qr =>
                have hq := hL a (by simp) q (by rw [hop]; simp)
                simp [S5Item.dF, s5OpsDF, hop, hq]
            dsimp only [s5ItemsDF] at ihr' ⊢
            simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq, ne_eq] at ihr' ⊢
            by_cases h4 : a.deg = 4 <;> by_cases h2 : a.deg = 2 <;> by_cases hnil : a.ops = [] <;>
              simp only [h4, h2, hnil, show (4 : ℕ) ≠ 2 by omega, show (2 : ℕ) ≠ 4 by omega, not_true_eq_false, not_false_eq_true, and_true, and_false, ite_true, ite_false, List.length_cons]
            all_goals try (have := ha_df hnil; clear * - this ihr' h4 h2; omega)
            all_goals (clear * - ihr' h4 h2; omega)
        exact haux bf hbf_op1
      have hdirty_le : 5 + (bf.filter (fun z => decide (z.deg = 4 ∧ z.ops ≠ []))).length +
          (bf.filter (fun z => decide (z.deg = 2 ∧ z.ops ≠ []))).length ≤ b₁ := by
        clear * - hdcap_lb hk2_lt hub_b hdirty_le_df; omega
      rcases s5_F3A_ge5_fam1_yc3_B2_phase1_loop M bf cf le_rfl (by clear * - hM4; omega) hb1 hc1 hbfl hcfl
          hbflex hcflex hbf_all hcf_all hbf_sym hcf_sym hbf0_5 hbf1_4 hcf_ge3 (by clear * - hc0_6; omega) hcf_3cl
          hbf_op1 (fun it hit op hop => by rw [hcf_op1 it hit op hop]; omega) hbf_d2t hs1 hs2 hsrc hsrb hdirty_le hb1_lt_k2 with
        ⟨b', c', srf, hb'3, hc'_eq, hb'_le, hb'lex, hc'lex, hb'_all, hc'_all, hb'_sym, hc'_sym,
         hb'0_5, hb'1_4, hc'_ge3, hc'0_4, hc'_3cl, hb'_op1, hc'_ops, hb'_d2t, hs1f, hs2f, hwmf, hcmf,
         hdsf, hdff, hsrcf, hsrbf, hstopf⟩
      have hsol' : ∃ x y z : Perm (Fin d),
          fullCycleType x = t ::ₘ p ::ₘ q ::ₘ Multiset.replicate (srf + s5ItemsDS b' + s5ItemsDS c') 1 ∧
          fullCycleType y = s5ItemsWMs b' + s5ItemsBExt b' + s5ItemsBExt c' + Multiset.replicate b₁ 1 ∧
          fullCycleType z = s5ItemsCMs c' + s5ItemsCExt b' + s5ItemsCExt c' + Multiset.replicate c₁ 1 ∧
          x * y * z = 1 ∧ Transitive x y z := by
        rcases hstopf with hsle | hM3 | hk2cl_ge
        · -- Close via s5_F3A_terminal_Dm2_gen directly!
          have h2D_b2 : ∀ i (hi : i < b'.length), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ s5ItemsDF b' + 2 := fun i hi h2 => by
            have hle := hb'_d2t _ (List.getElem_mem _) h2
            have hne : (⟨i, hi⟩ : Fin b'.length) ≠ ⟨0, by clear * - hb'3; omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hb'0_5; omega
            have hpair : (b'[i]'hi).dF + (b'[0]'(by clear * - hb'3; omega)).dF ≤ s5ItemsDF b' := by
              have h0i : 0 < i := by
                by_contra h0; exact hne (Fin.ext (by dsimp only; clear * - h0; omega))
              obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by clear * - h0i; omega⟩
              subst hk; rw [add_comm]; exact s5h_map_sum_pair_le S5Item.dF b' (by clear * - hb'3; omega) hi
            clear * - hle hpair; omega
          exact s5_F3A_terminal_Dm2_gen hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
            (by clear * - hb'0_5; omega) hc'_all (by clear * - hc'0_4; omega)
            (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
            (fun it hit op hop => (hc'_ops it hit op hop).2)
            hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2
            (fun i hi h2 => by exfalso; have := hc'_ge3 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
            (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hc'_ge3 it hit; clear * - this h2; omega))
            (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_5; omega)
            (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hb'3; omega)); clear * - this hb'0_5; omega)
            (Or.inl hsle) (by clear * - hd hdsf; omega)
        · have h2D_b2 : ∀ i (hi : i < b'.length), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ s5ItemsDF b' + 2 := fun i hi h2 => by
            have hle := hb'_d2t _ (List.getElem_mem _) h2
            have hne : (⟨i, hi⟩ : Fin b'.length) ≠ ⟨0, by clear * - hb'3; omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hb'0_5; omega
            have hpair : (b'[i]'hi).dF + (b'[0]'(by clear * - hb'3; omega)).dF ≤ s5ItemsDF b' := by
              have h0i : 0 < i := by
                by_contra h0; exact hne (Fin.ext (by dsimp only; clear * - h0; omega))
              obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by clear * - h0i; omega⟩
              subst hk; rw [add_comm]; exact s5h_map_sum_pair_le S5Item.dF b' (by clear * - hb'3; omega) hi
            clear * - hle hpair; omega
          exact s5_F3A_terminal_Dm2_gen hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
            (by clear * - hb'0_5; omega) hc'_all (by clear * - hc'0_4; omega)
            (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
            (fun it hit op hop => (hc'_ops it hit op hop).2)
            hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2
            (fun i hi h2 => by exfalso; have := hc'_ge3 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
            (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hc'_ge3 it hit; clear * - this h2; omega))
            (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_5; omega)
            (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hb'3; omega)); clear * - this hb'0_5; omega)
            (Or.inr hM3) (by clear * - hd hdsf; omega)
        · -- Phase 2: flip (c', b') and call s5_F3A_ge5_clean2_pairW_dm2_finish (with hb_op2 + Or.inr hb'1_4)!
          by_cases hM3' : b'.length = 3
          · have h2D_b2 : ∀ i (hi : i < b'.length), (b'[i]'hi).deg = 2 → 2 * (b'[i]'hi).dF ≤ s5ItemsDF b' + 2 := fun i hi h2 => by
              have hle := hb'_d2t _ (List.getElem_mem _) h2
              have hne : (⟨i, hi⟩ : Fin b'.length) ≠ ⟨0, by clear * - hb'3; omega⟩ := fun h => by
                have := congrArg Fin.val h; simp at this; subst this; clear * - h2 hb'0_5; omega
              have hpair : (b'[i]'hi).dF + (b'[0]'(by clear * - hb'3; omega)).dF ≤ s5ItemsDF b' := by
                have h0i : 0 < i := by
                  by_contra h0; exact hne (Fin.ext (by dsimp only; clear * - h0; omega))
                obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by clear * - h0i; omega⟩
                subst hk; rw [add_comm]; exact s5h_map_sum_pair_le S5Item.dF b' (by clear * - hb'3; omega) hi
              clear * - hle hpair; omega
            exact s5_F3A_terminal_Dm2_gen hb'3 hp2 hpq hq3 hqt hb1 hc1 b' c' rfl hc'_eq hb'lex hc'lex hb'_all
              (by clear * - hb'0_5; omega) hc'_all (by clear * - hc'0_4; omega)
              (fun it hit op hop => by rw [hb'_op1 it hit op hop]; omega)
              (fun it hit op hop => (hc'_ops it hit op hop).2)
              hs1f hs2f (by clear * - hsum_f hdff; omega) hsrcf hsrbf h2D_b2
              (fun i hi h2 => by exfalso; have := hc'_ge3 _ (List.getElem_mem (l := c') (n := i) (by clear * - hi hc'_eq; omega)); clear * - this h2; omega)
              (Or.inr (Or.inl fun it hit h2 => by exfalso; have := hc'_ge3 it hit; clear * - this h2; omega))
              (fun _ ⟨hb3, _⟩ => by clear * - hb3 hb'0_5; omega)
              (fun ⟨h3, _⟩ => by have := h3 _ (List.getElem_mem (l := b') (n := 0) (by clear * - hb'3; omega)); clear * - this hb'0_5; omega)
              (Or.inr hM3') (by clear * - hd hdsf; omega)
          · have hM'4 : 4 ≤ b'.length := by clear * - hb'3 hM3'; omega
            let B2 := c'.map s5ItemFlip
            let C2 := b'.map s5ItemFlip
            have hB2l : B2.length = b'.length := by simp [B2, hc'_eq]
            have hC2l : C2.length = b'.length := by simp [C2]
            rcases s5ItemsFlip_agg c' hc'_sym with ⟨_, hdeg_c', hdf_c', hds_c', _⟩
            rcases s5ItemsFlip_agg b' hb'_sym with ⟨_, hdeg_b', hdf_b', hds_b', _⟩
            have hdcap_eq : s5DcapAll B2 C2 = s5DcapAll b' c' := by
              have h1 : s5DcapAll B2 C2 = s5DcapAll c' b' := by
                dsimp only [s5DcapAll, s5DcapInt, B2, C2]
                have hhd_b : (c'.map s5ItemFlip).headD ⟨3, []⟩ = s5ItemFlip (c'.headD ⟨3, []⟩) := by cases c' <;> rfl
                have hhd_c : (b'.map s5ItemFlip).headD ⟨3, []⟩ = s5ItemFlip (b'.headD ⟨3, []⟩) := by cases b' <;> rfl
                rw [hhd_b, hhd_c]; simp only [s5ItemFlip]; congr 1; congr 1
                have htl_c : (c'.map s5ItemFlip).tail = c'.tail.map s5ItemFlip := by cases c' <;> rfl
                have htl_b : (b'.map s5ItemFlip).tail = b'.tail.map s5ItemFlip := by cases b' <;> rfl
                rw [htl_c, htl_b]; apply List.ext_getElem (by simp [hc'_eq]); intro i hi _; simp [s5ItemFlip]
              rw [h1, s5DcapAll_sym c' b' hb'3 hc'_eq rfl (by clear * - hc'0_4; omega) (by clear * - hb'0_5; omega)]
            have hk2cl_eq : (C2.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length =
                (b'.filter (fun z => decide (z.deg = 2 ∧ z.ops = []))).length := by
              dsimp only [C2]; rw [List.filter_map, List.length_map]; congr 1; apply List.filter_congr
              intro x hx; simp only [Function.comp_def, decide_eq_decide]
              have hp := s5ItemFlip_props x (hb'_sym x hx)
              exact and_congr (by rw [hp.1]) hp.2.2.2.2.2.2.2.2.1
            have hsol2 := s5_F3A_ge5_clean2_pairW_dm2_finish (d := d) hM'4 hp2 hpq hq3 hqt
              hc1 hb1
              B2 C2 hB2l hC2l (s5_flip_lex_pw c' hc'lex hc'_sym) (s5_flip_lex_pw b' hb'lex hb'_sym)
              (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemFlip_props x (hc'_sym x hx)).2.2.2.2.2.2.2.2.2.1 false (hc'_all x hx))
              (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact (s5ItemFlip_props x (hb'_sym x hx)).2.2.2.2.2.2.2.2.2.1 true (hb'_all x hx))
              (fun it hit => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; exact hc'_ge3 x hx)
              (by simp only [B2, List.getElem_map, s5ItemFlip]; exact hc'0_4)
              (fun it hit h3 => by rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩; simp [s5ItemFlip, s5OpsFlip, hc'_3cl x hx h3])
              (by simp only [C2, List.getElem_map, s5ItemFlip]; clear * - hb'0_5; omega)
              (fun it hit => by
                rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
                rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
                cases i with | zero => simp [s5ItemFlip, hb'0_5] | succ m => simp only [s5ItemFlip]; have := hb'1_4 (m + 1) hi (by omega); omega)
              (fun it hit op hop => by
                rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
                rcases (s5ItemFlip_props x (hc'_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
                rw [hdf]; exact (hc'_ops x hx q hq).2)
              (Or.inr fun i hi h1 => by simp only [C2, List.getElem_map, s5ItemFlip]; exact hb'1_4 i hi h1)
              (fun it hit op hop => by
                rcases List.mem_map.mp hit with ⟨x, hx, rfl⟩
                rcases (s5ItemFlip_props x (hb'_sym x hx)).2.2.2.2.2.2.2.2.2.2 op hop with ⟨q, hq, _, hdf⟩
                rw [hdf]; exact hb'_op1 x hx q hq)
              (fun z hz hz2 => by
                rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
                simp only [C2, List.getElem_map]
                rw [(s5ItemFlip_props x (hb'_sym x hx)).2.1,
                    (s5ItemFlip_props _ (hb'_sym _ (List.getElem_mem _))).2.1]
                exact hb'_d2t x hx hz2)
              (by rw [hdeg_c']; clear * - hs1f hs2f; omega)
              (by rw [hdeg_c', hdeg_b']; clear * - hs2f; omega)
              (by rw [hdf_c', hdf_b']; clear * - hsum_f hdff; omega)
              hsrbf hsrcf
              (by rw [hdcap_eq, hk2cl_eq]; exact hk2cl_ge)
              (by dsimp only [B2, C2]; rw [hds_c', hds_b']; clear * - hd hdsf; omega)
            dsimp only [B2, C2] at hsol2
            exact s5_F3A_flip_sol b' c' hb'_sym hc'_sym hsol2
      rcases hsol' with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, by rw [hx, hdsf], by rw [hy, hwmf], by rw [hz, hcmf], hxyz, htr⟩




end

theorem main : H1 → H2 → H3 → H4 → OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3 hH4 p q t sr b₁ c₁ bF cF
  dsimp only
  intro hM4 hp2 hpq hq3 hqt hb1 hc1 hcFl hokb hokc hbH3 hcH3 hbgap hcgap hs1 hs2 hsumf hubb hubc hover
    hbH5 hcH5 hbL3 hcL2_f hn_pos_f hcd2t_f _ hcl _ hbr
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
  rcases hbr with ⟨hbf0_gt_f, hxb3_f, hcL_nil_f, hk2_lt_f⟩
  have hbpw := s5Lex_to_deg_pw hbflex
  have hcpw := s5Lex_to_deg_pw hcflex
  let xb := (bf[M - 1]'(by clear * - hM4 hbfl; omega)).deg
  have hyc2 : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).deg = 2 := by rw [hcL_eq] at hcL2_f; simpa [cf, f3aFlatToItem] using hcL2_f
  have hxb3eq : xb = 3 := by rw [hbL_eq] at hxb3_f; simpa [bf, xb, f3aFlatToItem] using hxb3_f
  have hbf0_gt : xb + 3 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by
    rw [hbL_eq, hbH_eq] at hbf0_gt_f; simpa [bf, xb, f3aFlatToItem] using hbf0_gt_f
  have hbf0_6 : 6 ≤ (bf[0]'(by clear * - hM4 hbfl; omega)).deg := by clear * - hbf0_gt hxb3eq; omega
  have hbf_ge : ∀ it ∈ bf, xb ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    dsimp only [xb]; exact s5h_getElem_deg_le_of_le hbpw (i := i) (j := M - 1) (by clear * - hi hbfl; omega) hi (by clear * - hM4 hbfl; omega)
  have hcf_le0 : ∀ it ∈ cf, it.deg ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ m => exact list_pairwise_ge_getElem hcpw (i := 0) (j := m + 1) (Nat.zero_lt_succ m) hi
  have hbf_gap2 : ∀ it ∈ bf, it.ops ≠ [] → (bf[0]'(by clear * - hM4 hbfl; omega)).deg ≤ it.deg + 2 := fun it hit hne => by
    have := hbf_gap it hit hne; rw [hyc2] at this; exact this
  have hbf_tail_nil : (bf[M - 1]'(by clear * - hM4 hbfl; omega)).ops = [] := by
    by_contra hne; have := hbf_gap2 _ (List.getElem_mem _) hne; dsimp only [xb] at hbf0_gt; clear * - this hbf0_gt; omega
  have hcf_tail_nil : (cf[M - 1]'(by clear * - hM4 hcfl; omega)).ops = [] := by
    rw [hcL_eq] at hcL_nil_f; simpa [cf] using (f3aFlatToItem_props false _).2.1.mpr hcL_nil_f
  rcases f3a_n2_pos_of_flat false cF hn_pos_f with ⟨zd, hzd_in, hzd2, hzd_ne⟩
  have hcf_le : ∀ it ∈ cf, it.deg ≤ xb + 2 := fun it hit => by
    have h1 := hcf_gap zd hzd_in hzd_ne; have h2 := hcf_le0 it hit; clear * - h1 h2 hzd2; omega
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
  have hcf1_4 : ∀ i (hi : i < M), 1 ≤ i → (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ 4 := fun i hi hi1 => by
    have hle : (cf[i]'(by clear * - hi hcfl; omega)).deg ≤ (cf[1]'(by clear * - hM4 hcfl; omega)).deg :=
      s5h_getElem_deg_le_of_le hcpw (i := 1) (j := i) hi1 (by clear * - hM4 hcfl; omega) (by clear * - hi hcfl; omega)
    clear * - hle hcf1_lt5; omega
  have hcf_d2t_all : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(by clear * - hM4 hcfl; omega)).dF + 1 := fun z hz hz2 => by
    rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩
    by_cases hnil : r.2 = []
    · rw [(f3aFlatToItem_props false r).2.2.1, hnil]; simp
    · have h := hcd2t_f r hr hz2 hnil (by
        rw [hcH_eq, hbL_eq]
        have hc0 : (cF[0]'(by rw [hcFl]; clear * - hM4; omega)).1 = 5 := by simpa [cf, f3aFlatToItem] using hcf0_eq5
        have hb3' : (bF[M - 1]'(by clear * - hM4; omega)).1 = 3 := by simpa [bf, xb, f3aFlatToItem] using hxb3eq
        omega)
      rw [hcH_eq] at h
      have h0 : (cf[0]'(by clear * - hM4 hcfl; omega)).dF = (cF[0]'(by rw [hcFl]; clear * - hM4; omega)).2.length := by
        simpa [cf] using (f3aFlatToItem_props false (cF[0]'(by rw [hcFl]; clear * - hM4; omega))).2.2.1
      rw [(f3aFlatToItem_props false r).2.2.1, h0]; exact h
  have hfl_k2 : ((cf.map s5ItemFlip).filter (fun z => decide (z.deg = 2))).length =
      (cf.filter (fun z => decide (z.deg = 2))).length := by
    rw [List.filter_map, List.length_map]; congr 1
  have hk2_lt : (cf.filter (fun z => decide (z.deg = 2))).length < sr - s5DcapAll bf cf := by
    rw [f3a_filter_deg_eq_countP false cF 2, hdcap_eq]; exact hk2_lt_f
  have hres : ∃ x y z : Perm (Fin (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)),
      fullCycleType x = t ::ₘ p ::ₘ q ::ₘ replicate (sr + s5ItemsDS bf + s5ItemsDS cf) 1 ∧
      fullCycleType y = s5ItemsWMs bf + s5ItemsBExt bf + s5ItemsBExt cf + replicate b₁ 1 ∧
      fullCycleType z = s5ItemsCMs cf + s5ItemsCExt bf + s5ItemsCExt cf + replicate c₁ 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
    apply s5_F3A_flip_sol bf cf hb_sym hc_sym
    exact s5_F3A_ge5_fam1_yc3_finish hM4 hp2 hpq hq3 hqt hc1 hb1
      (cf.map s5ItemFlip) (bf.map s5ItemFlip) (by rw [hfl_cl, hcfl]) (by rw [hfl_bl, hbfl])
      (s5_flip_lex_pw cf hcflex hc_sym) (s5_flip_lex_pw bf hbflex hb_sym)
      hcf_fl_valid hbf_fl_valid hcf_fl_sym hbf_fl_sym
      (by simp [s5ItemFlip]; exact hcf0_eq5)
      (fun i hi hi1 => by simp [s5ItemFlip]; exact hcf1_4 i hi hi1)
      (fun it hit => by rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩; have := hbf_ge a ha; simp [s5ItemFlip]; clear * - this hxb3eq; omega)
      (by simp [s5ItemFlip]; exact hbf0_5)
      hcf_fl_op1 hbf_fl_op1 hcf_fl_d2_er
      (fun z hz hz2 => by
        rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
        have hda := (s5ItemFlip_props a (hc_sym a ha)).2.1
        have hd0 := (s5ItemFlip_props (cf[0]'(by clear * - hM4 hcfl; omega)) (hc_sym _ (List.getElem_mem _))).2.1
        simp only [List.getElem_map, hda, hd0]; exact hcf_d2t_all a ha (by simpa [s5ItemFlip] using hz2))
      (fun it hit hne => by
        rcases List.mem_map.mp hit with ⟨a, ha, rfl⟩
        have hnea : a.ops ≠ [] := fun h => hne ((s5ItemFlip_props a (hb_sym a ha)).2.2.2.2.2.2.2.2.1.mpr h)
        simpa [s5ItemFlip] using hbf_gap2 a ha hnea)
      (Or.inr (by rw [hfl_k2, hdcap_fl]; exact hk2_lt))
      (by rw [hfl_cdg]; clear * - hs1' hs2'; omega)
      (by rw [hfl_cdg, hfl_bdg]; clear * - hs1' hs2'; omega)
      (by rw [hfl_cdf, hfl_bdf]; clear * - hsum_f'; omega)
      hsrb hsrc (by rw [hfl_cdf]; exact hub_c_df) (by rw [hfl_bdf]; exact hub_b_df)
      (by rw [hdcap_fl]; exact hover') (by rw [hfl_cds, hfl_bds]; omega)
  rw [hbfds, hcfds] at hres
  rcases hres with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  exact ⟨x, y, z, hx, by rw [hy, hbfwms, hbfbext0, hcfbext, add_zero], by rw [hz, hcfcms, hbfcext, hcfcext0, add_zero], hxyz, htr⟩


end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
